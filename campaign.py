"""Autonomous local proving campaign. Runs for hours with no cloud model involved.

Each round:
  1. PLAN   - a local reasoning model reads brief.md + what is proven/failed so far and proposes
              new stepping-stone lemmas (special cases, weaker bounds, helper facts) in Lean.
  2. VET    - Lean checks that every proposed statement elaborates. Broken/duplicate ones are dropped.
  3. PROVE  - the local prover model attacks each lemma (sample, check, repair from Lean errors).
              Proven lemmas join the library and are available to every later proof.
  4. MAIN   - a few attempts at the main theorem with the whole library in context.
  5. REPORT - report.md is rewritten (short, meant for the orchestrator to read).

Soundness: the prover never controls the file that is checked. Each candidate is rebuilt from
our own preamble + verified library + the model's new lemmas + the target, the target statement
must be unchanged, sorry/axiom/native_decide are banned, and `#print axioms` must show only
propext / Classical.choice / Quot.sound.

Usage:
  python -I campaign.py campaigns/<name> --rounds 3
Campaign folder (written by the orchestrator):
  problem.lean  imports, opens and definitions, then ONE final `theorem <main> ... := by sorry`.
                No namespace. It must compile in playground/ (latest Mathlib).
  brief.md      informal statement, known results, ideas, suggested special cases.
  seed.lean     optional: theorems with complete proofs from outside the campaign (machine-generated
                certificate/table lemmas, results ported from public work). Checked by Lean at start
                exactly like model proofs, then added to the library. Theorems only, no definitions.
Outputs in the same folder: report.md, state.json, Proven.lean, log.txt, <main>.proved.lean.
Create a file named STOP in the folder to end the run after the current proof attempt.
"""

import argparse
import json
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prove import BANNED, PROMPT, REVISE, chat, check, extract_lean  # noqa: E402
from lean_repl import LeanRepl, split_imports  # noqa: E402
import mathlib_search  # noqa: E402

DECL = re.compile(r"(?:private\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)")
OK_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Cheap automation tried before any model call. {u} = custom definitions to unfold.
SWEEP = """first
    | (decide; done)
    | (decide +kernel; done)
    | (omega; done)
    | (norm_num {u}; done)
    | (simp {u}; done)
    | (norm_num {h} <;> omega)
    | (simp {h} at * <;> omega)
    | (simp only [abs_eq_max_neg] at * <;> omega)
    | (grind {h}; done)
    | (aesop; done)
    | (nlinarith; done)
    | (positivity; done)"""

HINTS = """

Possibly useful Mathlib lemmas (found by local search; names are exact):
{hints}"""

PLAN = """You are planning an attack on a mathematics problem formalized in Lean 4 with Mathlib.

# Problem brief
{brief}

# Lean setup (definitions, then the main theorem)
```lean
{problem}
```

# Lemmas already PROVED (they can be used by name)
{proven}

# Lemmas that the prover FAILED on (do not repeat them; go easier or different)
{failed}

# Your task
Propose {k} NEW lemmas that are real stepping stones toward the main theorem:
concrete special cases (small parameters, checkable by computation), weaker or partial versions
of the claim, and helper facts that a proof would need. Every lemma must be TRUE, clearly easier
than the main theorem, and provable by a strong automated prover in under ~60 lines of Lean.
Use only the definitions above and Mathlib. Names must be new and start with `{prefix}`.

Write statements that automation can close:
- `omega` cannot see |x|, so prefer linear forms: `t < |i| + |j|` is the same as
  `t < i + j ∨ t < i - j ∨ t < j - i ∨ t < -i - j`. Prove the linear version first; derive the |.| one after.
- For an induction, state the lemma for ALL positions at once (`∀ i j`, or `induction t generalizing i j`).
- A fact about finitely many Bool/Fin values is best stated as a table, `∀ a b c : Bool, ...`
  (closed by `decide`). Do not state concrete values of slow recursive definitions at specific inputs.

Output exactly one ```lean block that contains only the lemmas, each in this form:
-- why: <one line: what this lemma establishes and why it helps>
theorem {prefix}name (args) : statement := by
  sorry
"""


def norm(s):
    return " ".join(re.sub(r"--[^\n]*", "", s).split())


def header(chunk):
    return norm(chunk.split(":=", 1)[0])


def decls(code):
    """Top-level theorem/lemma chunks keyed by name (top-level = starts at column 0)."""
    out, cur = {}, None
    for ln in code.splitlines():
        if ln.strip() and not ln[0].isspace():
            m = DECL.match(ln)
            if m:
                cur = [ln]
                out[m.group(1)] = cur
            elif not ln.startswith("--"):
                cur = None
            continue
        if cur is not None:
            cur.append(ln)
    return {k: "\n".join(v).rstrip() for k, v in out.items()}


def as_sorry(chunk):
    return chunk.split(":=", 1)[0].rstrip() + " := by\n  sorry"


class Campaign:
    def __init__(self, a):
        self.a, self.dir = a, a.campaign.resolve()
        src = (self.dir / "problem.lean").read_text(encoding="utf-8-sig")
        ds = decls(src)
        if not ds or "sorry" not in src:
            sys.exit("problem.lean needs a final theorem whose proof is `sorry`.")
        self.main = list(ds)[-1]
        self.main_chunk = ds[self.main]
        self.preamble = src[: src.index(self.main_chunk.splitlines()[0])].rstrip()
        self.main_doc = ""  # keep the main theorem's docstring attached to it, not to lemmas
        if self.preamble.endswith("-/") and "/--" in self.preamble:
            i = self.preamble.rindex("/--")
            self.preamble, self.main_doc = self.preamble[:i].rstrip(), self.preamble[i:] + "\n"
        self.problem = src
        self.brief = (self.dir / "brief.md").read_text(encoding="utf-8-sig") \
            if (self.dir / "brief.md").exists() else "(no brief)"
        self.defs = re.findall(r"^(?:noncomputable\s+)?(?:def|abbrev)\s+(\S+)", self.preamble, re.M)
        self.lean = None
        if not a.no_repl:
            try:
                self.lean = LeanRepl(a.project, split_imports(self.preamble)[0] or "import Mathlib")
            except Exception as e:  # fall back to one `lake env lean` per check
                print(f"REPL unavailable ({e}); using lake env lean", flush=True)
        self.work = a.project / ".attempts" / self.dir.name
        self.work.mkdir(parents=True, exist_ok=True)
        sp = self.dir / "state.json"
        self.s = json.loads(sp.read_text(encoding="utf-8")) if sp.exists() else {
            "round": 0, "lemmas": {}, "main": {"status": "open", "attempts": 0},
            "seconds": 0, "rounds": []}
        self.t0 = time.time()

    # ---------- bookkeeping ----------
    def log(self, msg):
        line = f"[{time.strftime('%H:%M:%S')}] {msg}"
        print(line, flush=True)
        with open(self.dir / "log.txt", "a", encoding="utf-8") as f:
            f.write(line + "\n")

    def library(self):
        return [l["proof"] for l in self.s["lemmas"].values() if l["status"] == "proven"]

    def build(self, chunks):
        return self.preamble + "\n\n" + "\n\n".join(chunks) + "\n"

    def stopped(self):
        over = (time.time() - self.t0) / 3600 > self.a.hours
        return over or (self.dir / "STOP").exists()

    def save(self):
        self.s["seconds"] += time.time() - self.t0
        self.t0 = time.time()
        (self.dir / "state.json").write_text(json.dumps(self.s, indent=1, ensure_ascii=False),
                                             encoding="utf-8")
        (self.dir / "Proven.lean").write_text(self.build(self.library()), encoding="utf-8")
        self.write_report()

    # ---------- verification ----------
    def lean_check(self, code, path, timeout=None):
        timeout = timeout or self.a.lean_timeout
        path.write_text(code, encoding="utf-8")  # kept for inspection
        if self.lean:
            ok, out, _ = self.lean.check(code, timeout)
            return ok, out
        return check(code, self.a.project, path, timeout)

    def verify(self, target, target_head, reply, path, timeout=None):
        code = extract_lean(reply, "")
        if code is None:
            return False, "No ```lean4 code block in the reply."
        ds = decls(code)
        if target not in ds:
            return False, f"The code must contain `theorem {target}`."
        if header(ds[target]) != target_head:
            return False, "The theorem statement was changed. Keep it exactly as given."
        known = set(self.s["lemmas"]) | {self.main}
        body = [c for n, c in ds.items() if n not in known and n != target] + [ds[target]]
        if any(BANNED.search(c) for c in body):
            return False, "Proof uses sorry/admit/axiom or another forbidden construct."
        full = self.build(self.library() + body) + f"\n#print axioms {target}\n"
        ok, out = self.lean_check(full, path, timeout)
        if ok:
            m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
            used = {x.strip() for x in m.group(1).split(",")} if m else set()
            if used - OK_AXIOMS:
                return False, f"Proof depends on disallowed axioms: {sorted(used - OK_AXIOMS)}"
            return True, "\n\n".join(body)
        return False, out

    def expand(self, text):
        """Append the bodies of custom definitions used in `text` (search on meaning, not names)."""
        for d in self.defs:
            m = re.search(rf"(?:def|abbrev)\s+{re.escape(d)}\b(.*?)(?:\n\n|\Z)", self.preamble, re.S)
            if m and re.search(rf"\b{re.escape(d)}\b", text):
                text += " " + m.group(1)
        return text

    def hints(self, text):
        if self.a.no_hints:
            return ""
        h = mathlib_search.format_hints(self.expand(text), self.a.hint_count, exclude=self.defs)
        return HINTS.format(hints=h) if h else ""

    def sweep(self, target, chunk):
        """Try standard tactics (no model). Returns the proof chunk or None."""
        u = f"[{', '.join(self.defs)}]" if self.defs else ""
        found = [n for n, _ in mathlib_search.suggest(self.expand(chunk), 4, exclude=self.defs)]
        h = f"[{', '.join(self.defs + found)}]" if self.defs + found else ""
        code = as_sorry(chunk).replace("sorry", SWEEP.format(u=u, h=h).replace("\n", "\n  "))
        ok, out = self.verify(target, header(chunk), f"```lean4\n{code}\n```",
                              self.work / f"{target}_sweep.lean", timeout=60)
        self.log(f"  {target} sweep: {'PROVED' if ok else 'no'}")
        return out if ok else None

    def prove(self, target, chunk, attempts, revisions):
        """Returns (proof, method) or (None, None)."""
        proof = self.sweep(target, chunk)
        if proof:
            return proof, "tactics"
        head = header(chunk)
        lib = self.library()[-self.a.context:]
        shown = self.build(lib + [as_sorry(chunk)])
        first = PROMPT.format(code=shown) + self.hints(chunk)
        for i in range(1, attempts + 1):
            msgs = [{"role": "user", "content": first}]
            for r in range(revisions + 1):
                if self.stopped():
                    return None, None
                t = time.time()
                try:
                    reply = chat(self.a.prover, msgs, self.a.temperature)
                except Exception as e:  # Ollama hiccup: skip this try
                    self.log(f"  {target} a{i}r{r}: model error {e}")
                    break
                ok, out = self.verify(target, head, reply, self.work / f"{target}_a{i}_r{r}.lean")
                self.log(f"  {target} a{i}r{r}: {'PROVED' if ok else 'failed'} ({time.time()-t:.0f}s)")
                if ok:
                    return out, "prover"
                fix = REVISE.format(errors=out[:4000]) + self.hints(chunk + "\n" + out[:3000])
                msgs += [{"role": "assistant", "content": reply.split("</think>")[-1]},
                         {"role": "user", "content": fix}]
        return None, None

    # ---------- planning ----------
    def plan(self, rnd):
        lem = self.s["lemmas"]
        proven = "\n".join(f"- {l['statement'].split(':= by')[0]}"
                           for l in lem.values() if l["status"] == "proven") or "(none yet)"
        failed = "\n".join(f"- {l['statement'].split(':= by')[0]}"
                           for l in list(lem.values())[-30:] if l["status"] == "failed") or "(none yet)"
        prefix = f"r{rnd}_"
        prompt = PLAN.format(brief=self.brief, problem=self.problem, proven=proven,
                             failed=failed, k=self.a.lemmas, prefix=prefix)
        code = ""
        for attempt in range(3):  # the planner sometimes returns no usable ```lean block
            try:
                reply = chat(self.a.planner, [{"role": "user", "content": prompt}], 0.8)
            except Exception as e:
                self.log(f"planner error: {e}")
                continue
            (self.work / f"plan_r{rnd}_{attempt}.txt").write_text(reply, encoding="utf-8")
            text = reply.split("</think>")[-1]
            blocks = re.findall(r"```lean4?\s*\n(.*?)```", text, re.S)
            code = blocks[-1] if blocks else ""
            if decls(code):
                break
            self.log(f"planner reply had no lemmas (try {attempt + 1}/3)")
        whys = dict((n, w.strip()) for w, n in
                    re.findall(r"--\s*why:\s*(.*)\n\s*(?:theorem|lemma)\s+([^\s:({\[]+)", code))
        seen = {header(l["statement"]).split(" ", 2)[-1] for l in lem.values()}
        main_core = header(self.main_chunk).split(" ", 2)[-1]
        cands = []
        for n, c in decls(code).items():
            core = header(c).split(" ", 2)[-1]
            if n in lem or core in seen or core == main_core or BANNED.search(
                    c.replace("sorry", "")):
                continue
            seen.add(core)
            cands.append((n, as_sorry(c), whys.get(n, "")))
        return self.vet(cands)

    def vet(self, cands):
        """Keep only statements that elaborate. One Lean run for the whole batch."""
        if not cands:
            return []
        text = self.build(self.library() + [st for _, st, _ in cands])
        starts = [text[: text.index(st)].count("\n") + 1 for _, st, _ in cands]
        _, out = self.lean_check(text, self.work / "vet.lean")
        bad = {int(x) for x in re.findall(r"\.lean:(\d+):\d+: error", out)}
        keep = []
        for (n, st, why), s0 in zip(cands, starts):
            s1 = s0 + st.count("\n")
            if any(s0 <= b <= s1 + 1 for b in bad):
                self.s["lemmas"][n] = {"statement": st, "status": "invalid", "why": why,
                                       "round": self.s["round"]}
            else:
                keep.append((n, st, why))
        return keep

    # ---------- main loop ----------
    def load_seed(self):
        """Verify the theorems of seed.lean (if any) and add them to the library."""
        p = self.dir / "seed.lean"
        if not p.exists():
            return
        for n, c in decls(p.read_text(encoding="utf-8-sig")).items():
            if n == self.main or self.s["lemmas"].get(n, {}).get("status") == "proven":
                continue
            ok, out = self.verify(n, header(c), f"```lean4\n{c}\n```", self.work / f"{n}_seed.lean")
            self.log(f"  seed {n}: {'verified' if ok else 'REJECTED'}")
            self.s["lemmas"][n] = {"statement": as_sorry(c), "why": "from seed.lean",
                                   "round": 0, "by": "seed",
                                   "status": "proven" if ok else "invalid"}
            if ok:
                self.s["lemmas"][n]["proof"] = out
        self.save()

    def run(self):
        self.log(f"campaign {self.dir.name}: main theorem `{self.main}`")
        self.load_seed()
        for _ in range(self.a.rounds):
            if self.stopped() or self.s["main"]["status"] == "proven":
                break
            self.s["round"] += 1
            rnd = self.s["round"]
            self.log(f"round {rnd}: planning with {self.a.planner}")
            todo = self.plan(rnd)
            self.log(f"round {rnd}: {len(todo)} valid new lemmas")
            summary = {"round": rnd, "proposed": len(todo), "proven": 0}
            for n, st, why in todo:
                if self.stopped():
                    break
                proof, how = self.prove(n, st, self.a.attempts, self.a.revisions)
                self.s["lemmas"][n] = {"statement": st, "why": why, "round": rnd, "by": how,
                                       "status": "proven" if proof else "failed"}
                if proof:
                    self.s["lemmas"][n]["proof"] = proof
                    summary["proven"] += 1
                self.save()
            if not self.stopped():
                self.log(f"round {rnd}: attacking main theorem")
                proof, how = self.prove(self.main, self.main_chunk, self.a.main_attempts,
                                        self.a.revisions)
                self.s["main"]["attempts"] += self.a.main_attempts
                if proof:
                    self.s["main"]["status"] = "proven"
                    self.s["main"]["by"] = how
                    self.s["main"]["at_hours"] = round((self.s["seconds"] + time.time() - self.t0) / 3600, 2)
                    full = self.build(self.library() + [self.main_doc + proof])
                    (self.dir / f"{self.main}.proved.lean").write_text(full, encoding="utf-8")
                    self.log("MAIN THEOREM PROVED")
            self.s["rounds"].append(summary)
            self.save()
        self.save()
        if self.lean:
            self.lean.close()
        self.log("done")

    def write_report(self):
        L = self.s["lemmas"].values()
        pr = [l for l in L if l["status"] == "proven"]
        fa = [l for l in L if l["status"] == "failed"]
        inv = [l for l in L if l["status"] == "invalid"]
        sig = lambda l: l["statement"].split(":= by")[0].strip()
        r = [f"# Campaign `{self.dir.name}`",
             f"Updated {time.strftime('%Y-%m-%d %H:%M')} | rounds {self.s['round']} | "
             f"compute {self.s['seconds']/3600:.1f} h",
             f"\n**Main theorem `{self.main}`: {self.s['main']['status'].upper()}** "
             f"({self.s['main']['attempts']} attempts"
             + (f", by {self.s['main'].get('by')} after {self.s['main'].get('at_hours')} h"
                if self.s['main']['status'] == 'proven' else "") + ")",
             f"\nLemmas: {len(pr)} proven, {len(fa)} failed, {len(inv)} invalid statements",
             "\n## Proven (verified by Lean, in Proven.lean)"]
        r += [f"- `{sig(l)}` [{l.get('by') or 'prover'}]" + (f" - {l['why']}" if l.get("why") else "")
              for l in pr] or ["(none)"]
        r += ["\n## Failed (last 15)"]
        r += [f"- `{sig(l)}`" for l in fa[-15:]] or ["(none)"]
        r += ["\n## Rounds"] + [f"- round {x['round']}: {x['proven']}/{x['proposed']} proven"
                                for x in self.s["rounds"]]
        (self.dir / "report.md").write_text("\n".join(r) + "\n", encoding="utf-8")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("campaign", type=Path)
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--hours", type=float, default=8.0, help="wall-clock budget for this run")
    ap.add_argument("--lemmas", type=int, default=6, help="new lemmas proposed per round")
    ap.add_argument("--attempts", type=int, default=4, help="prover attempts per lemma")
    ap.add_argument("--revisions", type=int, default=1)
    ap.add_argument("--main-attempts", type=int, default=2)
    ap.add_argument("--context", type=int, default=25, help="max library lemmas shown to the prover")
    ap.add_argument("--planner", default="gpt-oss-agent")
    ap.add_argument("--prover", default="goedel-prover")
    ap.add_argument("--temperature", type=float, default=0.6)
    ap.add_argument("--project", type=Path, default=HERE / "playground")
    ap.add_argument("--lean-timeout", type=int, default=300)
    ap.add_argument("--no-repl", action="store_true", help="check with `lake env lean` each time")
    ap.add_argument("--no-hints", action="store_true", help="disable Mathlib lemma suggestions")
    ap.add_argument("--hint-count", type=int, default=12)
    Campaign(ap.parse_args()).run()


if __name__ == "__main__":
    main()
