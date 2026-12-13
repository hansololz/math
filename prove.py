"""Sample-and-check proof search: local prover model (Ollama) + Lean verifier.

Usage:
  python prove.py playground/Playground/Problems/Example.lean --attempts 8 --revisions 2

The input file must contain exactly one theorem ending in `sorry`. Each attempt asks the
model for a full proof, compiles it with `lake env lean`, and on failure feeds the Lean errors
back for up to --revisions repair rounds. The first proof that compiles with no errors, no
`sorry`, and an unchanged theorem statement is saved next to the input as <name>.proved.lean.
"""

import argparse
import json
import re
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
OLLAMA = "http://127.0.0.1:11434/api/chat"

PROMPT = """Complete the following Lean 4 code:

```lean4
{code}```

Before producing the Lean 4 code to formally prove the given theorem, provide a detailed proof plan outlining the main proof steps and strategies.
The plan should highlight key ideas, intermediate lemmas, and proof structures that will guide the construction of the final formal proof."""

REVISE = """The proof failed to compile. Lean reported:

```
{errors}
```

Fix the proof. Return the complete corrected Lean 4 code in a ```lean4 block."""

# Reject proofs that cheat (sorry, axiom, ...) or run code while Lean checks them
# (#eval, run_cmd, IO actions, new syntax or elaborators). A real proof never needs these.
BANNED = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|initialize|builtin_initialize|elab|elab_rules|macro|macro_rules"
    r"|syntax|run_cmd|run_tac|run_elab|run_meta|unsafe)\b"
    r"|#(eval|exec|run|print\s+raw)\b|\bIO\.|\bSystem\.|\bLean\.Elab\b|\bLean\.Meta\b|\bopen\s+(IO|System|Lean)\b"
    r"|native_decide|implemented_by|@\[extern|@\[export"
)


def chat(model, messages, temperature):
    body = json.dumps({"model": model, "messages": messages, "stream": False,
                       "options": {"temperature": temperature}}).encode()
    req = urllib.request.Request(OLLAMA, body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=3600) as r:
        return json.load(r)["message"]["content"]


def extract_lean(text, preamble):
    text = text.split("</think>")[-1]
    blocks = re.findall(r"```lean4?\s*\n(.*?)```", text, re.S)
    if not blocks:
        return None
    code = blocks[-1]
    if "import" not in code:
        code = preamble + code
    return code


def statement_of(code):
    """Theorem header up to `:=`, whitespace-normalized, comments dropped."""
    code = re.sub(r"--[^\n]*", "", code)
    m = re.search(r"\b(theorem|lemma)\s+(\S+)(.*?):=", code, re.S)
    return (m.group(2), " ".join(m.group(3).split())) if m else None


def check(code, project, path, timeout):
    path.write_text(code, encoding="utf-8")  # no BOM: Lean rejects it
    try:
        p = subprocess.run(["lake", "env", "lean", str(path)], cwd=project,
                           capture_output=True, text=True, encoding="utf-8", timeout=timeout)
    except subprocess.TimeoutExpired:
        return False, f"Lean timed out after {timeout}s"
    out = (p.stdout + p.stderr).strip()
    return p.returncode == 0 and "error" not in out, out


def main():
    sys.stdout.reconfigure(encoding="utf-8")  # Windows console defaults to cp1252
    ap = argparse.ArgumentParser()
    ap.add_argument("file", type=Path)
    ap.add_argument("--model", default="goedel-prover")
    ap.add_argument("--project", type=Path, default=HERE / "playground")
    ap.add_argument("--attempts", type=int, default=8)
    ap.add_argument("--revisions", type=int, default=1)
    ap.add_argument("--temperature", type=float, default=0.6)
    ap.add_argument("--lean-timeout", type=int, default=300)
    a = ap.parse_args()

    src = a.file.read_text(encoding="utf-8-sig")
    target = statement_of(src)
    if target is None or "sorry" not in src:
        sys.exit("Input needs a theorem/lemma whose proof is `sorry`.")
    preamble = src[: re.search(r"\b(theorem|lemma)\b", src).start()]
    work = a.project / ".attempts"
    work.mkdir(exist_ok=True)

    for i in range(1, a.attempts + 1):
        messages = [{"role": "user", "content": PROMPT.format(code=src)}]
        for r in range(a.revisions + 1):
            tag = f"attempt {i}" + (f" revision {r}" if r else "")
            t0 = time.time()
            reply = chat(a.model, messages, a.temperature)
            code = extract_lean(reply, preamble)
            if code is None:
                print(f"[{tag}] no Lean code in reply ({time.time()-t0:.0f}s)")
                break
            if BANNED.search(code):
                ok, out = False, "Proof uses sorry/admit/axiom or another forbidden construct."
            elif statement_of(code) != target:
                ok, out = False, "The theorem statement was changed. Keep it exactly as given."
            else:
                ok, out = check(code, a.project, work / f"a{i}_r{r}.lean", a.lean_timeout)
            print(f"[{tag}] {'PROVED' if ok else 'failed'} ({time.time()-t0:.0f}s)")
            if ok:
                dest = a.file.with_suffix(".proved.lean")
                dest.write_text(code, encoding="utf-8")
                print(f"\nSaved verified proof to {dest}\n\n{code}")
                return
            messages += [{"role": "assistant", "content": reply.split("</think>")[-1]},
                         {"role": "user", "content": REVISE.format(errors=out[:4000])}]
    print("\nNo proof found. Try more --attempts, or split the goal into lemmas.")
    sys.exit(1)


if __name__ == "__main__":
    main()
