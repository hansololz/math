"""Offline Mathlib lemma lookup: suggest relevant lemma names for a goal, no internet needed.

Builds (once, cached) an index of every theorem/lemma in the local Mathlib source with its full
namespaced name and first line of its statement, then ranks lemmas by how many of the goal's
identifiers and symbols appear in their names.
"""

import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
MATHLIB = HERE / "playground" / ".lake" / "packages" / "mathlib" / "Mathlib"
CACHE = HERE / "playground" / ".lake" / "mathlib_index.json"

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+|private\s+)?(?:theorem|lemma)\s+(\S+)(.*)")
SYMBOLS = {"∣": "dvd", "%": "mod", "^": "pow", "∑": "sum", "∏": "prod", "≤": "le", "<": "lt",
           "√": "sqrt", "!": "factorial", "∈": "mem", "⁻¹": "inv", "/": "div", "∩": "inter",
           "∪": "union", "⊆": "subset", "¬": "not", "≠": "ne", "Prime": "prime", "%": "mod"}
STOP = {"theorem", "lemma", "fun", "Type", "Prop", "True", "False", "with", "then", "else",
        "have", "show", "from", "Nat", "Int", "Real", "Finset", "Set", "sorry", "intro", "exact"}


def build_index():
    idx = []
    for f in MATHLIB.rglob("*.lean"):
        ns = []
        lines = f.read_text(encoding="utf-8", errors="ignore").splitlines()
        for i, ln in enumerate(lines):
            if ln.startswith("namespace "):
                ns.append(ln.split()[1])
            elif ln.startswith("end ") and ns and ln.split()[1:2] == [ns[-1]]:
                ns.pop()
            m = DECL.match(ln)
            if m:
                name = m.group(1)
                if not name.startswith("_root_."):
                    name = ".".join(ns + [name])
                else:
                    name = name[len("_root_."):]
                sig = (m.group(2) + " " + " ".join(l.strip() for l in lines[i + 1:i + 3]))
                sig = " ".join(sig.split(":=")[0].split())[:220]
                idx.append((name, sig))
    CACHE.write_text(json.dumps(idx, ensure_ascii=False), encoding="utf-8")
    return idx


_IDX = None


def index():
    global _IDX
    if _IDX is None:
        _IDX = json.loads(CACHE.read_text(encoding="utf-8")) if CACHE.exists() else build_index()
    return _IDX


def query_terms(text):
    terms = {w for w in re.findall(r"[A-Za-z][A-Za-z0-9_']{2,}", text) if w not in STOP}
    terms |= {v for k, v in SYMBOLS.items() if k in text}
    parts = set()
    for t in terms:  # Nat.primeFactors -> primeFactors
        parts |= set(t.split("."))
    return {p for p in parts if len(p) >= 3 and p not in STOP}


def tokens(name):
    return {t.lower() for t in re.split(r"[._]", name) if t}


_DF = None


def doc_freq():
    global _DF
    if _DF is None:
        _DF = {}
        for name, _ in index():
            for t in tokens(name):
                _DF[t] = _DF.get(t, 0) + 1
    return _DF


def suggest(text, k=15, exclude=()):
    """Top-k (name, signature) for goal text, ranked by rare shared name tokens (IDF).
    `exclude`: local names (e.g. the campaign's own definitions) to ignore."""
    import math
    terms = {t.lower() for t in query_terms(text) - set(exclude)}
    df, n = doc_freq(), len(index())
    w = {t: math.log(n / (1 + df.get(t, 0))) for t in terms if t in df}
    if not w:
        return []
    nat = "ℕ" in text or "Nat" in text
    scored = []
    for name, sig in index():
        toks = tokens(name)
        hit = toks & w.keys()
        if not hit:
            continue
        score = sum(w[t] for t in hit) + (0.5 if nat and name.startswith("Nat.") else 0)
        score -= 1.5 * len(toks - hit)  # unmatched name parts: lemma is about something else
        scored.append((-score, name, sig))
    scored.sort()
    return [(nm, s) for _, nm, s in scored[:k]]


def format_hints(text, k=15, exclude=()):
    hs = suggest(text, k, exclude)
    return "\n".join(f"- {n} {s}" for n, s in hs)


if __name__ == "__main__":
    import sys
    sys.stdout.reconfigure(encoding="utf-8")
    print(format_hints(" ".join(sys.argv[1:])))
