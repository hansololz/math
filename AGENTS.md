# Lean proving workspace

- `playground/` — Lean 4 project on the latest Mathlib. Put scratch proofs in `playground/Playground/`.
- `formal-conjectures/` — Google DeepMind's open conjectures stated in Lean (pinned to its own Mathlib).
  Erdős problems are in `formal-conjectures/FormalConjectures/ErdosProblems/`.

## Lean MCP tools
- Always pass **absolute paths** to `lean_*` tools, e.g. `C:/Users/David/Desktop/math/playground/Playground/Test.lean`.
  Relative paths fail. The project (playground vs formal-conjectures) is detected from the path.
- The first check of a file can take 1–2 minutes while Mathlib loads; use `timeout_s` of 120+.

## How to work on a proof
1. Never edit a theorem *statement* to make it easier. Only replace `sorry` with a proof.
2. After every edit, check the file with the `lean` MCP tools (diagnostics / goal state). A proof counts
   only when Lean reports no errors and no `sorry`.
3. Search Mathlib (lean MCP search tools, `exact?`, `apply?`) before proving a lemma from scratch.
4. Try a few short tactics first: `simp`, `omega`, `decide`, `norm_num`, `linarith`, `nlinarith`, `aesop`.
5. Break hard goals into `have` lemmas and prove them one at a time.
