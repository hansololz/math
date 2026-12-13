# Local Lean + LLM theorem-proving setup

Set up 2026-12-12 on an RTX 5080 (16 GB) with 64 GB of RAM.

| Piece | Version | Where |
|---|---|---|
| Lean / Lake (via elan 4.5.0) | 4.36.0 | `~/.elan` |
| Mathlib | v4.36.0 | `playground/` |
| formal-conjectures (DeepMind) | latest `main`, pinned to Lean 4.33.1 | `formal-conjectures/` |
| Ollama | 0.40.22 | |
| lean-lsp-mcp | 0.33.0 | `uv tool` |
| opencode | 1.19.6 | `npm -g` |
| VS Code + lean4 extension | 1.149.1 / 0.0.246 | |

## Models (Ollama)
- `goedel-prover`: Goedel-Prover-V2-8B Q8 with a fixed template and 32k context. Writes whole Lean proofs. About 41 tokens/s.
- `gpt-oss-agent`: gpt-oss 20B with 32k context. Fast agent with tool use. About 190 tokens/s, runs entirely on the GPU.
- `qwen4-agent`: Qwen4 35B-A3B Q4 with 64k context. Stronger but slow, about 7.5 tokens/s, mostly on the CPU.

The Modelfiles are in `models/`.

## Three ways to work

**1. Batch proof search (best for proofs that need many attempts)**
```
python -I prove.py playground/Playground/Problems/Example.lean --attempts 16 --revisions 2
```
The input file needs one `theorem ... := by sorry`. A verified proof is saved as `<name>.proved.lean`.

**2. Agent with Lean tools**
```
cd C:\Users\David\Desktop\math
opencode
```
Switch models with `/models`. The agent reads `AGENTS.md` and checks proofs with the `lean` MCP tools.

**3. By hand:** open `playground/` in VS Code (`code playground`) and edit `.lean` files with the live goal view.

## Working on open problems
- Browse `formal-conjectures/FormalConjectures/ErdosProblems/` and match the problem numbers against https://www.erdosproblems.com.
- To try one, copy the statement into `playground/Playground/Problems/`. Keep its imports or definitions, and check that it still compiles on the newer Mathlib.
- Be sure the Lean statement really says what the problem says before trusting a "proof".

## Updating later
```
elan self update; elan update
cd playground; lake update; lake exe cache get
cd ../formal-conjectures; git pull; lake exe cache get
uv tool upgrade lean-lsp-mcp
npm install -g --allow-scripts=opencode-ai opencode-ai@latest
```

## Campaigns: local models work for hours on one problem

`campaign.py` runs a loop with no cloud model: the planner (`gpt-oss-agent`) proposes stepping-stone
lemmas, Lean vets the statements, the prover (`goedel-prover`) proves them, verified lemmas pile up
in a library, and the main theorem is retried with that library. Results go to `report.md`.

```
python -I campaign.py campaigns/<name> --rounds 4 --hours 6
```
A campaign folder holds `problem.lean` (definitions + one final `theorem ... := by sorry`) and
`brief.md` (informal statement, known results, suggested lemmas). Re-running resumes; create a
`STOP` file in the folder to end early. Outputs: `report.md`, `Proven.lean` (all verified lemmas),
`<main>.proved.lean` if the main theorem falls.

In Claude Code, the `local-prover` skill (`.claude/skills/local-prover/`) does the packaging,
launching and report reading for you: tell it which problem to target.

### Speed-ups in campaign.py (added 2026-12-12)
- **Warm Lean** (`lean_repl.py`, built from `repl/` at tag v4.36.0): Mathlib loads once per run
  (~15 s warm, ~2 min cold), then each check takes well under a second. `--no-repl` falls back to
  `lake env lean` per check. If you update Lean/Mathlib, rebuild it: `cd repl; git fetch --tags;
  git checkout v<new>; lake build`.
- **Tactic pass first**: `decide`, `decide +kernel`, `omega`, `norm_num`, `simp`, `grind`, `aesop`,
  `nlinarith`, `positivity`, with custom definitions unfolded, before any model call. The report
  marks each lemma `[tactics]` or `[prover]`.
- **Offline Mathlib lookup** (`mathlib_search.py`): relevant Mathlib lemma names are added to every
  prover prompt and every retry. Index: `playground/.lake/mathlib_index.json` (delete it after a
  Mathlib update to rebuild). Try it: `python -I mathlib_search.py "2 ∈ m.primeFactors"`.
  `--no-hints` turns it off.
