---
name: local-prover
description: Orchestrate a proving campaign on a math problem the user names (open, or known-but-unformalized) where the LOCAL models in Ollama do the proving and Claude only packages it, launches campaign.py, waits, and reads the short report. Use when the user wants the local LLM to work on a conjecture or Erdős problem, or asks to start, continue, steer, check or stop a campaign.
---

# Local prover campaigns

The local models do ~all of the work. Claude's job is a few cheap steps. Keep Claude's token use small:
**never read `playground/.attempts/`, `log.txt` or `state.json`; read `report.md` only.** Do not write
proofs yourself unless the user asks; the point is that the local models do it.

Workspace: `C:\Users\David\Desktop\math` (see AGENTS.md / README.md).
- `campaign.py` - the autonomous loop (plan lemmas → vet in Lean → tactic pass → prove with Mathlib hints
  → attack main → report.md). Uses a warm Lean REPL (`lean_repl.py`); `--no-repl` if it breaks.
- `campaigns/<slug>/` - one folder per target.
- Models: planner `gpt-oss-agent` (fast), prover `goedel-prover`. Optional heavier planner: `qwen4-agent` (slow).

## 1. The target: the user chooses it

The user names the problem (an Erdős number, a formal-conjectures file, a link, or a statement in
words). **Do not pick one yourself.** Locate it, confirm in one line which statement you will package,
and move on. Only if the user asks for help finding a problem, suggest candidates as below and let
them decide.

Where problems live (for locating a named one, or for suggestions when asked):
1. `formal-conjectures/FormalConjectures/` - already stated in Lean. Find candidates with
   `grep -rl "category research open" formal-conjectures/FormalConjectures/ErdosProblems`.
   Statements tagged `category research solved` that still end in `sorry` are known results nobody
   has formalized - the most realistic wins for a local model.
2. erdosproblems.com/<n> - read it (web-fetch) for the current status, known partial results and references.

Good targets: elementary definitions (ℕ, ℤ, Finset, divisibility, sums), short statements, and natural
special cases (small parameters, bounded ranges, weaker bounds). Avoid anything needing measure theory,
heavy asymptotics (`Filter.Tendsto`, `=O[atTop]`) or definitions that only exist in FormalConjecturesUtil.

When asked for suggestions, offer 3 candidates (one line each: statement, status, why tractable).
If the user's chosen problem looks out of reach (heavy analysis, missing definitions), say so once
and propose a tractable variant of THAT problem, not a different problem. Be honest: a full open problem will almost certainly not fall; the realistic outcome is verified special
cases and partial results.

## 1b. Check prior work (before writing the brief)

Others may already have reductions, partial results or a full proof. Spend a few cheap calls:
- lefttosolve problems: `curl -s https://lefttosolve.com/api/problems/<id>`; read `solution` and `steps`
  (reductions, which are solved, PR links).
- Open and merged PRs: `gh search prs --repo lefttosolve2/open-math-agents <id> --json number,title,author,state,url`.
  For a promising one, `gh pr view <n> --repo ... --json body` and skim the proof's lemma outline only
  (`grep -nE "^(theorem|lemma|def)"` on the downloaded diff; keep downloads in the job tmp dir).
- erdosproblems.com/<n> or the OEIS entry for status changes.
Put useful ideas (with credit and link) in brief.md. If a full proof is already posted, tell the user
before launching anything.

## 2. Package it: `campaigns/<slug>/`

**problem.lean** - must compile in `playground/` (latest Mathlib):
- `import Mathlib`, then `open ...`, then the definitions copied from the source file.
- Drop `module`, `public import FormalConjecturesUtil`, `@[expose] public section`, `@[category ...]`
  attributes, `namespace`/`end`. Replace `answer(sorry)` by a concrete conjectured value or turn it into
  a variant with the answer fixed.
- End with exactly ONE `theorem <main_name> ... := by sorry`. This is what main attempts target. For a
  genuinely open problem, make the main theorem a meaningful **tractable variant** (special case or
  weaker bound) and put the full open statement in brief.md instead; agree on this with the user.
- Keep the mathematical statement faithful. Re-read it against the source before launching.

**brief.md** - what the local planner reads every round. Include: informal statement; status and known
results (with sources); proof ideas; 5-10 concrete suggested stepping-stone lemmas; useful Mathlib names;
Lean pitfalls (e.g. "avoid ℕ division and subtraction, multiply out"). Keep it under ~80 lines.

Write suggested lemmas in forms automation closes (the planner prompt also says this):
- `omega` cannot see `|x|`. Suggest linear disjunctions (`t < i+j ∨ t < i-j ∨ t < j-i ∨ t < -i-j`
  instead of `t < |i|+|j|`), then a short bridge to the |.| form. The sweep also tries
  `simp only [abs_eq_max_neg] at * <;> omega`, which handles most |.| side goals.
- Induction lemmas stated for all positions at once; local rules as finite Bool tables (`decide`).
- Never suggest concrete values of slow recursive definitions (they don't help and waste rounds).

**seed.lean** (optional) - complete theorems from outside the campaign, verified by Lean at launch and
then part of the library (`by seed` in the report). Use it for:
- certificate lemmas a script generates: Python simulates or searches, writes the data as definitions
  in problem.lean (keep them before the main theorem) and table facts proved by `decide +kernel`
  (`native_decide` stays banned). The local models then only prove the short "checker is sound" lemmas.
- results ported from public work found in 1b, with a `-- from <PR link>` comment.
Do not put Claude-written proofs of the campaign's own stepping stones here unless the user asks.

Check it compiles (a `declaration uses 'sorry'` warning is expected, errors are not):
```powershell
$env:Path = [Environment]::GetEnvironmentVariable('Path','User') + ';' + [Environment]::GetEnvironmentVariable('Path','Machine')
Set-Location C:\Users\David\Desktop\math\playground; lake env lean ..\campaigns\<slug>\problem.lean
```
The first Lean call of a session takes ~2.5 min (Mathlib load).

## 3. Launch (background) and wait

```powershell
$env:Path = [Environment]::GetEnvironmentVariable('Path','User') + ';' + [Environment]::GetEnvironmentVariable('Path','Machine')
Set-Location C:\Users\David\Desktop\math; python -I campaign.py campaigns/<slug> --rounds 4 --hours 6
```
Run it with `run_in_background: true` (timeout max). The harness notifies when it exits: **do not poll**.
Rough cost: ~5-10 min per lemma, 6 lemmas per round, so ~1 h per round. Useful flags: `--lemmas`,
`--attempts`, `--revisions`, `--main-attempts`, `--planner qwen4-agent`. Re-running the same folder
resumes from state.json. To stop early, create `campaigns/<slug>/STOP` (delete it before relaunching).

If the user asks for progress, read `campaigns/<slug>/report.md` only.

## 4. Review (when the run exits)

1. Read `report.md`.
2. If the main theorem is PROVED, verify independently before announcing it:
   - `lake env lean ..\campaigns\<slug>\<main>.proved.lean` from `playground/`: no errors.
   - Check the main theorem statement in that file is character-identical to problem.lean.
   - Check that the axioms are only propext / Classical.choice / Quot.sound (append `#print axioms <main>`).
   - Re-check that the statement means what the source problem says.
3. Steer once, cheaply: append an `## Orchestrator notes (round N)` section to brief.md: which lemmas
   worked, which direction to push next, which failed ideas to drop, and any simplification of the
   target. Then relaunch the same command. Do not rewrite proven lemmas or the main statement.

## 5. Report to the user

Say plainly what was proven (from report.md / Proven.lean), what failed, and what it means relative to
the open problem: a verified special case is not a solution. Point to `campaigns/<slug>/Proven.lean`
(a self-contained, Lean-checked file). Suggest the next steering or a bigger budget only if progress
is being made.
