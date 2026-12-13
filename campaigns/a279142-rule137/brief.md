# A279142: Rule 137 cellular automaton (light-cone lemma first)

`cell 137 t i j : Bool` is a 2D cellular automaton on ℤ², started from one ON cell at (0,0).
New value = bit number `c + 2*s` of 137, where c = old value (0/1) and s = number of ON
neighbours among (i±1, j), (i, j±1). Since 137 = 0b10001001, bits 0, 3, 7 are set:
- c = 0, s = 0 → ON   (index 0)
- c = 1, s = 1 → ON   (index 3)
- c = 1, s = 3 → ON   (index 7)
- everything else → OFF (in particular c=0,s≥1 and c=1,s∈{0,2,4}).

**Main theorem (tractable variant):** for |i| + |j| > t, `cell 137 t i j = decide (t % 2 = 1)`.
The empty background flips every step: all-OFF (c=0,s=0 → ON), all-ON (c=1,s=4 → index 9 → OFF).

**Full open conjecture (Chai Wah Wu, May 2024, OEIS A279142; still open as of Dec 2026):**
a(n) = -10a(n-1) + 1000a(n-3) + 10000a(n-4) + a(n-8) + 10a(n-9) - 1000a(n-11) - 10000a(n-12), n > 15.
Do NOT target this directly; it needs a full description of the 2D state.

## Proof idea for the main theorem
Induction on t (strong statement for all i j at once: `induction t generalizing i j` or
`intro t; induction t with ...; intro i j h`).
- t = 0: |i|+|j| > 0 means (i,j) ≠ (0,0); `simp [cell]` and `omega`/`decide` on the ∧.
- t+1: if |i|+|j| > t+1 then (i,j) and all four neighbours have L1 norm > t
  (|i±1| ≥ |i| - 1, |j±1| ≥ |j| - 1). So by IH all five values equal `decide (t%2=1)`.
  Then case on t % 2: if even, index = 0 + 2*0 = 0, `Nat.testBit 137 0 = true`;
  if odd, index = 1 + 2*4 = 9, `Nat.testBit 137 9 = false`. And (t+1)%2 flips.

## Suggested stepping stones
1. `cell_succ`: `cell code (t+1) i j = code.testBit (...)` (just `rfl` / `simp [cell]`).
2. `bits137`: `Nat.testBit 137 0 = true ∧ Nat.testBit 137 9 = false` (`decide`).
3. Neighbour norms: `(t:ℤ)+1 < |i|+|j| → (t:ℤ) < |i+1|+|j|` and the same for i-1, j+1, j-1
   (use `abs_sub_abs_le_abs_sub`, or cases on signs with `abs_of_nonneg`/`abs_of_neg`, then `omega`;
   `omega` does NOT understand |·| directly, so first `rcases abs_cases i` style splits).
4. `background_even`: `t % 2 = 0 → (all five inputs false) → cell 137 (t+1) i j = true`.
5. `background_odd`: `t % 2 = 1 → (all five inputs true) → cell 137 (t+1) i j = false`.
6. The main theorem by induction using 1–5.
7. (After main) symmetries: `cell 137 t i j = cell 137 t (-i) j` and `= cell 137 t j i`
   (induction on t, generalizing i j; neighbour sums are permuted).
8. (After main) on the cone boundary |i|+|j| = t: simulation suggests specific patterns; explore.

## Lean pitfalls
- `Bool.toNat true = 1`, `Bool.toNat false = 0`: `simp [Bool.toNat]`.
- `decide (t % 2 = 1)` for t+1: rewrite with `Nat.add_mod`, or split `Nat.even_or_odd t`
  / `Nat.mod_two_eq_zero_or_one t` and `simp [h]`.
- `cell` unfolds by `simp only [cell]` or `rw [cell]` for `t+1`; `cell code 0 i j` is
  `decide (i = 0 ∧ j = 0)`.
- Avoid `decide`/`native_decide` on `cell` at large t: the recursion is exponential and
  native_decide is forbidden.
- Casts: `(t : ℤ)` vs `((t+1 : ℕ) : ℤ)`; use `push_cast` before `omega`/`linarith`.

## Orchestrator notes (round 3)
- STOP proving concrete values (`cell 137 5 0 0 = ...`): they do not help the induction.
- `r1_all_false` / `r1_all_true` take `i j : ℕ`; restate them with `i j : ℤ` (same proof).
- `r2_l1_step` failed because it is FALSE as stated. Correct version (t : ℕ):
  `((t:ℤ) + 1 < |i| + |j|) → (t:ℤ) < |i + 1| + |j| ∧ (t:ℤ) < |i - 1| + |j| ∧ (t:ℤ) < |i| + |j + 1| ∧ (t:ℤ) < |i| + |j - 1|`
  Proof: `abs_sub_abs_le_abs_sub`-style bounds, or `cases abs_cases i; cases abs_cases (i+1); ... <;> omega`.
- Then the main theorem: `intro t; induction t with | zero => ... | succ t ih => intro i j h; ...`,
  get the five IH facts from the l1_step lemma, split `Nat.mod_two_eq_zero_or_one t`, and apply the
  ℤ versions of all_false / all_true, then fix the parity with `omega`/`simp`.

## Simulation facts for after the light cone (see notes/findings.md)
- x-axis, t >= 13: cells with t - x >= 10 satisfy cell(t+6, x, 0) = cell(t, x, 0) (period 6).
- x-axis, t >= 8: cells with t - x < 10 satisfy cell(t+4, x+4, 0) = cell(t, x, 0) (front moves 4 per 4 steps).
- No simple 2D period-6 law exists, so axis facts need an off-axis invariant.

## Orchestrator notes (after run 1, 2026-12-13)
- The |.| advice above caused the run-1 failures. State the cone LINEARLY and prove that first:
  `∀ t : ℕ, ∀ i j : ℤ, ((t:ℤ) < i + j ∨ (t:ℤ) < i - j ∨ (t:ℤ) < j - i ∨ (t:ℤ) < -i - j) → cell 137 t i j = decide (t % 2 = 1)`
  by `intro t; induction t with ...` (all i j at once); each neighbour hypothesis is then plain `omega`.
  Then the main theorem: `|i|+|j| > t` implies the disjunction (`simp only [abs_eq_max_neg] at *; omega`).
- Prior work: a full proof of A279141-44 is posted in lefttosolve2/open-math-agents PR #274756
  (Codex/GPT-6, unmerged). Its lemma `Front137.outside` is exactly the linear cone above.
