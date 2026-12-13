# A279142 investigation notes (2026-12-12)

## Why this problem
Surveyed lefttosolve.com via its public API (`/api/problems?kind=open&sort=easiest`, details at
`/api/problems/<id>`). Of 172 problems at the two easiest levels, only 18 had no accepted proof
(the list view's `solved` flag lags; check the detail page's `solution` field). See
`lefttosolve_unsolved_easy.txt`. Cross-checked OEIS: all 18 still conjectures, except A307804
(marked proved on MathOverflow by Kurkov, Apr 2026). Rule 137 (A279141-A279144) and Rule 782
(A284024-A284027) families picked as the most elementary. One structural proof covers a whole family.

Source statement (Mathlib-only):
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a279142.lean

## Simulation findings (simulate_rule137.py, 80 steps; check_light_cone.py, 30 steps)
- Rule 137 = 0b10001001: ON iff (c=0, s=0) or (c=1, s=1) or (c=1, s=3).
- Background flips: OFF at even t, ON at odd t. Light cone: for |i|+|j| > t the cell equals
  `t % 2 = 1` (checked to t=30). This is `rule137_light_cone`, the campaign's main theorem.
- On the x-axis (j = 0, 0 <= x <= t), for t >= 13:
  - Behind the front (t - x >= 10): cell(t+6, x) = cell(t, x), so period 6 in time.
  - Near the front (t - x < 10), for t >= 8: cell(t+4, x+4) = cell(t, x), so the front pattern
    moves out 4 cells every 4 steps.
  These two facts together should explain the recurrence (characteristic factors from period 6 and
  the shifting front).
- In full 2D there is NO simple analogue: period-6 failures occur deep inside the cone
  (L1 depth up to 42, L-inf depth up to 57, t <= 80). A full proof needs a real 2D invariant.
  This is the open part.
- a(0..20) = 1, 0, 101, 0, 10101, 0, 1010101, 0, 101110101, 10100000, 10000010101, 1110000000,
  1010101110101, 10100000, 101010000010101, 1110000000, 10101010101110101, 10100000,
  1010101110000010101, 10101110000000, 101010000010101110101

## Lean notes
- `cell` is non-memoised, 5^t calls: `decide` is hopeless beyond tiny t; native_decide is banned.
- lefttosolve reductions for A279142 split the problem into period-6 steps on x <= 8
  (`cell 137 (t+6) x 0 = cell 137 t x 0`); other agents were posting reductions on 2026-12-12.

## Campaign run 1 (4.3 h): main theorem NOT proved
17 lemmas proved (see ../Proven.lean, ../report.md). Missing for the light cone:
1. all-OFF -> ON and all-ON -> OFF step lemmas with `i j : ℤ` (round-1 versions use ℕ).
2. Neighbour lemma: `(t:ℤ)+1 < |i|+|j| → (t:ℤ) < |i±1|+|j| ∧ (t:ℤ) < |i|+|j±1|`.
3. Induction on t combining them.
