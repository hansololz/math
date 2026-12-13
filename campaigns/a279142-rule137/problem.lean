import Mathlib

/-!
A279142 (OEIS), from lefttosolve.com (statement `OMA.S_oeis_a279142.main`, Mathlib-only).
The `cell` and `a` definitions are copied verbatim from
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a279142.lean

The open conjecture (Chai Wah Wu, May 2024) is in brief.md. The main theorem below is a
tractable first step toward it: the light-cone / background lemma.
-/

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A279142(n): the number whose decimal digits (each 0 or 1), from most to least significant,
are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 137 n k 0 then (10 : ℤ) ^ (n - k) else 0

/-- Light cone: outside the L1 ball of radius `t`, the Rule 137 automaton is still the uniform
background, which is OFF at even times and ON at odd times. -/
theorem rule137_light_cone :
    ∀ t : ℕ, ∀ i j : ℤ, (t : ℤ) < |i| + |j| → cell 137 t i j = decide (t % 2 = 1) := by
  sorry
