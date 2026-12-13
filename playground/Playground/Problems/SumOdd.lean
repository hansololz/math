import Mathlib

/-- The sum of the first n odd numbers is n²:  1 + 3 + 5 + ... + (2n-1) = n². -/
theorem sum_first_odds (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  sorry
