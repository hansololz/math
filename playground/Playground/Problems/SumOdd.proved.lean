import Mathlib

/-- The sum of the first n odd numbers is n²:  1 + 3 + 5 + ... + (2n-1) = n². -/
theorem sum_first_odds (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  have h_main : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp [Nat.succ_eq_add_one, pow_two, mul_add, mul_one, add_mul, add_assoc]
      <;> ring_nf at *
      <;> omega
  exact h_main
