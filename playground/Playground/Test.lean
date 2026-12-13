import Mathlib

-- Proof written by Goedel-Prover-V2-8B in the setup test.
theorem my_add_sq_le (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
