import Mathlib

/-- Warm-up: n³ + 5n is always divisible by 6. -/
theorem six_dvd_cube_add (n : ℕ) : 6 ∣ n ^ 3 + 5 * n := by
  have h_main : 6 ∣ n ^ 3 + 5 * n := by
    have h : n ^ 3 % 6 = n % 6 := by
      have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      rcases this with (h | h | h | h | h | h) <;>
      simp [h, pow_three, Nat.mul_mod, Nat.add_mod, Nat.pow_mod]
      <;>
      norm_num <;>
      ring_nf <;>
      omega
    have h₁ : (n ^ 3 + 5 * n) % 6 = 0 := by
      omega
    omega
  exact h_main
