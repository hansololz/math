import Mathlib

open Nat

/-- A powerful number: every prime factor `p` of `n` has `p ^ 2 ∣ n`.
Same as `Nat.Full 2` / `Powerful` in formal-conjectures. -/
def Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

instance (n : ℕ) : Decidable (Powerful n) := by
  unfold Powerful; infer_instance

/-- Erdős #364, weak variant: no four consecutive powerful numbers. -/

theorem r1_not_divisible_by_four_mod4_eq2 (m : ℕ) (h : m % 4 = 2) : ¬ 4 ∣ m := by
  have h_main : ¬ 4 ∣ m := by
    intro h_div
    -- Assume for contradiction that 4 divides m
    have h₁ : m % 4 = 0 := by
      -- If 4 divides m, then m % 4 = 0
      omega
    -- But we are given that m % 4 = 2, which is a contradiction
    omega
  exact h_main

theorem r1_mod4_eq2_in_consecutive (n : ℕ) :
    n % 4 = 2 ∨ (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2 := by
  have h_main : n % 4 = 2 ∨ (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2 := by
    have h₁ : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      omega
    rcases h₁ with (h₁ | h₁ | h₁ | h₁)
    · -- Case: n % 4 = 0
      have h₂ : (n + 2) % 4 = 2 := by
        omega
      exact Or.inr (Or.inr (Or.inl h₂))
    · -- Case: n % 4 = 1
      have h₂ : (n + 1) % 4 = 2 := by
        omega
      exact Or.inr (Or.inl h₂)
    · -- Case: n % 4 = 2
      exact Or.inl h₁
    · -- Case: n % 4 = 3
      have h₂ : (n + 3) % 4 = 2 := by
        omega
      exact Or.inr (Or.inr (Or.inr h₂))
  exact h_main

theorem r2_2_dvd_mod4_eq2 (m : ℕ) (h : m % 4 = 2) : 2 ∣ m := by
  have h_main : 2 ∣ m := by
    have h₁ : m % 4 = 2 := h
    have h₂ : m % 2 = 0 := by
      have h₃ := h₁
      have h₄ : m % 4 = 2 := h₁
      omega
    -- Since m % 2 = 0, 2 divides m
    omega
  exact h_main
