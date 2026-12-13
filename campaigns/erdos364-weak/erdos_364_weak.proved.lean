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

theorem erdos_364_weak :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3) := by
  have h_main : ∀ (n : ℕ), ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3)) := by
    intro n h
    have h₁ : Powerful n := h.1
    have h₂ : Powerful (n + 1) := h.2.1
    have h₃ : Powerful (n + 2) := h.2.2.1
    have h₄ : Powerful (n + 3) := h.2.2.2
    have h₅ : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h₅ with (h₅ | h₅ | h₅ | h₅)
    · -- Case: n ≡ 0 mod 4
      have h₆ : (n + 2) % 4 = 2 := by omega
      have h₇ : ¬Powerful (n + 2) := by
        intro h₇
        have h₈ : ∀ p ∈ (n + 2).primeFactors, p ^ 2 ∣ (n + 2) := h₇
        have h₉ : 2 ∣ (n + 2) := by
          have h₁₀ : 2 ∣ (n + 2) := by
            have h₁₁ : 2 ∣ (n + 2) := by
              -- Prove that 2 divides n + 2
              have h₁₂ : n % 4 = 0 := h₅
              have h₁₃ : (n + 2) % 4 = 2 := by omega
              have h₁₄ : 2 ∣ (n + 2) := by
                omega
              exact h₁₄
            exact h₁₁
          exact h₁₀
        have h₁₀ : 2 ∈ (n + 2).primeFactors := by
          -- Prove that 2 is a prime factor of n + 2
          have h₁₁ : 2 ∣ (n + 2) := h₉
          have h₁₂ : 2 ∈ (n + 2).primeFactors := by
            apply Nat.mem_primeFactors.mpr
            exact ⟨by decide, h₁₁, by
              -- Prove that n + 2 ≠ 0
              omega⟩
          exact h₁₂
        have h₁₁ : 2 ^ 2 ∣ (n + 2) := h₈ 2 h₁₀
        have h₁₂ : 4 ∣ (n + 2) := by simpa [pow_two] using h₁₁
        have h₁₃ : (n + 2) % 4 = 0 := by omega
        omega
      exact h₇ h₃
    · -- Case: n ≡ 1 mod 4
      have h₆ : (n + 1) % 4 = 2 := by omega
      have h₇ : ¬Powerful (n + 1) := by
        intro h₇
        have h₈ : ∀ p ∈ (n + 1).primeFactors, p ^ 2 ∣ (n + 1) := h₇
        have h₉ : 2 ∣ (n + 1) := by
          have h₁₀ : 2 ∣ (n + 1) := by
            have h₁₁ : 2 ∣ (n + 1) := by
              -- Prove that 2 divides n + 1
              have h₁₂ : n % 4 = 1 := h₅
              have h₁₃ : (n + 1) % 4 = 2 := by omega
              have h₁₄ : 2 ∣ (n + 1) := by
                omega
              exact h₁₄
            exact h₁₁
          exact h₁₀
        have h₁₀ : 2 ∈ (n + 1).primeFactors := by
          -- Prove that 2 is a prime factor of n + 1
          have h₁₁ : 2 ∣ (n + 1) := h₉
          have h₁₂ : 2 ∈ (n + 1).primeFactors := by
            apply Nat.mem_primeFactors.mpr
            exact ⟨by decide, h₁₁, by
              -- Prove that n + 1 ≠ 0
              omega⟩
          exact h₁₂
        have h₁₁ : 2 ^ 2 ∣ (n + 1) := h₈ 2 h₁₀
        have h₁₂ : 4 ∣ (n + 1) := by simpa [pow_two] using h₁₁
        have h₁₃ : (n + 1) % 4 = 0 := by omega
        omega
      exact h₇ h₂
    · -- Case: n ≡ 2 mod 4
      have h₆ : n % 4 = 2 := h₅
      have h₇ : ¬Powerful n := by
        intro h₇
        have h₈ : ∀ p ∈ n.primeFactors, p ^ 2 ∣ n := h₇
        have h₉ : 2 ∣ n := by
          have h₁₀ : 2 ∣ n := by
            have h₁₁ : 2 ∣ n := by
              -- Prove that 2 divides n
              have h₁₂ : n % 4 = 2 := h₅
              have h₁₃ : 2 ∣ n := by
                omega
              exact h₁₃
            exact h₁₁
          exact h₁₀
        have h₁₀ : 2 ∈ n.primeFactors := by
          -- Prove that 2 is a prime factor of n
          have h₁₁ : 2 ∣ n := h₉
          have h₁₂ : 2 ∈ n.primeFactors := by
            apply Nat.mem_primeFactors.mpr
            exact ⟨by decide, h₁₁, by
              -- Prove that n ≠ 0
              omega⟩
          exact h₁₂
        have h₁₁ : 2 ^ 2 ∣ n := h₈ 2 h₁₀
        have h₁₂ : 4 ∣ n := by simpa [pow_two] using h₁₁
        have h₁₃ : n % 4 = 0 := by omega
        omega
      exact h₇ h₁
    · -- Case: n ≡ 3 mod 4
      have h₆ : (n + 3) % 4 = 2 := by omega
      have h₇ : ¬Powerful (n + 3) := by
        intro h₇
        have h₈ : ∀ p ∈ (n + 3).primeFactors, p ^ 2 ∣ (n + 3) := h₇
        have h₉ : 2 ∣ (n + 3) := by
          have h₁₀ : 2 ∣ (n + 3) := by
            have h₁₁ : 2 ∣ (n + 3) := by
              -- Prove that 2 divides n + 3
              have h₁₂ : n % 4 = 3 := h₅
              have h₁₃ : (n + 3) % 4 = 2 := by omega
              have h₁₄ : 2 ∣ (n + 3) := by
                omega
              exact h₁₄
            exact h₁₁
          exact h₁₀
        have h₁₀ : 2 ∈ (n + 3).primeFactors := by
          -- Prove that 2 is a prime factor of n + 3
          have h₁₁ : 2 ∣ (n + 3) := h₉
          have h₁₂ : 2 ∈ (n + 3).primeFactors := by
            apply Nat.mem_primeFactors.mpr
            exact ⟨by decide, h₁₁, by
              -- Prove that n + 3 ≠ 0
              omega⟩
          exact h₁₂
        have h₁₁ : 2 ^ 2 ∣ (n + 3) := h₈ 2 h₁₀
        have h₁₂ : 4 ∣ (n + 3) := by simpa [pow_two] using h₁₁
        have h₁₃ : (n + 3) % 4 = 0 := by omega
        omega
      exact h₇ h₄
  intro h
  rcases h with ⟨n, hn⟩
  have h₁ : ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3)) := h_main n
  exact h₁ hn
