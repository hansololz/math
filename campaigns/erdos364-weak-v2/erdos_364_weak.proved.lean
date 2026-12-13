import Mathlib

open Nat

/-- A powerful number: every prime factor `p` of `n` has `p ^ 2 ∣ n`.
Same as `Nat.Full 2` / `Powerful` in formal-conjectures. -/
def Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

instance (n : ℕ) : Decidable (Powerful n) := by
  unfold Powerful; infer_instance

/-- Erdős #364, weak variant: no four consecutive powerful numbers. -/
theorem erdos_364_weak :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3) := by
  have h_main : ∀ (n : ℕ), Powerful n → Powerful (n + 1) → Powerful (n + 2) → Powerful (n + 3) → False := by
    intro n hn hn1 hn2 hn3
    have h₁ : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h₁ with (h₁ | h₁ | h₁ | h₁)
    · -- Case n ≡ 0 mod 4
      have h₂ : 2 ∈ (n + 2).primeFactors := by
        have h₂₁ : 2 ∣ n + 2 := by
          omega
        have h₂₂ : 2 ∈ (n + 2).primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨by decide, h₂₁, by
            by_contra h
            have h₃ : n + 2 = 0 := by omega
            omega
          ⟩
        exact h₂₂
      have h₃ : 2 ^ 2 ∣ n + 2 := hn2 2 h₂
      have h₄ : 4 ∣ n + 2 := by simpa [pow_two] using h₃
      have h₅ : n + 2 ≡ 2 [MOD 4] := by
        omega
      have h₆ : ¬(4 ∣ n + 2) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h₇ : (n + 2) % 4 = 2 := by
          omega
        omega
      exact h₆ h₄
    · -- Case n ≡ 1 mod 4
      have h₂ : 2 ∈ (n + 1).primeFactors := by
        have h₂₁ : 2 ∣ n + 1 := by
          omega
        have h₂₂ : 2 ∈ (n + 1).primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨by decide, h₂₁, by
            by_contra h
            have h₃ : n + 1 = 0 := by omega
            omega
          ⟩
        exact h₂₂
      have h₃ : 2 ^ 2 ∣ n + 1 := hn1 2 h₂
      have h₄ : 4 ∣ n + 1 := by simpa [pow_two] using h₃
      have h₅ : n + 1 ≡ 2 [MOD 4] := by
        omega
      have h₆ : ¬(4 ∣ n + 1) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h₇ : (n + 1) % 4 = 2 := by
          omega
        omega
      exact h₆ h₄
    · -- Case n ≡ 2 mod 4
      have h₂ : 2 ∈ n.primeFactors := by
        have h₂₁ : 2 ∣ n := by
          omega
        have h₂₂ : 2 ∈ n.primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨by decide, h₂₁, by
            by_contra h
            have h₃ : n = 0 := by omega
            omega
          ⟩
        exact h₂₂
      have h₃ : 2 ^ 2 ∣ n := hn 2 h₂
      have h₄ : 4 ∣ n := by simpa [pow_two] using h₃
      have h₅ : n ≡ 2 [MOD 4] := by
        omega
      have h₆ : ¬(4 ∣ n) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h₇ : n % 4 = 2 := by
          omega
        omega
      exact h₆ h₄
    · -- Case n ≡ 3 mod 4
      have h₂ : 2 ∈ (n + 3).primeFactors := by
        have h₂₁ : 2 ∣ n + 3 := by
          omega
        have h₂₂ : 2 ∈ (n + 3).primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨by decide, h₂₁, by
            by_contra h
            have h₃ : n + 3 = 0 := by omega
            omega
          ⟩
        exact h₂₂
      have h₃ : 2 ^ 2 ∣ n + 3 := hn3 2 h₂
      have h₄ : 4 ∣ n + 3 := by simpa [pow_two] using h₃
      have h₅ : n + 3 ≡ 2 [MOD 4] := by
        omega
      have h₆ : ¬(4 ∣ n + 3) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h₇ : (n + 3) % 4 = 2 := by
          omega
        omega
      exact h₆ h₄
  
  have h_final : ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3) := by
    intro h
    rcases h with ⟨n, hn, hn1, hn2, hn3⟩
    have h₁ : False := h_main n hn hn1 hn2 hn3
    exact h₁
  
  exact h_final
