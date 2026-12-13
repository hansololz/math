import Mathlib

open Nat

/-- A powerful number: every prime factor `p` of `n` has `p ^ 2 ∣ n`.
Same as `Nat.Full 2` / `Powerful` in formal-conjectures. -/
def Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

instance (n : ℕ) : Decidable (Powerful n) := by
  unfold Powerful; infer_instance


