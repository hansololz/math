# Erdős #364 (weak variant): no four consecutive powerful numbers

`Powerful n` means: every prime p dividing n also has p² ∣ n (so 0 and 1 are powerful).
Main theorem: there is no n with n, n+1, n+2, n+3 all powerful.

Status: textbook fact. (The open Erdős #364 asks about THREE consecutive powerful numbers.)
Source: erdosproblems.com/364, formal-conjectures ErdosProblems/364.lean.

## Proof idea
Among four consecutive numbers one is ≡ 2 (mod 4). Such an m is not powerful:
2 ∣ m (so 2 ∈ m.primeFactors, and m ≠ 0), but 4 ∤ m.

## Suggested stepping stones
1. `∀ m, m % 4 = 2 → 2 ∈ m.primeFactors`  (use `Nat.mem_primeFactors`, `Nat.prime_two`, m ≠ 0).
2. `∀ m, m % 4 = 2 → ¬ 2 ^ 2 ∣ m`  (omega after `Nat.dvd_iff_mod_eq_zero`).
3. `∀ m, m % 4 = 2 → ¬ Powerful m`  (combine 1 and 2; unfold Powerful).
4. `∀ n, n % 4 = 2 ∨ (n+1) % 4 = 2 ∨ (n+2) % 4 = 2 ∨ (n+3) % 4 = 2`  (omega).
5. Small cases by computation: `¬ Powerful 2`, `¬ Powerful 6`, `Powerful 8`, `Powerful 9` (`decide`).

## Lean tips
- `unfold Powerful` or `simp only [Powerful]` to expose the definition.
- `Nat.mem_primeFactors : p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0`.
- `omega` handles `%` and linear facts; `Nat.dvd_iff_mod_eq_zero` turns ∣ into %.
- Finish the main theorem with `rintro ⟨n, h0, h1, h2, h3⟩` and case analysis on lemma 4.
