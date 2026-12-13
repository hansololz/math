# Campaign `erdos364-weak`
Updated 2026-12-12 17:16 | rounds 2 | compute 1.5 h

**Main theorem `erdos_364_weak`: PROVEN** (8 attempts)

Lemmas: 3 proven, 6 failed, 0 invalid statements

## Proven (verified by Lean, in Proven.lean)
- `theorem r1_not_divisible_by_four_mod4_eq2 (m : ℕ) (h : m % 4 = 2) : ¬ 4 ∣ m` - any number congruent to `2` modulo `4` is not divisible by `4`
- `theorem r1_mod4_eq2_in_consecutive (n : ℕ) :
    n % 4 = 2 ∨ (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2` - among four consecutive numbers one is congruent to `2` modulo `4`
- `theorem r2_2_dvd_mod4_eq2 (m : ℕ) (h : m % 4 = 2) : 2 ∣ m` - 2 divides any number congruent to 2 mod 4

## Failed (last 15)
- `theorem r1_mem_primeFactors_mod4_eq2 (m : ℕ) (h : m % 4 = 2) : 2 ∈ m.primeFactors`
- `theorem r1_not_powerful_mod4_eq2 (m : ℕ) (h : m % 4 = 2) : ¬ Powerful m`
- `theorem r1_not_powerful_two : ¬ Powerful 2`
- `theorem r1_not_powerful_six : ¬ Powerful 6`
- `theorem r2_powerful_eight : Powerful 8`
- `theorem r2_powerful_nine : Powerful 9`

## Rounds
- round 1: 2/6 proven
- round 2: 1/3 proven
