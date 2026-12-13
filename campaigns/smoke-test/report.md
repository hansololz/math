# Campaign `smoke-test`
Updated 2026-12-12 15:08 | rounds 2 | compute 0.2 h

**Main theorem `nicomachus`: OPEN** (4 attempts)

Lemmas: 5 proven, 1 failed, 0 invalid statements

## Proven (verified by Lean, in Proven.lean)
- `theorem r1_zero : ∑ i ∈ range 1, i ^ 3 = (∑ i ∈ range 1, i) ^ 2` - base case n = 0, verifies the statement for the smallest input
- `theorem r1_sum_range_pow_three_succ (n : ℕ) :
    ∑ i ∈ range (n + 1), i ^ 3 = ∑ i ∈ range n, i ^ 3 + n ^ 3` - recurrence for the sum of cubes needed for induction
- `theorem r1_sum_range_mul_two (n : ℕ) :
    2 * ∑ i ∈ range (n + 1), i = n * (n + 1)` - Gauss formula in multiplied‑out form, avoiding division
- `theorem r2_nic_1 :
    ∑ i ∈ range (1 + 1), i ^ 3 = (∑ i ∈ range (1 + 1), i) ^ 2` - verifies the theorem for the small case n = 1 (used as a concrete check)
- `theorem r2_nic_2 :
    ∑ i ∈ range (2 + 1), i ^ 3 = (∑ i ∈ range (2 + 1), i) ^ 2` - verifies the theorem for the small case n = 2 (used as a concrete check)

## Failed (last 15)
- `theorem r2_sum_range_pow_three_mul_four (n : ℕ) :
    4 * ∑ i ∈ range (n + 1), i ^ 3 = (n * (n + 1)) ^ 2`

## Rounds
- round 1: 3/3 proven
- round 2: 2/3 proven
