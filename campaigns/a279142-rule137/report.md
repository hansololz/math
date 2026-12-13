# Campaign `a279142-rule137`
Updated 2026-12-12 23:39 | rounds 4 | compute 4.3 h

**Main theorem `rule137_light_cone`: OPEN** (8 attempts)

Lemmas: 17 proven, 6 failed, 1 invalid statements

## Proven (verified by Lean, in Proven.lean)
- `theorem r1_cell_zero (i j : ℤ) : cell 137 0 i j = decide (i = 0 ∧ j = 0)` [tactics] - base case for the induction on time
- `theorem r1_bit0 : Nat.testBit 137 0 = true` [tactics] - the lowest bit of the Wolfram code 137 is 1
- `theorem r1_bit9 : Nat.testBit 137 9 = false` [tactics] - the bit 9 of the Wolfram code 137 is 0
- `theorem r1_all_false (t i j : ℕ)
    (h0 : cell 137 t i j = false)
    (h1 : cell 137 t (i + 1) j = false)
    (h2 : cell 137 t (i - 1) j = false)
    (h3 : cell 137 t i (j + 1) = false)
    (h4 : cell 137 t i (j - 1) = false) :
    cell 137 (t + 1) i j = true` [prover] - if all five neighbour cells at time t are OFF, the next cell is ON
- `theorem r1_all_true (t i j : ℕ)
    (h0 : cell 137 t i j = true)
    (h1 : cell 137 t (i + 1) j = true)
    (h2 : cell 137 t (i - 1) j = true)
    (h3 : cell 137 t i (j + 1) = true)
    (h4 : cell 137 t i (j - 1) = true) :
    cell 137 (t + 1) i j = false` [prover] - if all five neighbour cells at time t are ON, the next cell is OFF
- `theorem r1_abs_nonneg (x : ℤ) : 0 ≤ |x|` [tactics] - basic property of absolute value, used in distance arguments
- `theorem r2_cell_zero_outside (i j : ℤ) (h : |i| + |j| > 0) : cell 137 0 i j = false` [prover] - outside the initial cell at t = 0, all cells are OFF
- `theorem r2_cell_one_outside (i j : ℤ) (h : |i| + |j| > 1) : cell 137 1 i j = true` [prover] - for t = 1 outside the radius 1, the background is ON
- `theorem r2_abs_add_le (x y : ℤ) : |x + y| ≤ |x| + |y|` [tactics] - triangle inequality for absolute values, used in distance comparisons
- `theorem r2_parity_flip (t : ℕ) : (t + 1) % 2 = 1 - (t % 2)` [tactics] - parity of t+1 flips from parity of t
- `theorem r3_cell_origin_true : cell 137 0 0 0 = true` [tactics] - the origin is ON at time 0
- `theorem r3_cell_origin_false : cell 137 1 0 0 = false` [tactics] - the origin is OFF at time 1
- `theorem r3_cell_origin_true_even : cell 137 2 0 0 = true` [tactics] - the origin is ON at time 2 (even time)
- `theorem r3_cell_origin_false_odd : cell 137 3 0 0 = false` [tactics] - the origin is OFF at time 3 (odd time)
- `theorem r3_cell_origin_true_even2 : cell 137 4 0 0 = true` [tactics] - the origin is ON at time 4 (even time)
- `theorem r3_cell_origin_false_odd2 : cell 137 5 0 0 = false` [tactics] - the origin is OFF at time 5 (odd time)
- `theorem r4_parity_flip_decide (t : ℕ) :
    decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1)` [tactics] - the Boolean decide of the parity flips each step

## Failed (last 15)
- `theorem r2_l1_step (t i j : ℤ) (h : (t : ℤ) < |i| + |j|) :
    (t : ℤ) < |i + 1| + |j| ∧ (t : ℤ) < |i - 1| + |j| ∧
      (t : ℤ) < |i| + |j + 1| ∧ (t : ℤ) < |i| + |j - 1|`
- `theorem r4_origin_parity (t : ℕ) : cell 137 t 0 0 = decide (t % 2 = 0)`
- `theorem r4_background_even (t : ℕ) (i j : ℤ)
    (h_even : t % 2 = 0) (h_out : (t : ℤ) < |i| + |j|) :
    cell 137 t i j = false`
- `theorem r4_background_odd (t : ℕ) (i j : ℤ)
    (h_odd : t % 2 = 1) (h_out : (t : ℤ) < |i| + |j|) :
    cell 137 t i j = true`
- `theorem r4_norm_neighbour (t : ℕ) (i j : ℤ)
    (h : (t : ℤ) < |i| + |j|) :
    (t : ℤ) < |i + 1| + |j| ∧
    (t : ℤ) < |i - 1| + |j| ∧
    (t : ℤ) < |i| + |j + 1| ∧
    (t : ℤ) < |i| + |j - 1|`
- `theorem r4_cell_t1_boundary (i j : ℤ) (h : |i| + |j| = 1) :
    cell 137 1 i j = true`

## Rounds
- round 1: 6/6 proven
- round 2: 4/5 proven
- round 3: 6/6 proven
- round 4: 1/6 proven
