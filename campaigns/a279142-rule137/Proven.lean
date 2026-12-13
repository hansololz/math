import Mathlib

/-!
A279142 (OEIS), from lefttosolve.com (statement `OMA.S_oeis_a279142.main`, Mathlib-only).
The `cell` and `a` definitions are copied verbatim from
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a279142.lean

The open conjecture (Chai Wah Wu, May 2024) is in brief.md. The main theorem below is a
tractable first step toward it: the light-cone / background lemma.
-/

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A279142(n): the number whose decimal digits (each 0 or 1), from most to least significant,
are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 137 n k 0 then (10 : ℤ) ^ (n - k) else 0

theorem r1_cell_zero (i j : ℤ) : cell 137 0 i j = decide (i = 0 ∧ j = 0) := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Bool.decide_congr, Bool.decide_false, Bool.decide_iff, Bool.decide_true] <;> omega)
      | (simp [cell, a, Bool.decide_congr, Bool.decide_false, Bool.decide_iff, Bool.decide_true] at * <;> omega)
      | (grind [cell, a, Bool.decide_congr, Bool.decide_false, Bool.decide_iff, Bool.decide_true]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r1_bit0 : Nat.testBit 137 0 = true := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Nat.testBit_land, Nat.testBit_ldiff, Nat.testBit_lor, Int.testBit_bitwise] <;> omega)
      | (simp [cell, a, Nat.testBit_land, Nat.testBit_ldiff, Nat.testBit_lor, Int.testBit_bitwise] at * <;> omega)
      | (grind [cell, a, Nat.testBit_land, Nat.testBit_ldiff, Nat.testBit_lor, Int.testBit_bitwise]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r1_bit9 : Nat.testBit 137 9 = false := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Nat.testBit_eq_false_of_lt, Nat.zero_of_testBit_eq_false, Nat.testBit_land, Nat.testBit_ldiff] <;> omega)
      | (simp [cell, a, Nat.testBit_eq_false_of_lt, Nat.zero_of_testBit_eq_false, Nat.testBit_land, Nat.testBit_ldiff] at * <;> omega)
      | (grind [cell, a, Nat.testBit_eq_false_of_lt, Nat.zero_of_testBit_eq_false, Nat.testBit_land, Nat.testBit_ldiff]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r1_all_false (t i j : ℕ)
    (h0 : cell 137 t i j = false)
    (h1 : cell 137 t (i + 1) j = false)
    (h2 : cell 137 t (i - 1) j = false)
    (h3 : cell 137 t i (j + 1) = false)
    (h4 : cell 137 t i (j - 1) = false) :
    cell 137 (t + 1) i j = true := by
  have h5 : (cell 137 t i j).toNat = 0 := by
    simp_all [Bool.toNat]
    <;> aesop
  
  have h6 : (cell 137 t (i + 1) j).toNat = 0 := by
    simp_all [Bool.toNat]
    <;> aesop
  
  have h7 : (cell 137 t (i - 1) j).toNat = 0 := by
    simp_all [Bool.toNat]
    <;> aesop
  
  have h8 : (cell 137 t i (j + 1)).toNat = 0 := by
    simp_all [Bool.toNat]
    <;> aesop
  
  have h9 : (cell 137 t i (j - 1)).toNat = 0 := by
    simp_all [Bool.toNat]
    <;> aesop
  
  have h10 : cell 137 (t + 1) i j = true := by
    have h10₁ : cell 137 (t + 1) i j = (137 : ℕ).testBit ((cell 137 t i j).toNat + 2 * ((cell 137 t (i + 1) j).toNat + (cell 137 t (i - 1) j).toNat + (cell 137 t i (j + 1)).toNat + (cell 137 t i (j - 1)).toNat)) := by
      rfl
    rw [h10₁]
    have h10₂ : (cell 137 t i j).toNat = 0 := h5
    have h10₃ : (cell 137 t (i + 1) j).toNat = 0 := h6
    have h10₄ : (cell 137 t (i - 1) j).toNat = 0 := h7
    have h10₅ : (cell 137 t i (j + 1)).toNat = 0 := h8
    have h10₆ : (cell 137 t i (j - 1)).toNat = 0 := h9
    rw [h10₂, h10₃, h10₄, h10₅, h10₆]
    <;> simp [Nat.testBit_zero]
    <;> decide
  
  exact h10

theorem r1_all_true (t i j : ℕ)
    (h0 : cell 137 t i j = true)
    (h1 : cell 137 t (i + 1) j = true)
    (h2 : cell 137 t (i - 1) j = true)
    (h3 : cell 137 t i (j + 1) = true)
    (h4 : cell 137 t i (j - 1) = true) :
    cell 137 (t + 1) i j = false := by
  have h_sum : (cell 137 t i j).toNat + 2 * ((cell 137 t (i + 1) j).toNat + (cell 137 t (i - 1) j).toNat + (cell 137 t i (j + 1)).toNat + (cell 137 t i (j - 1)).toNat) = 9 := by
    have h5 : (cell 137 t i j).toNat = 1 := by
      simp_all [Bool.toNat]
      <;> aesop
    have h6 : (cell 137 t (i + 1) j).toNat = 1 := by
      simp_all [Bool.toNat]
      <;> aesop
    have h7 : (cell 137 t (i - 1) j).toNat = 1 := by
      simp_all [Bool.toNat]
      <;> aesop
    have h8 : (cell 137 t i (j + 1)).toNat = 1 := by
      simp_all [Bool.toNat]
      <;> aesop
    have h9 : (cell 137 t i (j - 1)).toNat = 1 := by
      simp_all [Bool.toNat]
      <;> aesop
    -- Summing up the contributions from each cell and their neighbors
    simp [h5, h6, h7, h8, h9]
    <;> ring_nf
    <;> norm_num
    <;> aesop
  
  have h_testBit : Nat.testBit 137 9 = false := by
    norm_num [Nat.testBit_eq_false_of_lt]
    <;> decide
  
  have h_main : cell 137 (t + 1) i j = false := by
    have h₁ : cell 137 (t + 1) i j = (137 : ℕ).testBit ((cell 137 t i j).toNat + 2 * ((cell 137 t (i + 1) j).toNat + (cell 137 t (i - 1) j).toNat + (cell 137 t i (j + 1)).toNat + (cell 137 t i (j - 1)).toNat)) := by
      rfl
    rw [h₁]
    have h₂ : (cell 137 t i j).toNat + 2 * ((cell 137 t (i + 1) j).toNat + (cell 137 t (i - 1) j).toNat + (cell 137 t i (j + 1)).toNat + (cell 137 t i (j - 1)).toNat) = 9 := h_sum
    rw [h₂]
    have h₃ : Nat.testBit 137 9 = false := h_testBit
    simp [h₃]
    <;> aesop
  
  exact h_main

theorem r1_abs_nonneg (x : ℤ) : 0 ≤ |x| := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a] <;> omega)
      | (simp [cell, a] at * <;> omega)
      | (grind [cell, a]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r2_cell_zero_outside (i j : ℤ) (h : |i| + |j| > 0) : cell 137 0 i j = false := by
  have h_main : cell 137 0 i j = false := by
    have h₁ : cell 137 0 i j = decide (i = 0 ∧ j = 0) := by
      rfl
    rw [h₁]
    have h₂ : ¬(i = 0 ∧ j = 0) := by
      intro h₃
      have h₄ : i = 0 := h₃.1
      have h₅ : j = 0 := h₃.2
      have h₆ : |i| + |j| > 0 := h
      rw [h₄, h₅] at h₆
      norm_num at h₆
      <;> simp_all [abs_of_nonneg, abs_of_nonpos, le_of_lt]
      <;> omega
    simp_all [Bool.decide_eq_false]
    <;> aesop
  exact h_main

theorem r2_cell_one_outside (i j : ℤ) (h : |i| + |j| > 1) : cell 137 1 i j = true := by
  have h₁ : cell 137 1 i j = true := by
    have h₂ : cell 137 1 i j = (137 : ℕ).testBit ((cell 137 0 i j).toNat + 2 * ((cell 137 0 (i + 1) j).toNat + (cell 137 0 (i - 1) j).toNat + (cell 137 0 i (j + 1)).toNat + (cell 137 0 i (j - 1)).toNat)) := by
      rfl
    rw [h₂]
    have h₃ : (cell 137 0 i j).toNat = 0 := by
      have h₄ : cell 137 0 i j = false := by
        by_contra h₅
        have h₆ : cell 137 0 i j = true := by
          simp_all [cell]
          <;> aesop
        have h₇ : i = 0 ∧ j = 0 := by
          simp_all [cell]
          <;> aesop
        have h₈ : |i| + |j| > 1 := h
        have h₉ : i = 0 := h₇.1
        have h₁₀ : j = 0 := h₇.2
        rw [h₉, h₁₀] at h₈
        norm_num [abs_of_nonneg, abs_of_nonpos] at h₈
        <;> linarith
      simp_all [Bool.toNat]
      <;> aesop
    have h₄ : (cell 137 0 (i + 1) j).toNat = 0 := by
      have h₅ : cell 137 0 (i + 1) j = false := by
        by_contra h₆
        have h₇ : cell 137 0 (i + 1) j = true := by
          simp_all [cell]
          <;> aesop
        have h₈ : i + 1 = 0 ∧ j = 0 := by
          simp_all [cell]
          <;> aesop
        have h₉ : i + 1 = 0 := h₈.1
        have h₁₀ : j = 0 := h₈.2
        have h₁₁ : |i| + |j| > 1 := h
        have h₁₂ : i = -1 := by linarith
        have h₁₃ : j = 0 := h₁₀
        rw [h₁₂, h₁₃] at h₁₁
        norm_num [abs_of_nonneg, abs_of_nonpos] at h₁₁
        <;> linarith
      simp_all [Bool.toNat]
      <;> aesop
    have h₅ : (cell 137 0 (i - 1) j).toNat = 0 := by
      have h₆ : cell 137 0 (i - 1) j = false := by
        by_contra h₇
        have h₈ : cell 137 0 (i - 1) j = true := by
          simp_all [cell]
          <;> aesop
        have h₉ : i - 1 = 0 ∧ j = 0 := by
          simp_all [cell]
          <;> aesop
        have h₁₀ : i - 1 = 0 := h₉.1
        have h₁₁ : j = 0 := h₉.2
        have h₁₂ : |i| + |j| > 1 := h
        have h₁₃ : i = 1 := by linarith
        have h₁₄ : j = 0 := h₁₁
        rw [h₁₃, h₁₄] at h₁₂
        norm_num [abs_of_nonneg, abs_of_nonpos] at h₁₂
        <;> linarith
      simp_all [Bool.toNat]
      <;> aesop
    have h₆ : (cell 137 0 i (j + 1)).toNat = 0 := by
      have h₇ : cell 137 0 i (j + 1) = false := by
        by_contra h₈
        have h₉ : cell 137 0 i (j + 1) = true := by
          simp_all [cell]
          <;> aesop
        have h₁₀ : i = 0 ∧ j + 1 = 0 := by
          simp_all [cell]
          <;> aesop
        have h₁₁ : i = 0 := h₁₀.1
        have h₁₂ : j + 1 = 0 := h₁₀.2
        have h₁₃ : |i| + |j| > 1 := h
        have h₁₄ : i = 0 := h₁₁
        have h₁₅ : j = -1 := by linarith
        rw [h₁₄, h₁₅] at h₁₃
        norm_num [abs_of_nonneg, abs_of_nonpos] at h₁₃
        <;> linarith
      simp_all [Bool.toNat]
      <;> aesop
    have h₇ : (cell 137 0 i (j - 1)).toNat = 0 := by
      have h₈ : cell 137 0 i (j - 1) = false := by
        by_contra h₉
        have h₁₀ : cell 137 0 i (j - 1) = true := by
          simp_all [cell]
          <;> aesop
        have h₁₁ : i = 0 ∧ j - 1 = 0 := by
          simp_all [cell]
          <;> aesop
        have h₁₂ : i = 0 := h₁₁.1
        have h₁₃ : j - 1 = 0 := h₁₁.2
        have h₁₄ : |i| + |j| > 1 := h
        have h₁₅ : i = 0 := h₁₂
        have h₁₆ : j = 1 := by linarith
        rw [h₁₅, h₁₆] at h₁₄
        norm_num [abs_of_nonneg, abs_of_nonpos] at h₁₄
        <;> linarith
      simp_all [Bool.toNat]
      <;> aesop
    have h₈ : (137 : ℕ).testBit ((cell 137 0 i j).toNat + 2 * ((cell 137 0 (i + 1) j).toNat + (cell 137 0 (i - 1) j).toNat + (cell 137 0 i (j + 1)).toNat + (cell 137 0 i (j - 1)).toNat)) = true := by
      rw [h₃, h₄, h₅, h₆, h₇]
      <;> norm_num [Nat.testBit_zero]
      <;> aesop
    simp_all [Bool.toNat]
    <;> aesop
  exact h₁

theorem r2_abs_add_le (x y : ℤ) : |x + y| ≤ |x| + |y| := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a] <;> omega)
      | (simp [cell, a] at * <;> omega)
      | (grind [cell, a]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r2_parity_flip (t : ℕ) : (t + 1) % 2 = 1 - (t % 2) := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Dioph.mod_dioph, Even.mod_even, Ordinal.mod_mod, legendreSym.mod] <;> omega)
      | (simp [cell, a, Dioph.mod_dioph, Even.mod_even, Ordinal.mod_mod, legendreSym.mod] at * <;> omega)
      | (grind [cell, a, Dioph.mod_dioph, Even.mod_even, Ordinal.mod_mod, legendreSym.mod]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r3_cell_origin_true : cell 137 0 0 0 = true := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false] <;> omega)
      | (simp [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false] at * <;> omega)
      | (grind [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r3_cell_origin_false : cell 137 1 0 0 = false := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr] <;> omega)
      | (simp [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr] at * <;> omega)
      | (grind [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r3_cell_origin_true_even : cell 137 2 0 0 = true := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false] <;> omega)
      | (simp [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false] at * <;> omega)
      | (grind [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r3_cell_origin_false_odd : cell 137 3 0 0 = false := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr] <;> omega)
      | (simp [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr] at * <;> omega)
      | (grind [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r3_cell_origin_true_even2 : cell 137 4 0 0 = true := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false] <;> omega)
      | (simp [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false] at * <;> omega)
      | (grind [cell, a, Bool.decide_true, Bool.of_decide_true, Bool.decide_congr, Bool.decide_false]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r3_cell_origin_false_odd2 : cell 137 5 0 0 = false := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr] <;> omega)
      | (simp [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr] at * <;> omega)
      | (grind [cell, a, Bool.decide_false, Bool.decide_false_iff, Bool.of_decide_false, Bool.decide_congr]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r4_parity_flip_decide (t : ℕ) :
    decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1) := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [cell, a]; done)
      | (simp [cell, a]; done)
      | (norm_num [cell, a, ComputablePred.decide, PrimrecPred.decide, PrimrecRel.decide, Nat.bit_decide_mod_two_eq_one_shiftRight_one] <;> omega)
      | (simp [cell, a, ComputablePred.decide, PrimrecPred.decide, PrimrecRel.decide, Nat.bit_decide_mod_two_eq_one_shiftRight_one] at * <;> omega)
      | (grind [cell, a, ComputablePred.decide, PrimrecPred.decide, PrimrecRel.decide, Nat.bit_decide_mod_two_eq_one_shiftRight_one]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)
