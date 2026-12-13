import Mathlib

open Finset

theorem r1_zero : ∑ i ∈ range 1, i ^ 3 = (∑ i ∈ range 1, i) ^ 2 := by
  have h1 : ∑ i ∈ range 1, i ^ 3 = 0 := by
    simp [Finset.sum_range_succ, pow_three]
    <;> norm_num
  
  have h2 : ∑ i ∈ range 1, i = 0 := by
    simp [Finset.sum_range_succ]
    <;> norm_num
  
  have h3 : (∑ i ∈ range 1, i) ^ 2 = 0 := by
    rw [h2]
    <;> norm_num
  
  have h4 : ∑ i ∈ range 1, i ^ 3 = (∑ i ∈ range 1, i) ^ 2 := by
    rw [h1, h3]
    <;> norm_num
  
  exact h4

theorem r1_sum_range_pow_three_succ (n : ℕ) :
    ∑ i ∈ range (n + 1), i ^ 3 = ∑ i ∈ range n, i ^ 3 + n ^ 3 := by
  have h_main : ∑ i ∈ range (n + 1), i ^ 3 = ∑ i ∈ range n, i ^ 3 + n ^ 3 := by
    rw [Finset.sum_range_succ, add_comm]
    <;> simp [add_comm, add_left_comm, add_assoc]
    <;> ring
    <;> rfl
  
  apply h_main

theorem r1_sum_range_mul_two (n : ℕ) :
    2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
  have h_main : 2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
    have h : ∀ n : ℕ, 2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
      intro n
      induction n with
      | zero =>
        -- Base case: n = 0
        norm_num
      | succ n ih =>
        -- Inductive step: assume the statement holds for n, prove for n + 1
        simp_all [Finset.sum_range_succ, Nat.mul_succ, Nat.add_assoc]
        <;> ring_nf at *
        <;> omega
    exact h n
  exact h_main

theorem r2_nic_1 :
    ∑ i ∈ range (1 + 1), i ^ 3 = (∑ i ∈ range (1 + 1), i) ^ 2 := by
  have h_sum_range_succ : ∑ i ∈ range (1 + 1), i ^ 3 = 1 := by
    simp [Finset.sum_range_succ, pow_three]
    <;> norm_num
    <;> rfl
  
  have h_sum_range : ∑ i ∈ range (1 + 1), i = 1 := by
    simp [Finset.sum_range_succ, pow_three]
    <;> norm_num
    <;> rfl
  
  have h_main : ∑ i ∈ range (1 + 1), i ^ 3 = (∑ i ∈ range (1 + 1), i) ^ 2 := by
    rw [h_sum_range_succ, h_sum_range]
    <;> norm_num
    <;> rfl
  
  apply h_main

theorem r2_nic_2 :
    ∑ i ∈ range (2 + 1), i ^ 3 = (∑ i ∈ range (2 + 1), i) ^ 2 := by
  have h_sum_range_succ : ∑ i ∈ range (2 + 1), i ^ 3 = 1 ^ 3 + 2 ^ 3 + 0 ^ 3 := by
    simp [Finset.sum_range_succ, pow_three]
    <;> norm_num
    <;> rfl
  
  have h_sum_range : ∑ i ∈ range (2 + 1), i = 1 + 2 + 0 := by
    simp [Finset.sum_range_succ, pow_three]
    <;> norm_num
    <;> rfl
  
  have h_main : ∑ i ∈ range (2 + 1), i ^ 3 = (∑ i ∈ range (2 + 1), i) ^ 2 := by
    rw [h_sum_range_succ, h_sum_range]
    <;> norm_num
    <;> rfl
  
  apply h_main
