import Mathlib

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- `T` is a family of edge-disjoint triangles in `G`: every member is a triangle of `G`, and
two distinct members share at most one vertex. -/
def IsTrianglePacking [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).Pairwise (fun s t ↦ (s ∩ t).card ≤ 1)

/-- `G` can be made triangle-free by deleting at most `m` of its edges. -/
def CanBeMadeTriangleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card ≤ m ∧
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem r1_isNClique_card_eq_three (G : SimpleGraph V) {t : Finset V}
    (ht : G.IsNClique 3 t) : t.card = 3 := by
  have h_card : t.card = 3 := by
    have h₁ : t.card = 3 := ht.2
    exact h₁
  
  exact h_card

theorem r1_triangle_edge_mem_edgeSet (G : SimpleGraph V) {t : Finset V}
    (ht : G.IsNClique 3 t) {a b : V}
    (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : s(a,b) ∈ G.edgeSet := by
  have h_adj : G.Adj a b := by
    have h₁ : G.Adj a b := by
      have h₂ : a ∈ t := ha
      have h₃ : b ∈ t := hb
      have h₄ : a ≠ b := hab
      have h₅ : G.IsClique t := ht.1
      have h₆ : G.Adj a b := by
        apply h₅
        <;> simp_all [Finset.mem_singleton]
        <;> aesop
      exact h₆
    exact h₁
  
  have h_main : s(a, b) ∈ G.edgeSet := by
    have h₁ : G.Adj a b := h_adj
    have h₂ : s(a, b) ∈ G.edgeSet := by
      -- Use the fact that `G.Adj a b` is equivalent to `s(a, b) ∈ G.edgeSet`
      simpa [SimpleGraph.mem_edgeSet] using h₁
    exact h₂
  
  exact h_main

theorem r1_packing_inter_card_le_one (G : SimpleGraph V) {T : Finset (Finset V)}
    (hT : IsTrianglePacking G T) {t s : Finset V}
    (ht : t ∈ T) (hs : s ∈ T) (hne : t ≠ s) : (t ∩ s).card ≤ 1 := by
  have h_main : (t ∩ s).card ≤ 1 := by
    have h₁ : (T : Set (Finset V)).Pairwise (fun s t ↦ (s ∩ t).card ≤ 1) := hT.2
    have h₂ : t ≠ s := hne
    have h₃ : (t ∩ s).card ≤ 1 := by
      have h₄ : (t ∩ s).card ≤ 1 := by
        -- Use the pairwise intersection condition to get the desired result
        have h₅ : (t ∩ s).card ≤ 1 := by
          -- Apply the pairwise intersection condition
          have h₆ := h₁ (by simpa using ht) (by simpa using hs) h₂
          simpa using h₆
        exact h₅
      exact h₄
    exact h₃
  exact h_main

theorem r1_deleteEdges_adj_iff (G : SimpleGraph V) (S : Set (Sym2 V)) {a b : V} :
    (G.deleteEdges S).Adj a b ↔ G.Adj a b ∧ s(a,b) ∉ S := by
  first
      | (decide; done)
      | (decide +kernel; done)
      | (omega; done)
      | (norm_num [IsTrianglePacking, CanBeMadeTriangleFree]; done)
      | (simp [IsTrianglePacking, CanBeMadeTriangleFree]; done)
      | (norm_num [IsTrianglePacking, CanBeMadeTriangleFree, SimpleGraph.deleteEdges_adj, SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.adj_congr_of_sym2, SimpleGraph.Subgraph.adj_congr_of_sym2] <;> omega)
      | (simp [IsTrianglePacking, CanBeMadeTriangleFree, SimpleGraph.deleteEdges_adj, SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.adj_congr_of_sym2, SimpleGraph.Subgraph.adj_congr_of_sym2] at * <;> omega)
      | (simp only [abs_eq_max_neg] at * <;> omega)
      | (grind [IsTrianglePacking, CanBeMadeTriangleFree, SimpleGraph.deleteEdges_adj, SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.adj_congr_of_sym2, SimpleGraph.Subgraph.adj_congr_of_sym2]; done)
      | (aesop; done)
      | (nlinarith; done)
      | (positivity; done)

theorem r1_triangle_edges_not_in_S (G : SimpleGraph V) (S : Set (Sym2 V))
    {u : Finset V}
    (hu : (G.deleteEdges S).IsNClique 3 u) {a b : V}
    (ha : a ∈ u) (hb : b ∈ u) (hab : a ≠ b) : s(a,b) ∉ S := by
  have h_main : s(a, b) ∉ S := by
    by_contra h
    have h₁ : (G.deleteEdges S).Adj a b := by
      have h₂ : (G.deleteEdges S).IsNClique 3 u := hu
      have h₃ : a ∈ u := ha
      have h₄ : b ∈ u := hb
      have h₅ : a ≠ b := hab
      have h₆ : (G.deleteEdges S).IsClique u := h₂.1
      have h₇ : (G.deleteEdges S).Adj a b := by
        apply h₆
        <;> simp_all [Finset.mem_singleton]
        <;> aesop
      exact h₇
    have h₂ : ¬(G.deleteEdges S).Adj a b := by
      have h₃ : s(a, b) ∈ S := h
      have h₄ : (G.deleteEdges S).Adj a b ↔ G.Adj a b ∧ s(a, b) ∉ S := by
        rw [r1_deleteEdges_adj_iff]
      have h₅ : ¬(G.deleteEdges S).Adj a b := by
        rw [h₄]
        simp [h₃]
      exact h₅
    exact h₂ h₁
  exact h_main

theorem r4_triangle_in_deleteEdges_not_in_T (G : SimpleGraph V) (T : Finset (Finset V))
    (hT : IsTrianglePacking G T) (S : Finset (Sym2 V))
    (hS_subset : (S : Set (Sym2 V)) ⊆ G.edgeSet)
    (hS_edges : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a,b) ∈ S)
    {u : Finset V}
    (hu : (G.deleteEdges (S : Set (Sym2 V))).IsNClique 3 u) :
    u ∉ T := by
  have h_main : u ∉ T := by
    intro h_u_in_T
    have h₁ : (G.IsNClique 3 u) := by
      have h₂ : (∀ t ∈ T, G.IsNClique 3 t) := hT.1
      have h₃ : u ∈ T := h_u_in_T
      exact h₂ u h₃
    have h₂ : (G.IsClique u) := h₁.1
    have h₃ : u.card = 3 := h₁.2
    have h₄ : u.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h] at h₃
      norm_num at h₃
    obtain ⟨a, ha⟩ := h₄
    have h₅ : a ∈ u := ha
    have h₆ : (G.IsClique u) := h₂
    have h₇ : (G.IsClique u) := h₂
    have h₈ : u.card = 3 := h₃
    have h₉ : ∃ (b : V), b ∈ u ∧ b ≠ a := by
      by_contra h
      push_neg at h
      have h₁₀ : u ⊆ {a} := by
        intro b hb
        have h₁₁ : b = a := by
          by_cases h₁₂ : b = a
          · exact h₁₂
          · have h₁₃ : b ≠ a := h₁₂
            have h₁₄ : b ∈ u := hb
            have h₁₅ : b ≠ a := h₁₃
            have h₁₆ : ¬(b ∈ u ∧ b ≠ a) := by tauto
            tauto
        rw [h₁₁]
        <;> simp [ha]
      have h₁₁ : u.card ≤ 1 := by
        have h₁₂ : u ⊆ {a} := h₁₀
        have h₁₃ : u.card ≤ ({a} : Finset V).card := Finset.card_le_card h₁₂
        have h₁₄ : ({a} : Finset V).card = 1 := by simp
        linarith
      linarith
    obtain ⟨b, hb, hb_ne⟩ := h₉
    have h₁₀ : a ≠ b := by
      intro h_eq
      apply hb_ne
      simp_all
    have h₁₁ : (G.Adj a b) := by
      have h₁₂ : (G.IsClique u) := h₂
      have h₁₃ : a ∈ u := h₅
      have h₁₄ : b ∈ u := hb
      have h₁₅ : (G.Adj a b) := by
        apply h₁₂
        <;> simp_all [Finset.mem_singleton]
        <;> aesop
      exact h₁₅
    have h₁₂ : (G.deleteEdges (S : Set (Sym2 V))).Adj a b := by
      have h₁₃ : (G.deleteEdges (S : Set (Sym2 V))).IsNClique 3 u := hu
      have h₁₄ : a ∈ u := h₅
      have h₁₅ : b ∈ u := hb
      have h₁₆ : a ≠ b := h₁₀
      have h₁₇ : (G.deleteEdges (S : Set (Sym2 V))).IsClique u := h₁₃.1
      have h₁₈ : (G.deleteEdges (S : Set (Sym2 V))).Adj a b := by
        apply h₁₇
        <;> simp_all [Finset.mem_singleton]
        <;> aesop
      exact h₁₈
    have h₁₃ : s(a, b) ∉ (S : Set (Sym2 V)) := by
      have h₁₄ : (G.deleteEdges (S : Set (Sym2 V))).Adj a b ↔ G.Adj a b ∧ s(a, b) ∉ (S : Set (Sym2 V)) := by
        rw [r1_deleteEdges_adj_iff]
        <;> simp [Set.mem_coe]
      have h₁₅ : (G.deleteEdges (S : Set (Sym2 V))).Adj a b := h₁₂
      have h₁₆ : G.Adj a b ∧ s(a, b) ∉ (S : Set (Sym2 V)) := by
        rw [h₁₄] at h₁₅
        exact h₁₅
      exact h₁₆.2
    have h₁₄ : s(a, b) ∈ (S : Set (Sym2 V)) := by
      have h₁₅ : u ∈ T := h_u_in_T
      have h₁₆ : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → s(a, b) ∈ S := hS_edges u h₁₅
      have h₁₇ : a ∈ u := h₅
      have h₁₈ : b ∈ u := hb
      have h₁₉ : a ≠ b := h₁₀
      have h₂₀ : s(a, b) ∈ S := h₁₆ a h₁₇ b h₁₈ h₁₉
      exact h₂₀
    have h₁₅ : s(a, b) ∉ (S : Set (Sym2 V)) := h₁₃
    have h₁₆ : s(a, b) ∈ (S : Set (Sym2 V)) := h₁₄
    exact h₁₅ h₁₆
  exact h_main
