# Campaign `erdos167-three-mul`
Updated 2026-12-13 03:15 | rounds 4 | compute 2.5 h

**Main theorem `erdos_167_three_mul`: OPEN** (6 attempts)

Lemmas: 6 proven, 5 failed, 8 invalid statements

## Proven (verified by Lean, in Proven.lean)
- `theorem r1_isNClique_card_eq_three (G : SimpleGraph V) {t : Finset V}
    (ht : G.IsNClique 3 t) : t.card = 3` [prover] - obtains the cardinality of a triangle, needed to bound edge counts.
- `theorem r1_triangle_edge_mem_edgeSet (G : SimpleGraph V) {t : Finset V}
    (ht : G.IsNClique 3 t) {a b : V}
    (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : s(a,b) ∈ G.edgeSet` [prover] - each edge of a triangle lies in the graph's edge set.
- `theorem r1_packing_inter_card_le_one (G : SimpleGraph V) {T : Finset (Finset V)}
    (hT : IsTrianglePacking G T) {t s : Finset V}
    (ht : t ∈ T) (hs : s ∈ T) (hne : t ≠ s) : (t ∩ s).card ≤ 1` [prover] - distinct triangles in a packing have at most one vertex in common.
- `theorem r1_deleteEdges_adj_iff (G : SimpleGraph V) (S : Set (Sym2 V)) {a b : V} :
    (G.deleteEdges S).Adj a b ↔ G.Adj a b ∧ s(a,b) ∉ S` [tactics]
- `theorem r1_triangle_edges_not_in_S (G : SimpleGraph V) (S : Set (Sym2 V))
    {u : Finset V}
    (hu : (G.deleteEdges S).IsNClique 3 u) {a b : V}
    (ha : a ∈ u) (hb : b ∈ u) (hab : a ≠ b) : s(a,b) ∉ S` [prover] - a triangle that survives after deleting edges S must use only edges outside S.
- `theorem r4_triangle_in_deleteEdges_not_in_T (G : SimpleGraph V) (T : Finset (Finset V))
    (hT : IsTrianglePacking G T) (S : Finset (Sym2 V))
    (hS_subset : (S : Set (Sym2 V)) ⊆ G.edgeSet)
    (hS_edges : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a,b) ∈ S)
    {u : Finset V}
    (hu : (G.deleteEdges (S : Set (Sym2 V))).IsNClique 3 u) :
    u ∉ T` [prover]

## Failed (last 15)
- `theorem r1_insert_into_packing_is_packing (G : SimpleGraph V) {T : Finset (Finset V)}
    (hT : IsTrianglePacking G T) {u : Finset V}
    (hu : G.IsNClique 3 u) (hu_not_mem : u ∉ T)
    (h_inter : ∀ t ∈ T, (t ∩ u).card ≤ 1) : IsTrianglePacking G (insert u T)`
- `theorem r2_exists_max_packing (G : SimpleGraph V) :
    ∃ T, IsTrianglePacking G T ∧ ∀ T', IsTrianglePacking G T' → T.card ≥ T'.card`
- `theorem r3_insert_into_packing_is_packing {V} [DecidableEq V] (G : SimpleGraph V)
    {T : Finset (Finset V)} (hT : IsTrianglePacking G T) {u : Finset V}
    (hu : G.IsNClique 3 u) (hu_not_mem : u ∉ T)
    (h_inter : ∀ t ∈ T, (t ∩ u).card ≤ 1) :
    IsTrianglePacking G (insert u T)`
- `theorem r3_exists_max_packing {V} [DecidableEq V] (G : SimpleGraph V) :
    ∃ T, IsTrianglePacking G T ∧
      ∀ T', IsTrianglePacking G T' → T.card ≥ T'.card`
- `theorem r4_exists_edge_set_of_packing (G : SimpleGraph V) (T : Finset (Finset V))
    (hT : IsTrianglePacking G T) :
    ∃ S : Finset (Sym2 V),
      (S : Set (Sym2 V)) ⊆ G.edgeSet ∧
      S.card ≤ 3 * T.card ∧
      ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a,b) ∈ S`

## Rounds
- round 1: 5/6 proven
- round 2: 0/1 proven
- round 3: 0/2 proven
