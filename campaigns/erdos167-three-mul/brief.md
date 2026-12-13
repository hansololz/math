# Erdős #167, textbook variant `three_mul`: triangle packing vs. triangle cover (factor 3)

`IsTrianglePacking G T`: every t ∈ T is a 3-clique of G, and distinct members of T share ≤ 1 vertex
(equivalently: no common edge). `CanBeMadeTriangleFree G m`: some S ⊆ G.edgeSet with S.card ≤ m
has `(G.deleteEdges S).CliqueFree 3`.
Main theorem: if every packing has card ≤ k, then G can be made triangle-free by deleting ≤ 3k edges.

Status: textbook (trivial bound). The open Erdős #167 / Tuza's conjecture asks for 2k instead of 3k
(sharp for K4). Sources: erdosproblems.com/167, formal-conjectures ErdosProblems/167.lean.
Prior work: lefttosolve.com erdos-167 has the k ≤ 1 case of the 2k bound (PR #26608,
github.com/lefttosolve2/open-math-agents); no posted proof of this 3k variant was found.

## Proof idea
Take a packing T of maximum card (card ≤ k; exists since V is finite, so there are finitely many
Finset (Finset V)). Let S = all edges of all triangles in T, i.e.
S = T.biUnion (fun t => t.sym2.filter (fun e => ¬ e.IsDiag)) (or (t ×ˢ t).image Sym2.mk filtered
to non-diagonal). Then S ⊆ G.edgeSet and S.card ≤ 3 * T.card ≤ 3k. If some triangle u survives in
G.deleteEdges S, then u is a triangle of G sharing no edge with any t ∈ T, so u ∉ T and
|u ∩ t| ≤ 1 for all t ∈ T; thus insert u T is a packing of card T.card + 1: contradiction.

## Suggested stepping stones
1. A triangle has exactly 3 edges: for t with t.card = 3, the set of non-diagonal s(a,b) with
   a,b ∈ t has card 3 (`Finset.card_eq_three` gives t = {a,b,c}; then the edge set is
   {s(a,b), s(a,c), s(b,c)}; card ≤ 3 suffices: `Finset.card_le_three`).
   Then the edge set of T has card ≤ 3 * T.card (`Finset.card_biUnion_le`, `Finset.sum_le_card_nsmul`).
2. Edges of a triangle of G are edges of G: `G.IsNClique 3 t → a ∈ t → b ∈ t → a ≠ b → G.Adj a b`
   (`SimpleGraph.IsNClique`, `IsClique`, `Set.Pairwise`), hence S ⊆ G.edgeSet (`mem_edgeSet`).
3. A 3-clique of G.deleteEdges S is a 3-clique of G none of whose edges is in S
   (`SimpleGraph.deleteEdges_adj : (G.deleteEdges s).Adj a b ↔ G.Adj a b ∧ s(a,b) ∉ s`).
4. Two 3-element sets share ≥ 2 vertices iff they share an edge: if (u ∩ t).card ≥ 2 then there are
   a ≠ b in u ∩ t (`Finset.one_lt_card`), and s(a,b) is an edge of both. So "no common edge" gives
   (u ∩ t).card ≤ 1.
5. A packing of maximum card exists: apply `Finset.exists_max_image` to
   (Finset.univ : Finset (Finset (Finset V))).filter (IsTrianglePacking G) with `Finset.card`
   (nonempty: ∅ is a packing; use `Classical.decPred` / `open Classical` for the filter).
   Alternative: `Nat.find` on the largest card, or strong induction downward from the bound k.
6. Inserting a new triangle: if T is a packing, u is a 3-clique, u ∉ T and ∀ t ∈ T, (u ∩ t).card ≤ 1,
   then insert u T is a packing (`Set.Pairwise.insert`, `Finset.coe_insert`, `Finset.inter_comm`)
   with card T.card + 1 (`Finset.card_insert_of_not_mem` / `Finset.card_insert_of_notMem`).
7. Main theorem from 1-6: `refine ⟨S, ?_, ?_, ?_⟩`; for the last goal `intro u hu` (CliqueFree 3
   means ∀ u, ¬ IsNClique 3 u), derive a packing of card T.card + 1, contradiction with maximality.
   Note u ∉ T because u's edges avoid S but every t ∈ T has its edges in S.

## Lean tips / pitfalls
- Never use `decide` over Finset (Finset V) (V is arbitrary; not decidable cheaply anyway).
- Edges are `Sym2 V`; write them `s(a, b)` (`Sym2.mk (a, b)`). `Sym2.eq_swap`, `Sym2.mem_iff`.
- `SimpleGraph.IsNClique 3 t ↔ IsClique t ∧ t.card = 3` (fields `.isClique`, `.card_eq`);
  `SimpleGraph.isNClique_iff`. `SimpleGraph.CliqueFree n := ∀ t, ¬ G.IsNClique n t`.
- `SimpleGraph.deleteEdges_adj`, `SimpleGraph.mem_edgeSet : s(a,b) ∈ G.edgeSet ↔ G.Adj a b`.
- `Finset.card_eq_three : s.card = 3 ↔ ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s = {x, y, z}`.
- Unfold the definitions with `unfold IsTrianglePacking CanBeMadeTriangleFree` or `simp only [...]`.
- Defining S inside the proof with `classical` and `set S := ... with hS` keeps goals readable.
