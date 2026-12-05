module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.GraphCollapse

/-!
# Iterated Vertex Collapse, Connectivity Preservation, and Reduction to `K_2`

Formalizes the combined single-vertex collapse (`collapseVertex`), iterated collapse along a vertex
list (`collapseVertexList`), preservation of reachability and connectedness under star-clique and
iterated vertex collapse, and reduction of any finite connected graph to `K_2` or a single vertex
(Section 2 of Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on Arbitrary Graphs*,
`arXiv:2111.02471`, `journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.collapseVertex`, `Papers.arxiv_2111_02471.collapseVertex_def`,
  `Papers.arxiv_2111_02471.collapseVertexWeight`,
  `Papers.arxiv_2111_02471.collapseVertexWeight_def`, `Papers.arxiv_2111_02471.collapseStep`,
  `Papers.arxiv_2111_02471.collapseStep_def`, `Papers.arxiv_2111_02471.collapseVertexList`,
  `Papers.arxiv_2111_02471.collapseVertexList_def`,
  `Papers.arxiv_2111_02471.vertexSet_collapseVertex`,
  `Papers.arxiv_2111_02471.collapseVertex_simple`,
  `Papers.arxiv_2111_02471.collapseVertex_isPosWeight`,
  `Papers.arxiv_2111_02471.vertexSet_collapseVertexList`,
  `Papers.arxiv_2111_02471.collapseVertexList_simple`,
  `Papers.arxiv_2111_02471.collapseVertexList_isPosWeight`,
  `Papers.arxiv_2111_02471.collapseVertexList_cons`,
  `Papers.arxiv_2111_02471.collapseVertexList_append`: combined star-clique and simplification
  step, iterated over vertex lists.
* `Papers.arxiv_2111_02471.starClique_preconnected`,
  `Papers.arxiv_2111_02471.starClique_connected`,
  `Papers.arxiv_2111_02471.collapseVertex_preconnected`,
  `Papers.arxiv_2111_02471.collapseVertex_connected`,
  `Papers.arxiv_2111_02471.collapseVertexList_preconnected`,
  `Papers.arxiv_2111_02471.collapseVertexList_connected`: preservation of reachability and
  connectedness under collapsing operations.
* `Papers.arxiv_2111_02471.exists_collapseVertexList_to_k2`,
  `Papers.arxiv_2111_02471.exists_collapseVertexList_to_singleton`: reduction of any finite
  connected graph to an edge between two prescribed vertices or to a single prescribed vertex.

## Source correspondence

Anchored strictly to `journal.tex` (Section 2, lines 300–356):

* Combined and iterated collapse (`collapseVertex`, `collapseVertexWeight`, `collapseStep`,
  `collapseVertexList`).
* Lemma `\label{lemma:connectivity}` (`starClique_preconnected`, `starClique_connected`,
  `collapseVertex_preconnected`, `collapseVertex_connected`, `collapseVertexList_preconnected`,
  `collapseVertexList_connected`).
* Lemma `\label{theorem:reducetok2}` (`exists_collapseVertexList_to_k2`,
  `exists_collapseVertexList_to_singleton`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section IteratedCollapse

variable {α β : Type*}

/-- Combined star-clique operation at vertex `v` followed by full parallel-edge simplification. -/
@[expose]
def collapseVertex (G : Graph α β) (v : α) : Graph α (Sym2 α) :=
  collapseMultiEdges (starClique G v)

/-- Definitional expansion of `collapseVertex`. -/
theorem collapseVertex_def (G : Graph α β) (v : α) :
    collapseVertex G v = collapseMultiEdges (starClique G v) := rfl

/-- Combined edge weights for `collapseVertex G v`, taking LCMs of `starCliqueWeight G A v` over
parallel edges. -/
noncomputable def collapseVertexWeight (G : Graph α β) (A : β → ℕ) (v : α) : Sym2 α → ℕ :=
  collapseMultiEdgesWeight (starClique G v) (starCliqueWeight G A v)

/-- Definitional expansion of `collapseVertexWeight`. -/
theorem collapseVertexWeight_def (G : Graph α β) (A : β → ℕ) (v : α) :
    collapseVertexWeight G A v =
      collapseMultiEdgesWeight (starClique G v) (starCliqueWeight G A v) := by
  rfl

/-- One vertex-collapse step on a simple-edge-type pair `(H, B)` at vertex `v`. -/
noncomputable def collapseStep (p : Graph α (Sym2 α) × (Sym2 α → ℕ)) (v : α) :
    Graph α (Sym2 α) × (Sym2 α → ℕ) :=
  (collapseVertex p.1 v, collapseVertexWeight p.1 p.2 v)

/-- Definitional expansion of `collapseStep`. -/
theorem collapseStep_def (p : Graph α (Sym2 α) × (Sym2 α → ℕ)) (v : α) :
    collapseStep p v = (collapseVertex p.1 v, collapseVertexWeight p.1 p.2 v) := by
  rfl

/-- Iterated vertex collapse along a list `L` of vertices, starting from the parallel-edge
simplification `(collapseMultiEdges G, collapseMultiEdgesWeight G A)`. -/
noncomputable def collapseVertexList (G : Graph α β) (A : β → ℕ) (L : List α) :
    Graph α (Sym2 α) × (Sym2 α → ℕ) :=
  L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A)

/-- Definitional expansion of `collapseVertexList`. -/
theorem collapseVertexList_def (G : Graph α β) (A : β → ℕ) (L : List α) :
    collapseVertexList G A L =
      L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A) := by
  rfl

@[simp]
theorem vertexSet_collapseVertex (G : Graph α β) (v : α) :
    V(collapseVertex G v) = V(G) \ {v} :=
  rfl

/-- Incidence characterization for `collapseVertex G v`. -/
theorem collapseVertex_isLink_iff (G : Graph α β) (v : α) (e : Sym2 α) (x y : α) :
    (collapseVertex G v).IsLink e x y ↔
      x ≠ y ∧ e = s(x, y) ∧ x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (G.Adj v x ∧ G.Adj v y)) := by
  rw [collapseVertex, collapseMultiEdges_isLink, starClique_adj_iff]
  tauto

/-- Adjacency characterization for `collapseVertex G v`. -/
theorem collapseVertex_adj_iff (G : Graph α β) (v x y : α) :
    (collapseVertex G v).Adj x y ↔
      x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (G.Adj v x ∧ G.Adj v y)) := by
  rw [collapseVertex, collapseMultiEdges_adj_iff_ne, starClique_adj_iff]
  tauto

/-- `collapseVertex G v` is always a simple graph. -/
theorem collapseVertex_simple (G : Graph α β) (v : α) : (collapseVertex G v).Simple :=
  collapseMultiEdges_simple (starClique G v)

/-- `collapseVertex G v` preserves strict positivity of edge weights. -/
theorem collapseVertex_isPosWeight {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A) (v : α) :
    IsPosWeight (collapseVertex G v) (collapseVertexWeight G A v) :=
  collapseMultiEdges_isPosWeight (starClique_isPosWeight hA v)

private theorem vertexSet_foldl_collapseStep (p : Graph α (Sym2 α) × (Sym2 α → ℕ))
    (L : List α) :
    V((L.foldl collapseStep p).1) = V(p.1) \ {x | x ∈ L} := by
  induction L generalizing p with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih]
    ext x
    simp only [collapseStep, vertexSet_collapseVertex, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, List.mem_cons, not_or]
    tauto

/-- Vertex set after collapsing a list `L` of vertices. -/
theorem vertexSet_collapseVertexList (G : Graph α β) (A : β → ℕ) (L : List α) :
    V((collapseVertexList G A L).1) = V(G) \ {x | x ∈ L} := by
  rw [collapseVertexList]
  exact vertexSet_foldl_collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A) L

private theorem foldl_collapseStep_simple (p : Graph α (Sym2 α) × (Sym2 α → ℕ))
    (hp : p.1.Simple) (L : List α) :
    (L.foldl collapseStep p).1.Simple := by
  induction L generalizing p with
  | nil => exact hp
  | cons a L ih =>
    rw [List.foldl_cons]
    exact ih (collapseStep p a) (collapseVertex_simple p.1 a)

/-- The graph resulting from `collapseVertexList G A L` is always simple. -/
theorem collapseVertexList_simple (G : Graph α β) (A : β → ℕ) (L : List α) :
    (collapseVertexList G A L).1.Simple :=
  foldl_collapseStep_simple (collapseMultiEdges G, collapseMultiEdgesWeight G A)
    (collapseMultiEdges_simple G) L

private theorem foldl_collapseStep_isPosWeight (p : Graph α (Sym2 α) × (Sym2 α → ℕ))
    (hp : IsPosWeight p.1 p.2) (L : List α) :
    IsPosWeight (L.foldl collapseStep p).1 (L.foldl collapseStep p).2 := by
  induction L generalizing p with
  | nil => exact hp
  | cons a L ih =>
    rw [List.foldl_cons]
    exact ih (collapseStep p a) (collapseVertex_isPosWeight hp a)

/-- Iterated vertex collapse preserves strict positivity of edge weights. -/
theorem collapseVertexList_isPosWeight {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A)
    (L : List α) :
    IsPosWeight (collapseVertexList G A L).1 (collapseVertexList G A L).2 :=
  foldl_collapseStep_isPosWeight (collapseMultiEdges G, collapseMultiEdgesWeight G A)
    (collapseMultiEdges_isPosWeight hA) L

@[simp]
theorem collapseVertexList_nil (G : Graph α β) (A : β → ℕ) :
    collapseVertexList G A [] = (collapseMultiEdges G, collapseMultiEdgesWeight G A) := by
  rw [collapseVertexList, List.foldl_nil]

/-- Unfolding the head of a vertex collapse list. -/
theorem collapseVertexList_cons (G : Graph α β) (A : β → ℕ) (v : α) (L : List α) :
    collapseVertexList G A (v :: L) =
      L.foldl collapseStep
        (collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A) v) := by
  rw [collapseVertexList, List.foldl_cons]

/-- Splitting a vertex collapse list along concatenation. -/
theorem collapseVertexList_append (G : Graph α β) (A : β → ℕ) (L₁ L₂ : List α) :
    collapseVertexList G A (L₁ ++ L₂) = L₂.foldl collapseStep (collapseVertexList G A L₁) := by
  rw [collapseVertexList, collapseVertexList, List.foldl_append]

/-- Appending a single vertex collapse at the end of a list applies one `collapseStep`. -/
theorem collapseVertexList_append_singleton (G : Graph α β) (A : β → ℕ) (L : List α) (v : α) :
    collapseVertexList G A (L ++ [v]) = collapseStep (collapseVertexList G A L) v := by
  rw [collapseVertexList_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_collapseStep_isLink_eq (p : Graph α (Sym2 α) × (Sym2 α → ℕ))
    (hp : ∀ ⦃e x y⦄, p.1.IsLink e x y → e = s(x, y)) (L : List α) :
    ∀ ⦃e x y⦄, (L.foldl collapseStep p).1.IsLink e x y → e = s(x, y) := by
  induction L generalizing p with
  | nil => exact hp
  | cons a L ih =>
    rw [List.foldl_cons]
    exact ih (collapseStep p a) fun _ _ _ h ↦ h.2.1

/-- Every link in `(collapseVertexList G A L).1` between `x` and `y` has edge label `s(x, y)`. -/
theorem collapseVertexList_isLink_eq (G : Graph α β) (A : β → ℕ) (L : List α)
    {e : Sym2 α} {x y : α} (h : (collapseVertexList G A L).1.IsLink e x y) :
    e = s(x, y) :=
  foldl_collapseStep_isLink_eq (collapseMultiEdges G, collapseMultiEdgesWeight G A)
    (fun _ _ _ h' ↦ h'.2.1) L h

/-- `collapseVertex G v` has finitely many actual edges when `G` has finitely many actual
vertices. -/
theorem collapseVertex_finite_edgeSet (G : Graph α β) [Finite V(G)] (v : α) :
    Finite E(collapseVertex G v) := by
  have hs : (collapseVertex G v).Simple := collapseVertex_simple G v
  have hv : Finite V(collapseVertex G v) := by
    rw [vertexSet_collapseVertex]
    exact Set.Finite.to_subtype (Set.finite_coe_iff.mp ‹Finite V(G)›).sdiff
  exact finite_edgeSet_of_simple_of_finite (collapseVertex G v)

/-- `(collapseVertexList G A L).1` has finitely many actual edges when `G` has finitely many
actual vertices. -/
theorem collapseVertexList_finite_edgeSet (G : Graph α β) [Finite V(G)] (A : β → ℕ)
    (L : List α) :
    Finite E((collapseVertexList G A L).1) := by
  have hs : (collapseVertexList G A L).1.Simple := collapseVertexList_simple G A L
  have hv : Finite V((collapseVertexList G A L).1) := by
    rw [vertexSet_collapseVertexList]
    exact Set.Finite.to_subtype (Set.finite_coe_iff.mp ‹Finite V(G)›).sdiff
  exact finite_edgeSet_of_simple_of_finite (collapseVertexList G A L).1

end IteratedCollapse

section Connectivity

variable {α β : Type*}

private theorem starClique_reachable_of_isPath {G : Graph α β} (v : α) :
    ∀ {x y : α} (p : G.Walk x y), p.IsPath → x ∈ V(G) → x ≠ v → y ≠ v →
      (starClique G v).Reachable x y
  | _, _, .nil, _, hx, hxv, _ => Reachable.refl ⟨hx, hxv⟩
  | x, y, .cons e h .nil, _, _, hxv, hyv =>
    ((starClique_isLink_inl G v e x y).mpr ⟨h, hxv, hyv⟩).reachable
  | x, y, .cons (y := z) e h (.cons (y := w) f hf r), hp, _, hxv, hyv => by
    by_cases hzv : z = v
    · subst z
      have hnodup := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
      have hxw : x ≠ w := fun hEq ↦ hnodup.1.2 (hEq ▸ r.start_mem_support)
      have hwv : w ≠ v := fun hEq ↦ hnodup.2.1 (hEq ▸ r.start_mem_support)
      have hstep : (starClique G v).IsLink (Sum.inr s(x, w)) x w :=
        (starClique_isLink_inr G v s(x, w) x w).mpr
          ⟨hxw, rfl, h.symm.adj, hf.adj, hxv, hwv⟩
      have hr_path : r.IsPath := ((Walk.isPath_cons _ _ _).mp ((Walk.isPath_cons _ _ _).mp hp).1).1
      exact hstep.reachable.trans (starClique_reachable_of_isPath v r hr_path hf.right_mem hwv hyv)
    · have hq_path : (Walk.cons f hf r).IsPath := ((Walk.isPath_cons _ _ _).mp hp).1
      have hstep : (starClique G v).IsLink (Sum.inl e) x z :=
        (starClique_isLink_inl G v e x z).mpr ⟨h, hxv, hzv⟩
      exact hstep.reachable.trans
        (starClique_reachable_of_isPath v (Walk.cons f hf r) hq_path h.right_mem hzv hyv)

/-- Preconnectedness is preserved by the star-clique operation: if any two actual vertices of `G`
are reachable in `G`, then any two actual vertices of `starClique G v` are reachable in
`starClique G v`. -/
theorem starClique_preconnected {G : Graph α β} (v : α)
    (hG : ∀ ⦃x y⦄, x ∈ V(G) → y ∈ V(G) → G.Reachable x y) :
    ∀ ⦃x y⦄, x ∈ V(starClique G v) → y ∈ V(starClique G v) →
      (starClique G v).Reachable x y := by
  intro x y hx hy
  obtain ⟨p, hp⟩ := (hG hx.1 hy.1).exists_isPath
  exact starClique_reachable_of_isPath v p hp hx.1 hx.2 hy.2

/-- If `G` is connected and has at least one vertex besides `v`, then `starClique G v` is
connected. -/
theorem starClique_connected {G : Graph α β} (v : α) (hG : G.Connected)
    (hne : (V(G) \ {v}).Nonempty) :
    (starClique G v).Connected := by
  rw [connected_iff_forall_reachable] at hG ⊢
  exact ⟨hne, starClique_preconnected v hG.2⟩

/-- Preconnectedness is preserved by `collapseVertex`. -/
theorem collapseVertex_preconnected {G : Graph α β} (v : α)
    (hG : ∀ ⦃x y⦄, x ∈ V(G) → y ∈ V(G) → G.Reachable x y) :
    ∀ ⦃x y⦄, x ∈ V(collapseVertex G v) → y ∈ V(collapseVertex G v) →
      (collapseVertex G v).Reachable x y := by
  rw [collapseVertex, collapseMultiEdges_preconnected_iff]
  exact starClique_preconnected v hG

/-- Connectedness is preserved by `collapseVertex` provided `V(G) \ {v}` is nonempty. -/
theorem collapseVertex_connected {G : Graph α β} (v : α) (hG : G.Connected)
    (hne : (V(G) \ {v}).Nonempty) :
    (collapseVertex G v).Connected := by
  rw [collapseVertex, collapseMultiEdges_connected_iff]
  exact starClique_connected v hG hne

private theorem foldl_collapseStep_preconnected (p : Graph α (Sym2 α) × (Sym2 α → ℕ))
    (hp : ∀ ⦃x y⦄, x ∈ V(p.1) → y ∈ V(p.1) → p.1.Reachable x y) (L : List α) :
    ∀ ⦃x y⦄, x ∈ V((L.foldl collapseStep p).1) → y ∈ V((L.foldl collapseStep p).1) →
      (L.foldl collapseStep p).1.Reachable x y := by
  induction L generalizing p with
  | nil => exact hp
  | cons a L ih =>
    rw [List.foldl_cons]
    exact ih (collapseStep p a) (collapseVertex_preconnected a hp)

/-- Preconnectedness is preserved by `collapseVertexList`. -/
theorem collapseVertexList_preconnected {G : Graph α β}
    (hG : ∀ ⦃x y⦄, x ∈ V(G) → y ∈ V(G) → G.Reachable x y) (A : β → ℕ) (L : List α) :
    ∀ ⦃x y⦄, x ∈ V((collapseVertexList G A L).1) → y ∈ V((collapseVertexList G A L).1) →
      (collapseVertexList G A L).1.Reachable x y :=
  foldl_collapseStep_preconnected (collapseMultiEdges G, collapseMultiEdgesWeight G A)
    ((collapseMultiEdges_preconnected_iff G).mpr hG) L

/-- Connectedness is preserved by `collapseVertexList` whenever at least one vertex remains
outside `L`. -/
theorem collapseVertexList_connected {G : Graph α β} (hG : G.Connected) (A : β → ℕ) (L : List α)
    (hne : (V(G) \ {x | x ∈ L}).Nonempty) :
    (collapseVertexList G A L).1.Connected := by
  rw [connected_iff_forall_reachable] at hG ⊢
  refine ⟨?_, collapseVertexList_preconnected hG.2 A L⟩
  rwa [vertexSet_collapseVertexList]

end Connectivity

section ReduceToK2

variable {α β : Type*}

/-- Any finite connected graph with two distinct actual vertices `v` and `w` can be collapsed
along a duplicate-free list of remaining vertices to a simple `K_2` on `{v, w}` with unique edge
`s(v, w)`. -/
theorem exists_collapseVertexList_to_k2 (G : Graph α β) [Finite V(G)] (hConn : G.Connected)
    (A : β → ℕ) {v w : α} (hv : v ∈ V(G)) (hw : w ∈ V(G)) (hvw : v ≠ w) :
    ∃ L : List α, L.Nodup ∧ (∀ x ∈ L, x ∈ V(G) ∧ x ≠ v ∧ x ≠ w) ∧
      let G₂ := (collapseVertexList G A L).1
      V(G₂) = {v, w} ∧ G₂.Connected ∧ G₂.Adj v w ∧ E(G₂) = {s(v, w)} ∧ G₂.Simple := by
  classical
  have hfin : (V(G) \ {v, w}).Finite :=
    (Set.finite_coe_iff.mp ‹Finite V(G)›).subset Set.sdiff_subset
  let L : List α := hfin.toFinset.toList
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ V(G) ∧ x ≠ v ∧ x ≠ w := fun x ↦ by
    simp [L, Set.mem_insert_iff, Set.mem_singleton_iff]
  let G₂ := (collapseVertexList G A L).1
  have hV : V(G₂) = {v, w} := by
    rw [vertexSet_collapseVertexList]
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, hL_mem, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hnot⟩
      by_contra hvw'
      exact hnot ⟨hx, fun h ↦ hvw' (Or.inl h), fun h ↦ hvw' (Or.inr h)⟩
    · rintro (rfl | rfl)
      · exact ⟨hv, fun h ↦ h.2.1 rfl⟩
      · exact ⟨hw, fun h ↦ h.2.2 rfl⟩
  have hConn₂ : G₂.Connected := by
    apply collapseVertexList_connected hConn A L
    rw [← vertexSet_collapseVertexList]
    exact ⟨v, hV ▸ Set.mem_insert v {w}⟩
  have hSimple₂ : G₂.Simple := collapseVertexList_simple G A L
  have hAdj : G₂.Adj v w := by
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hConn₂.reachable (hV ▸ Set.mem_insert v {w})
      (hV ▸ Set.mem_insert_of_mem v (Set.mem_singleton w)))
    cases p with
    | nil => exact absurd rfl hvw
    | cons e he _ =>
      have hz : _ ∈ ({v, w} : Set α) := hV ▸ he.right_mem
      rcases hz with hzv | hzw
      · rw [hzv] at he
        exact absurd he (hSimple₂.toLoopless.not_isLoopAt e v)
      · rw [hzw] at he
        exact he.adj
  have hE : E(G₂) = {s(v, w)} := by
    ext e
    simp only [Set.mem_singleton_iff]
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := G₂.exists_isLink_of_mem_edgeSet he
      have hx : x ∈ ({v, w} : Set α) := hV ▸ hxy.left_mem
      have hy : y ∈ ({v, w} : Set α) := hV ▸ hxy.right_mem
      have heq : e = s(x, y) := collapseVertexList_isLink_eq G A L hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.ne
      · exact heq
      · exact heq.trans Sym2.eq_swap
      · exact absurd rfl hxy.ne
    · obtain ⟨e₀, he₀⟩ := hAdj
      exact he ▸ (collapseVertexList_isLink_eq G A L he₀) ▸ he₀.edge_mem
  exact ⟨L, hfin.toFinset.nodup_toList, fun x hx ↦ (hL_mem x).mp hx, hV, hConn₂, hAdj, hE,
    hSimple₂⟩

/-- Any finite connected graph with an actual vertex `v` can be collapsed along a duplicate-free
list of all other vertices to the edgeless connected singleton graph on `{v}`. -/
theorem exists_collapseVertexList_to_singleton (G : Graph α β) [Finite V(G)] (hConn : G.Connected)
    (A : β → ℕ) {v : α} (hv : v ∈ V(G)) :
    ∃ L : List α, L.Nodup ∧ (∀ x ∈ L, x ∈ V(G) ∧ x ≠ v) ∧
      let G₁ := (collapseVertexList G A L).1
      V(G₁) = {v} ∧ E(G₁) = ∅ ∧ G₁.Connected := by
  classical
  have hfin : (V(G) \ {v}).Finite :=
    (Set.finite_coe_iff.mp ‹Finite V(G)›).subset Set.sdiff_subset
  let L : List α := hfin.toFinset.toList
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ V(G) ∧ x ≠ v := fun x ↦ by simp [L, Set.mem_singleton_iff]
  let G₁ := (collapseVertexList G A L).1
  have hV : V(G₁) = {v} := by
    rw [vertexSet_collapseVertexList]
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, hL_mem, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨hx, hne⟩,
      by rintro rfl; exact ⟨hv, fun hc ↦ hc.2 rfl⟩⟩
  have hSimple₁ : G₁.Simple := collapseVertexList_simple G A L
  have hE : E(G₁) = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    obtain ⟨x, y, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet he
    exact hxy.ne ((by simpa [hV] using hxy.left_mem : x = v).trans
      (by simpa [hV] using hxy.right_mem : y = v).symm)
  have hConn₁ : G₁.Connected := by
    apply collapseVertexList_connected hConn A L
    rw [← vertexSet_collapseVertexList]
    exact ⟨v, hV ▸ Set.mem_singleton v⟩
  exact ⟨L, hfin.toFinset.nodup_toList, fun x hx ↦ (hL_mem x).mp hx, hV, hE, hConn₁⟩

end ReduceToK2

end Papers.arxiv_2111_02471

end
