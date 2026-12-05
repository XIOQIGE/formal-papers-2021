module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.TopologicalIndex.Degree

/-!
# Corona Product, Corona Join Product, and Subdivision-Vertex Join Graph

This module formalizes under standard Lean axioms the graph product operations, `1`-subdivision
degree and endpoint infrastructure, vertex-degree formulas, connectedness criteria, edge-count
identities, and edge-weight sum decompositions from Section 1 and Section 2 (Lemmas 1 and 2) of
Rao Tabish, Muhammad Kamran Jamil, and Muhammad Waheed, *Further Results on Topological Indices of
Two Corona Variants of Graph Products* (`arXiv:2111.11006v1`,
`tabish.tex`, lines 147–237).

## Main declarations

* **Classical corona product** ($G_1 \circ G_2$):
  `Papers.arxiv_2111_11006.corona`, `Papers.arxiv_2111_11006.corona_def`,
  `Papers.arxiv_2111_11006.instDecidableRelCoronaAdj`, `Papers.arxiv_2111_11006.Iso.coronaCongr`,
  `Papers.arxiv_2111_11006.degree_corona_inl`, `Papers.arxiv_2111_11006.degree_corona_inr`.
* **Corona join product** ($G_1 \oplus G_2$):
  `Papers.arxiv_2111_11006.coronaJoin`, `Papers.arxiv_2111_11006.coronaJoin_def`,
  `Papers.arxiv_2111_11006.instDecidableRelCoronaJoinAdj`,
  `Papers.arxiv_2111_11006.Iso.coronaJoinCongr`, `Papers.arxiv_2111_11006.Connected.coronaJoin`,
  `Papers.arxiv_2111_11006.degree_coronaJoin_inl`, `Papers.arxiv_2111_11006.degree_coronaJoin_inr`,
  `Papers.arxiv_2111_11006.edgeWeightSum_coronaJoin`,
  `Papers.arxiv_2111_11006.card_edgeFinset_coronaJoin`.
* **`1`-subdivision degree, size, and canonical endpoint API** ($S(G_1)$):
  `Papers.arxiv_2111_11006.degree_oneSubdivision_inl`,
  `Papers.arxiv_2111_11006.degree_oneSubdivision_inr`,
  `Papers.arxiv_2111_11006.card_edgeSet_subtype`,
  `Papers.arxiv_2111_11006.card_oneSubdivVertex`,
  `Papers.arxiv_2111_11006.sum_oneSubdivVertex`,
  `Papers.arxiv_2111_11006.card_edgeFinset_oneSubdivision`,
  `Papers.arxiv_2111_11006.oneSubdivisionOrigVert`,
  `Papers.arxiv_2111_11006.oneSubdivisionSubdivVert`,
  `Papers.arxiv_2111_11006.coe_edge_eq_s_origVert_subdivVert`,
  `Papers.arxiv_2111_11006.oneSubdivisionEdgeEquivDart`,
  `Papers.arxiv_2111_11006.edgeWeightSum_oneSubdivision`,
  `Papers.arxiv_2111_11006.sum_oneSubdivision_edgeSet_origVert`,
  `Papers.arxiv_2111_11006.Connected.oneSubdivision`.
* **Subdivision-vertex join graph** ($G_1 \dotplus G_2$):
  `Papers.arxiv_2111_11006.subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.subdivisionVertexJoin_def`,
  `Papers.arxiv_2111_11006.instDecidableRelSubdivisionVertexJoinAdj`,
  `Papers.arxiv_2111_11006.Iso.subdivisionVertexJoinCongr`,
  `Papers.arxiv_2111_11006.Connected.subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.not_connected_subdivisionVertexJoin_unit`,
  `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_orig`,
  `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_subdiv`,
  `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_right`,
  `Papers.arxiv_2111_11006.sum_subdivisionVertexJoin_verts`,
  `Papers.arxiv_2111_11006.edgeWeightSum_subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.card_edgeFinset_subdivisionVertexJoin`.

## Source correspondence

* Section 1 (`tabish.tex`, line 154): `SimpleGraph.oneSubdivision` vertex/edge counts and degrees
  (`Papers.arxiv_2111_11006.card_oneSubdivVertex`,
  `Papers.arxiv_2111_11006.card_edgeFinset_oneSubdivision`,
  `Papers.arxiv_2111_11006.degree_oneSubdivision_inl`,
  `Papers.arxiv_2111_11006.degree_oneSubdivision_inr`).
* Section 1 (`tabish.tex`, line 184): classical corona product $G_1 \circ G_2$
  (`Papers.arxiv_2111_11006.corona`, `Papers.arxiv_2111_11006.degree_corona_inl`,
  `Papers.arxiv_2111_11006.degree_corona_inr`).
* Section 1 (`tabish.tex`, lines 191–192): corona join product $G_1 \oplus G_2$
  (`Papers.arxiv_2111_11006.coronaJoin`, `Papers.arxiv_2111_11006.Connected.coronaJoin`,
  `Papers.arxiv_2111_11006.card_edgeFinset_coronaJoin`,
  `Papers.arxiv_2111_11006.edgeWeightSum_coronaJoin`).
* Section 1 (`tabish.tex`, lines 202–203): subdivision-vertex join graph $G_1 \dotplus G_2$
  (`Papers.arxiv_2111_11006.subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.Connected.subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.not_connected_subdivisionVertexJoin_unit`,
  `Papers.arxiv_2111_11006.card_edgeFinset_subdivisionVertexJoin`,
  `Papers.arxiv_2111_11006.edgeWeightSum_subdivisionVertexJoin`).
* Lemma 1 (`tabish.tex`, lines 215–224): `Papers.arxiv_2111_11006.degree_coronaJoin_inl` and
  `Papers.arxiv_2111_11006.degree_coronaJoin_inr`.
* Lemma 2 (`tabish.tex`, lines 226–236):
  `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_orig`,
  `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_subdiv`, and
  `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_right`.

## Formalization notes

All degree, edge-count, and edge-weight-sum identities hold unconditionally for arbitrary finite
simple graphs without requiring connectedness. For connectedness of $G_1 \dotplus G_2$ when $G_1$
and $G_2$ are connected, $G_1$ requires `[Nontrivial V₁]` so that $S(G_1)$ possesses at least one
subdivision vertex bridging $S(G_1)$ and $G_2$, as witnessed by
`Papers.arxiv_2111_11006.not_connected_subdivisionVertexJoin_unit`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2111_11006

open SimpleGraph

/-! ### Private Sum and Cardinality Helpers -/

section PrivateHelpers

private lemma edgeWeightSum_eq_sum_edgeSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeWeightSum w hw = ∑ e : G.edgeSet, Sym2.lift ⟨w, hw⟩ e.1 := by
  rw [edgeWeightSum_def]
  exact (Finset.sum_bij (fun (e : G.edgeSet) _ ↦ e.1)
    (fun e _ ↦ G.mem_edgeFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, G.mem_edgeFinset.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private def dartEquivSigmaNeighborSet {V : Type*} (G : SimpleGraph V) :
    G.Dart ≃ Σ u : V, G.neighborSet u where
  toFun d := ⟨d.fst, ⟨d.snd, d.adj⟩⟩
  invFun s := ⟨(s.1, s.2.1), s.2.2⟩
  left_inv d := by cases d; rfl
  right_inv s := by rcases s with ⟨u, ⟨v, hv⟩⟩; rfl

end PrivateHelpers

/-! ### 1. Classical Corona Product $G_1 \circ G_2$ (Section 1) -/

section Corona

variable {V₁ V₁' V₂ V₂' : Type*}

/-- The classical **corona product** $G_1 \circ G_2$ of two simple graphs `G₁` and `G₂` on vertex
type `V₁ ⊕ (V₁ × V₂)`, formed from one copy of `G₁` on the left summand and `|V₁|` copies of `G₂`
indexed by `V₁` on the right summand by joining each `u : V₁` to every vertex `(u, v)` in its
corresponding copy of `G₂`. -/
def corona (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : SimpleGraph (V₁ ⊕ (V₁ × V₂)) where
  Adj
    | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂
    | .inr p₁, .inr p₂ => p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2
    | .inl u, .inr p | .inr p, .inl u => u = p.1
  symm := ⟨fun x y h ↦ by cases x <;> cases y; exacts [h.symm, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨fun | .inl u, h => G₁.loopless.irrefl u h | .inr p, h => G₂.loopless.irrefl p.2 h.2⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2111_11006.corona`. -/
theorem corona_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x y : V₁ ⊕ (V₁ × V₂)) :
    (corona G₁ G₂).Adj x y ↔
      match x, y with
      | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂
      | .inr p₁, .inr p₂ => p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2
      | .inl u, .inr p | .inr p, .inl u => u = p.1 := by
  cases x <;> cases y <;> rfl

@[simp, grind =] theorem corona_adj_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ : V₁} :
    (corona G₁ G₂).Adj (.inl u₁) (.inl u₂) ↔ G₁.Adj u₁ u₂ := Iff.rfl
@[simp, grind =] theorem corona_adj_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p₁ p₂ : V₁ × V₂} :
    (corona G₁ G₂).Adj (.inr p₁) (.inr p₂) ↔ p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2 := Iff.rfl
@[simp, grind =] theorem corona_adj_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : V₁} {p : V₁ × V₂} : (corona G₁ G₂).Adj (.inl u) (.inr p) ↔ u = p.1 := Iff.rfl
@[simp, grind =] theorem corona_adj_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p : V₁ × V₂} {u : V₁} : (corona G₁ G₂).Adj (.inr p) (.inl u) ↔ u = p.1 := Iff.rfl

/-- Decidability of adjacency in `corona G₁ G₂`. -/
instance instDecidableRelCoronaAdj [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : DecidableRel (corona G₁ G₂).Adj
  | .inl u₁, .inl u₂ => inferInstanceAs (Decidable (G₁.Adj u₁ u₂))
  | .inr p₁, .inr p₂ => inferInstanceAs (Decidable (p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2))
  | .inl u, .inr p => inferInstanceAs (Decidable (u = p.1))
  | .inr p, .inl u => inferInstanceAs (Decidable (u = p.1))

section CoronaCongr
variable {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
  {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}

/-- Congruence isomorphism `corona G₁ G₂ ≃g corona G₁' G₂'` induced by isomorphisms of the
factor graphs. -/
def Iso.coronaCongr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') : corona G₁ G₂ ≃g corona G₁' G₂' where
  toEquiv := e₁.toEquiv.sumCongr (e₁.toEquiv.prodCongr e₂.toEquiv)
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [e₁.injective.eq_iff, e₁.map_adj_iff, e₂.map_adj_iff]

@[simp] theorem Iso.coronaCongr_apply_inl (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (u : V₁) :
    Iso.coronaCongr e₁ e₂ (.inl u) = .inl (e₁ u) := rfl
@[simp] theorem Iso.coronaCongr_apply_inr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (p : V₁ × V₂) :
    Iso.coronaCongr e₁ e₂ (.inr p) = .inr (e₁ p.1, e₂ p.2) := rfl
@[simp] theorem Iso.coronaCongr_symm_apply_inl (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (u' : V₁') :
    (Iso.coronaCongr e₁ e₂).symm (.inl u') = .inl (e₁.symm u') := rfl
@[simp] theorem Iso.coronaCongr_symm_apply_inr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (p' : V₁' × V₂') :
    (Iso.coronaCongr e₁ e₂).symm (.inr p') = .inr (e₁.symm p'.1, e₂.symm p'.2) := rfl

end CoronaCongr

private def coronaNeighborInlEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) :
    (corona G₁ G₂).neighborSet (.inl u) ≃ G₁.neighborSet u ⊕ V₂ where
  toFun | ⟨.inl u', h⟩ => .inl ⟨u', h⟩ | ⟨.inr p, _⟩ => .inr p.2
  invFun | .inl ⟨u', h⟩ => ⟨.inl u', h⟩ | .inr v => ⟨.inr (u, v), rfl⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr ⟨_, _⟩, h⟩ => Subtype.ext (congrArg Sum.inr (Prod.ext h rfl))
  right_inv | .inl ⟨_, _⟩ | .inr _ => rfl

private def coronaNeighborInrEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (p : V₁ × V₂) :
    (corona G₁ G₂).neighborSet (.inr p) ≃ G₂.neighborSet p.2 ⊕ Unit where
  toFun | ⟨.inl _, _⟩ => .inr () | ⟨.inr p', h⟩ => .inl ⟨p'.2, h.2⟩
  invFun | .inl ⟨v', hv'⟩ => ⟨.inr (p.1, v'), ⟨rfl, hv'⟩⟩ | .inr () => ⟨.inl p.1, rfl⟩
  left_inv
    | ⟨.inl u, h⟩ => Subtype.ext (congrArg Sum.inl (Eq.symm (show u = p.1 from h)))
    | ⟨.inr ⟨_, _⟩, h⟩ => Subtype.ext (congrArg Sum.inr (Prod.ext h.1 rfl))
  right_inv | .inl ⟨_, _⟩ | .inr () => rfl

/-- Degree of a base vertex `.inl u` in the corona product `corona G₁ G₂`. -/
@[simp, grind =] theorem degree_corona_inl [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (u : V₁) : (corona G₁ G₂).degree (.inl u) = G₁.degree u + Fintype.card V₂ := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (coronaNeighborInlEquiv G₁ G₂ u),
    Fintype.card_sum, card_neighborSet_eq_degree]

/-- Degree of a fiber vertex `.inr p` in the corona product `corona G₁ G₂`. -/
@[simp, grind =] theorem degree_corona_inr [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : V₁ × V₂) : (corona G₁ G₂).degree (.inr p) = G₂.degree p.2 + 1 := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (coronaNeighborInrEquiv G₁ G₂ p),
    Fintype.card_sum, card_neighborSet_eq_degree, Fintype.card_unit]

end Corona

/-! ### 2. Corona Join Product $G_1 \oplus G_2$ & Lemma 1 -/

section CoronaJoin

variable {V₁ V₁' V₂ V₂' : Type*}

/-- The **corona join product** $G_1 \oplus G_2$ of two simple graphs `G₁` and `G₂` on vertex type
`V₁ ⊕ (V₁ × V₂)`, formed from one copy of `G₁` on the left summand and `|V₁|` disjoint copies of
`G₂` indexed by `V₁` on the right summand by joining every vertex of every copy of `G₂` to all
vertices of `G₁`. -/
def coronaJoin (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : SimpleGraph (V₁ ⊕ (V₁ × V₂)) where
  Adj
    | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂
    | .inr p₁, .inr p₂ => p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2
    | .inl _, .inr _ | .inr _, .inl _ => True
  symm := ⟨fun x y h ↦ by cases x <;> cases y; exacts [h.symm, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨fun | .inl u, h => G₁.loopless.irrefl u h | .inr p, h => G₂.loopless.irrefl p.2 h.2⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2111_11006.coronaJoin`. -/
theorem coronaJoin_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x y : V₁ ⊕ (V₁ × V₂)) :
    (coronaJoin G₁ G₂).Adj x y ↔
      match x, y with
      | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂
      | .inr p₁, .inr p₂ => p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2
      | .inl _, .inr _ | .inr _, .inl _ => True := by
  cases x <;> cases y <;> rfl

@[simp, grind =] theorem coronaJoin_adj_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ u₂ : V₁} : (coronaJoin G₁ G₂).Adj (.inl u₁) (.inl u₂) ↔ G₁.Adj u₁ u₂ := Iff.rfl
@[simp, grind =] theorem coronaJoin_adj_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p₁ p₂ : V₁ × V₂} :
    (coronaJoin G₁ G₂).Adj (.inr p₁) (.inr p₂) ↔ p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2 := Iff.rfl
@[simp, grind .] theorem coronaJoin_adj_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (u : V₁) (p : V₁ × V₂) : (coronaJoin G₁ G₂).Adj (.inl u) (.inr p) := trivial
@[simp, grind .] theorem coronaJoin_adj_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (p : V₁ × V₂) (u : V₁) : (coronaJoin G₁ G₂).Adj (.inr p) (.inl u) := trivial

/-- Decidability of adjacency in `coronaJoin G₁ G₂`. -/
instance instDecidableRelCoronaJoinAdj [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : DecidableRel (coronaJoin G₁ G₂).Adj
  | .inl u₁, .inl u₂ => inferInstanceAs (Decidable (G₁.Adj u₁ u₂))
  | .inr p₁, .inr p₂ => inferInstanceAs (Decidable (p₁.1 = p₂.1 ∧ G₂.Adj p₁.2 p₂.2))
  | .inl _, .inr _ | .inr _, .inl _ => isTrue trivial

section CoronaJoinCongr
variable {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
  {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}

/-- Congruence isomorphism `coronaJoin G₁ G₂ ≃g coronaJoin G₁' G₂'` induced by isomorphisms of the
factor graphs. -/
def Iso.coronaJoinCongr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    coronaJoin G₁ G₂ ≃g coronaJoin G₁' G₂' where
  toEquiv := e₁.toEquiv.sumCongr (e₁.toEquiv.prodCongr e₂.toEquiv)
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [e₁.injective.eq_iff, e₁.map_adj_iff, e₂.map_adj_iff]

@[simp] theorem Iso.coronaJoinCongr_apply_inl (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (u : V₁) :
    Iso.coronaJoinCongr e₁ e₂ (.inl u) = .inl (e₁ u) := rfl
@[simp] theorem Iso.coronaJoinCongr_apply_inr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (p : V₁ × V₂) :
    Iso.coronaJoinCongr e₁ e₂ (.inr p) = .inr (e₁ p.1, e₂ p.2) := rfl
@[simp] theorem Iso.coronaJoinCongr_symm_apply_inl (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (u' : V₁') :
    (Iso.coronaJoinCongr e₁ e₂).symm (.inl u') = .inl (e₁.symm u') := rfl
@[simp] theorem Iso.coronaJoinCongr_symm_apply_inr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (p' : V₁' × V₂') :
    (Iso.coronaJoinCongr e₁ e₂).symm (.inr p') = .inr (e₁.symm p'.1, e₂.symm p'.2) := rfl

end CoronaJoinCongr

/-- If `G₁` is connected, then the corona join product `coronaJoin G₁ G₂` is connected for any
simple graph `G₂`. -/
theorem Connected.coronaJoin {G₁ : SimpleGraph V₁} (hG₁ : G₁.Connected) (G₂ : SimpleGraph V₂) :
    (coronaJoin G₁ G₂).Connected := by
  obtain ⟨u₀⟩ := hG₁.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl u₀, fun z ↦ ?_⟩
  rcases z with u | p
  · exact (hG₁.preconnected u₀ u).map ⟨Sum.inl, fun h ↦ h⟩
  · exact SimpleGraph.Adj.reachable (coronaJoin_adj_inl_inr u₀ p)

private def coronaJoinNeighborInlEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) :
    (coronaJoin G₁ G₂).neighborSet (.inl u) ≃ G₁.neighborSet u ⊕ (V₁ × V₂) where
  toFun | ⟨.inl u', h⟩ => .inl ⟨u', h⟩ | ⟨.inr p, _⟩ => .inr p
  invFun | .inl ⟨u', h⟩ => ⟨.inl u', h⟩ | .inr p => ⟨.inr p, trivial⟩
  left_inv | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ | .inr _ => rfl

private def coronaJoinNeighborInrEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (p : V₁ × V₂) :
    (coronaJoin G₁ G₂).neighborSet (.inr p) ≃ G₂.neighborSet p.2 ⊕ V₁ where
  toFun | ⟨.inl u, _⟩ => .inr u | ⟨.inr p', h⟩ => .inl ⟨p'.2, h.2⟩
  invFun | .inl ⟨v', hv'⟩ => ⟨.inr (p.1, v'), ⟨rfl, hv'⟩⟩ | .inr u => ⟨.inl u, trivial⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr ⟨_, _⟩, h⟩ => Subtype.ext (congrArg Sum.inr (Prod.ext h.1 rfl))
  right_inv | .inl ⟨_, _⟩ | .inr _ => rfl

/-- Degree of a base vertex `.inl u` in `coronaJoin G₁ G₂`:
$d_{G_1 \oplus G_2}(u) = d_{G_1}(u) + |V_1| \cdot |V_2|$. -/
@[simp, grind =] theorem degree_coronaJoin_inl [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (u : V₁) :
    (coronaJoin G₁ G₂).degree (.inl u) = G₁.degree u + Fintype.card V₁ * Fintype.card V₂ := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (coronaJoinNeighborInlEquiv G₁ G₂ u),
    Fintype.card_sum, card_neighborSet_eq_degree, Fintype.card_prod]

/-- Degree of a fiber vertex `.inr p` in `coronaJoin G₁ G₂`:
$d_{G_1 \oplus G_2}(i, v) = d_{G_2}(v) + |V_1|$. -/
@[simp, grind =] theorem degree_coronaJoin_inr [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : V₁ × V₂) :
    (coronaJoin G₁ G₂).degree (.inr p) = G₂.degree p.2 + Fintype.card V₁ := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (coronaJoinNeighborInrEquiv G₁ G₂ p),
    Fintype.card_sum, card_neighborSet_eq_degree]

private def coronaJoinEdgeEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (coronaJoin G₁ G₂).edgeSet ≃ G₁.edgeSet ⊕ (V₁ × G₂.edgeSet) ⊕ (V₁ × V₁ × V₂) where
  toFun := fun ⟨e, he⟩ ↦
    e.fromRelNdrec (sym := (coronaJoin G₁ G₂).symm) he
      (fun
        | .inl u₁, .inl u₂, h => .inl ⟨s(u₁, u₂), h⟩
        | .inr (i₁, v₁), .inr (_, v₂), h => .inr (.inl (i₁, ⟨s(v₁, v₂), h.2⟩))
        | .inl u, .inr (i, v), _ => .inr (.inr (i, u, v))
        | .inr (i, v), .inl u, _ => .inr (.inr (i, u, v)))
      (fun a b h ↦ by
        rcases a with u₁ | ⟨i₁, v₁⟩ <;> rcases b with u₂ | ⟨i₂, v₂⟩
        · exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
        · rfl
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext h.1 (Subtype.ext Sym2.eq_swap)))
  invFun
    | .inl ⟨e₁, he₁⟩ =>
      e₁.fromRelNdrec (sym := G₁.symm) he₁
        (fun u₁ u₂ h ↦ ⟨s(.inl u₁, .inl u₂), h⟩)
        (fun _ _ _ ↦ Subtype.ext Sym2.eq_swap)
    | .inr (.inl (i, ⟨e₂, he₂⟩)) =>
      e₂.fromRelNdrec (sym := G₂.symm) he₂
        (fun v₁ v₂ h ↦ ⟨s(.inr (i, v₁), .inr (i, v₂)), ⟨rfl, h⟩⟩)
        (fun _ _ _ ↦ Subtype.ext Sym2.eq_swap)
    | .inr (.inr (i, u, v)) => ⟨s(.inl u, .inr (i, v)), trivial⟩
  left_inv := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ x y =>
    rcases x with u₁ | ⟨i₁, v₁⟩ <;> rcases y with u₂ | ⟨i₂, v₂⟩
    · rfl
    · rfl
    · exact Subtype.ext Sym2.eq_swap
    · refine Subtype.ext ?_
      have hi : i₁ = i₂ :=
        (show (coronaJoin G₁ G₂).Adj (.inr (i₁, v₁)) (.inr (i₂, v₂)) from he).1
      change s(Sum.inr (i₁, v₁), Sum.inr (i₁, v₂)) = s(Sum.inr (i₁, v₁), Sum.inr (i₂, v₂))
      rw [hi]
  right_inv
    | .inl ⟨e₁, he₁⟩ => by
      induction e₁ using Sym2.ind with | _ _ _ => rfl
    | .inr (.inl (_, ⟨e₂, he₂⟩)) => by
      induction e₂ using Sym2.ind with | _ _ _ => rfl
    | .inr (.inr (_, _, _)) => rfl

/-- Partition of `SimpleGraph.edgeWeightSum` on `coronaJoin G₁ G₂` into the internal edges of `G₁`,
the `|V₁|` internal copies of `G₂`, and the `|V₁|² · |V₂|` cross edges between `G₁` and the copies
of `G₂`. -/
theorem edgeWeightSum_coronaJoin [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (w : (V₁ ⊕ (V₁ × V₂)) → (V₁ ⊕ (V₁ × V₂)) → ℝ) (hw : ∀ x y, w x y = w y x) :
    (coronaJoin G₁ G₂).edgeWeightSum w hw =
      G₁.edgeWeightSum (fun u₁ u₂ ↦ w (.inl u₁) (.inl u₂)) (fun _ _ ↦ hw _ _) +
      (∑ i : V₁, G₂.edgeWeightSum (fun v₁ v₂ ↦ w (.inr (i, v₁)) (.inr (i, v₂)))
        (fun _ _ ↦ hw _ _)) +
      ∑ i : V₁, ∑ u : V₁, ∑ v : V₂, w (.inl u) (.inr (i, v)) := by
  rw [edgeWeightSum_eq_sum_edgeSet, ← Equiv.sum_comp (coronaJoinEdgeEquiv G₁ G₂).symm,
    Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1
  · rw [edgeWeightSum_eq_sum_edgeSet]
    refine Fintype.sum_congr _ _ fun ⟨e₁, he₁⟩ ↦ ?_
    induction e₁ using Sym2.ind with | _ _ _ => rfl
  · congr 1
    · rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      rw [edgeWeightSum_eq_sum_edgeSet]
      refine Fintype.sum_congr _ _ fun ⟨e₂, he₂⟩ ↦ ?_
      induction e₂ using Sym2.ind with | _ _ _ => rfl
    · rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      rw [Fintype.sum_prod_type]
      rfl

/-- Edge count of the corona join product `coronaJoin G₁ G₂`:
$|E(G_1 \oplus G_2)| = |E(G_1)| + |V_1| \cdot |E(G_2)| + |V_1|^2 \cdot |V_2|$. -/
theorem card_edgeFinset_coronaJoin [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    #(coronaJoin G₁ G₂).edgeFinset =
      #G₁.edgeFinset + Fintype.card V₁ * #G₂.edgeFinset +
        Fintype.card V₁ ^ 2 * Fintype.card V₂ := by
  rw [← SimpleGraph.card_edgeSet, Fintype.card_congr (coronaJoinEdgeEquiv G₁ G₂),
    Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet, sq, mul_assoc, ← add_assoc]

end CoronaJoin

/-! ### 3. `1`-Subdivision ($S(G_1)$) Degree, Size & Canonical Endpoint API -/

section OneSubdivisionAPI

variable {V V₁ : Type*}

/-- Cardinality of the edge-set subtype `{e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}` equals
`#G₁.edgeFinset`. -/
theorem card_edgeSet_subtype [Fintype V₁] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] :
    Fintype.card {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet} = #G₁.edgeFinset :=
  G₁.card_edgeSet

private def oneSubdivNeighborInlEquiv (G₁ : SimpleGraph V₁) (u : V₁) :
    G₁.oneSubdivision.neighborSet (.inl u) ≃ G₁.incidenceSet u where
  toFun
    | ⟨.inl v, h⟩ =>
      False.elim (oneSubdivision_adj_inl_inl (show G₁.oneSubdivision.Adj (.inl u) (.inl v) from h))
    | ⟨.inr e, h⟩ =>
      ⟨e.1, ⟨e.2, oneSubdivision_adj_inl_inr.mp
        (show G₁.oneSubdivision.Adj (.inl u) (.inr e) from h)⟩⟩
  invFun e := ⟨.inr ⟨e.1, e.2.1⟩, oneSubdivision_adj_inl_inr.mpr e.2.2⟩
  left_inv
    | ⟨.inl v, h⟩ =>
      False.elim (oneSubdivision_adj_inl_inl (show G₁.oneSubdivision.Adj (.inl u) (.inl v) from h))
    | ⟨.inr ⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

private def oneSubdivNeighborInrEquiv (G₁ : SimpleGraph V₁)
    (e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}) :
    G₁.oneSubdivision.neighborSet (.inr e) ≃ {v : V₁ // v ∈ e.1} where
  toFun
    | ⟨.inl v, h⟩ =>
      ⟨v, oneSubdivision_adj_inr_inl.mp (show G₁.oneSubdivision.Adj (.inr e) (.inl v) from h)⟩
    | ⟨.inr e', h⟩ =>
      False.elim (oneSubdivision_adj_inr_inr (show G₁.oneSubdivision.Adj (.inr e) (.inr e') from h))
  invFun v := ⟨.inl v.1, oneSubdivision_adj_inr_inl.mpr v.2⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr e', h⟩ =>
      False.elim (oneSubdivision_adj_inr_inr (show G₁.oneSubdivision.Adj (.inr e) (.inr e') from h))
  right_inv := fun ⟨_, _⟩ ↦ rfl

private def memSym2PairEquivBool [DecidableEq V₁] {a b : V₁} (hab : a ≠ b) :
    {v : V₁ // v ∈ s(a, b)} ≃ Bool where
  toFun v := decide (v.1 = a)
  invFun
    | true => ⟨a, Sym2.mem_mk_left a b⟩
    | false => ⟨b, Sym2.mem_mk_right a b⟩
  left_inv := fun ⟨v, hv⟩ ↦ by
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · simp
    · simp [hab.symm]
  right_inv
    | true => by simp
    | false => by simp [hab.symm]

/-- Degree of an original vertex `.inl u` in `G₁.oneSubdivision` equals `G₁.degree u`. -/
@[simp, grind =]
theorem degree_oneSubdivision_inl [Fintype V₁] [DecidableEq V₁] (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (u : V₁) :
    G₁.oneSubdivision.degree (.inl u) = G₁.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (oneSubdivNeighborInlEquiv G₁ u),
    Fintype.card_congr (G₁.incidenceSetEquivNeighborSet u)]

/-- Every edge-midpoint vertex `.inr e` in `G₁.oneSubdivision` has degree `2`. -/
@[simp, grind =]
theorem degree_oneSubdivision_inr [Fintype V₁] [DecidableEq V₁] (G₁ : SimpleGraph V₁)
    (e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}) :
    G₁.oneSubdivision.degree (.inr e) = 2 := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (oneSubdivNeighborInrEquiv G₁ e)]
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ a b =>
  rw [Fintype.card_congr (memSym2PairEquivBool (G₁.ne_of_adj he₀)), Fintype.card_bool]

/-- Order of the `1`-subdivision `G₁.oneSubdivision`:
$|V(S(G_1))| = |V(G_1)| + |E(G_1)|$. -/
theorem card_oneSubdivVertex [Fintype V₁] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] :
    Fintype.card (OneSubdivVertex G₁) = Fintype.card V₁ + #G₁.edgeFinset := by
  rw [Fintype.card_congr (Equiv.sumComm V₁ {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}),
    Fintype.card_sum, card_edgeSet_subtype, add_comm]

/-- Decomposes a vertex sum over `OneSubdivVertex G₁` into sums over original vertices `V₁` and
subdivision vertices `{e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}`. -/
theorem sum_oneSubdivVertex {M : Type*} [AddCommMonoid M] [Fintype V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (f : OneSubdivVertex G₁ → M) :
    (∑ x : OneSubdivVertex G₁, f x) =
      (∑ u : V₁, f (.inl u)) + ∑ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}, f (.inr e) := by
  rw [← Equiv.sum_comp (Equiv.sumComm V₁ {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}).symm f,
    Fintype.sum_sum_type, add_comm]
  rfl

/-- Computable projection extracting the unique original vertex endpoint `u : V` of an edge
`e : G.oneSubdivision.edgeSet`. -/
def oneSubdivisionOrigVert {G : SimpleGraph V} (e : G.oneSubdivision.edgeSet) : V :=
  e.1.fromRelNdrec (sym := G.oneSubdivision.symm) e.2
    (fun
      | .inl u, .inr _, _ | .inr _, .inl u, _ => u
      | .inl _, .inl _, h => False.elim (oneSubdivision_adj_inl_inl h)
      | .inr _, .inr _, h => False.elim (oneSubdivision_adj_inr_inr h))
    (fun a b h ↦ by
      cases a <;> cases b
      exacts [False.elim (oneSubdivision_adj_inl_inl h), rfl, rfl,
        False.elim (oneSubdivision_adj_inr_inr h)])

/-- Definitional unfolding of `Papers.arxiv_2111_11006.oneSubdivisionOrigVert`. -/
theorem oneSubdivisionOrigVert_def {G : SimpleGraph V} (e : G.oneSubdivision.edgeSet) :
    oneSubdivisionOrigVert e =
      e.1.fromRelNdrec (sym := G.oneSubdivision.symm) e.2
        (fun
          | .inl u, .inr _, _ | .inr _, .inl u, _ => u
          | .inl _, .inl _, h => False.elim (oneSubdivision_adj_inl_inl h)
          | .inr _, .inr _, h => False.elim (oneSubdivision_adj_inr_inr h))
        (fun a b h ↦ by
          cases a <;> cases b
          exacts [False.elim (oneSubdivision_adj_inl_inl h), rfl, rfl,
            False.elim (oneSubdivision_adj_inr_inr h)]) := rfl

@[simp, grind =] theorem oneSubdivisionOrigVert_mk_inl_inr {G : SimpleGraph V} (u : V)
    (e₀ : {e₀ : Sym2 V // e₀ ∈ G.edgeSet}) (h : s(.inl u, .inr e₀) ∈ G.oneSubdivision.edgeSet) :
    oneSubdivisionOrigVert ⟨s(.inl u, .inr e₀), h⟩ = u := rfl
@[simp, grind =] theorem oneSubdivisionOrigVert_mk_inr_inl {G : SimpleGraph V}
    (e₀ : {e₀ : Sym2 V // e₀ ∈ G.edgeSet}) (u : V)
    (h : s(.inr e₀, .inl u) ∈ G.oneSubdivision.edgeSet) :
    oneSubdivisionOrigVert ⟨s(.inr e₀, .inl u), h⟩ = u := rfl

/-- Computable projection extracting the unique subdivision-vertex endpoint
`e₀ : {e₀ : Sym2 V // e₀ ∈ G.edgeSet}` of an edge `e : G.oneSubdivision.edgeSet`. -/
def oneSubdivisionSubdivVert {G : SimpleGraph V} (e : G.oneSubdivision.edgeSet) :
    {e₀ : Sym2 V // e₀ ∈ G.edgeSet} :=
  e.1.fromRelNdrec (sym := G.oneSubdivision.symm) e.2
    (fun
      | .inl _, .inr e₀, _ | .inr e₀, .inl _, _ => e₀
      | .inl _, .inl _, h => False.elim (oneSubdivision_adj_inl_inl h)
      | .inr _, .inr _, h => False.elim (oneSubdivision_adj_inr_inr h))
    (fun a b h ↦ by
      cases a <;> cases b
      exacts [False.elim (oneSubdivision_adj_inl_inl h), rfl, rfl,
        False.elim (oneSubdivision_adj_inr_inr h)])

/-- Definitional unfolding of `Papers.arxiv_2111_11006.oneSubdivisionSubdivVert`. -/
theorem oneSubdivisionSubdivVert_def {G : SimpleGraph V} (e : G.oneSubdivision.edgeSet) :
    oneSubdivisionSubdivVert e =
      e.1.fromRelNdrec (sym := G.oneSubdivision.symm) e.2
        (fun
          | .inl _, .inr e₀, _ | .inr e₀, .inl _, _ => e₀
          | .inl _, .inl _, h => False.elim (oneSubdivision_adj_inl_inl h)
          | .inr _, .inr _, h => False.elim (oneSubdivision_adj_inr_inr h))
        (fun a b h ↦ by
          cases a <;> cases b
          exacts [False.elim (oneSubdivision_adj_inl_inl h), rfl, rfl,
            False.elim (oneSubdivision_adj_inr_inr h)]) := rfl

@[simp, grind =] theorem oneSubdivisionSubdivVert_mk_inl_inr {G : SimpleGraph V} (u : V)
    (e₀ : {e₀ : Sym2 V // e₀ ∈ G.edgeSet}) (h : s(.inl u, .inr e₀) ∈ G.oneSubdivision.edgeSet) :
    oneSubdivisionSubdivVert ⟨s(.inl u, .inr e₀), h⟩ = e₀ := rfl
@[simp, grind =] theorem oneSubdivisionSubdivVert_mk_inr_inl {G : SimpleGraph V}
    (e₀ : {e₀ : Sym2 V // e₀ ∈ G.edgeSet}) (u : V)
    (h : s(.inr e₀, .inl u) ∈ G.oneSubdivision.edgeSet) :
    oneSubdivisionSubdivVert ⟨s(.inr e₀, .inl u), h⟩ = e₀ := rfl

/-- For every edge `e` of `G.oneSubdivision`, its original-vertex endpoint belongs to its
subdivision-vertex edge in `G`. -/
theorem origVert_mem_subdivVert {G : SimpleGraph V} (e : G.oneSubdivision.edgeSet) :
    oneSubdivisionOrigVert e ∈ (oneSubdivisionSubdivVert e).1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  rcases x with u | e₀ <;> rcases y with v | e₁
  · exact False.elim (oneSubdivision_adj_inl_inl
      (show G.oneSubdivision.Adj (.inl u) (.inl v) from he))
  · exact oneSubdivision_adj_inl_inr.mp (show G.oneSubdivision.Adj (.inl u) (.inr e₁) from he)
  · exact oneSubdivision_adj_inr_inl.mp (show G.oneSubdivision.Adj (.inr e₀) (.inl v) from he)
  · exact False.elim (oneSubdivision_adj_inr_inr
      (show G.oneSubdivision.Adj (.inr e₀) (.inr e₁) from he))

/-- Every edge `e : G.oneSubdivision.edgeSet` is canonically the unordered pair of
`.inl (oneSubdivisionOrigVert e)` and `.inr (oneSubdivisionSubdivVert e)`. -/
theorem coe_edge_eq_s_origVert_subdivVert {G : SimpleGraph V} (e : G.oneSubdivision.edgeSet) :
    (e : Sym2 (OneSubdivVertex G)) =
      s(.inl (oneSubdivisionOrigVert e), .inr (oneSubdivisionSubdivVert e)) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      exact False.elim (oneSubdivision_adj_inl_inl
        (show G.oneSubdivision.Adj (.inl u) (.inl v) from he))
    | inr _ => rfl
  | inr e₀ =>
    cases y with
    | inl _ => exact Sym2.eq_swap
    | inr e₁ =>
      exact False.elim (oneSubdivision_adj_inr_inr
        (show G.oneSubdivision.Adj (.inr e₀) (.inr e₁) from he))

/-- Canonical bijection between the edges of `G.oneSubdivision` and the darts (oriented edges) of
`G`, sending each subdivision edge `{u, e₀}` to the dart of `e₀` rooted at `u`. -/
noncomputable def oneSubdivisionEdgeEquivDart (G : SimpleGraph V) :
    G.oneSubdivision.edgeSet ≃ G.Dart where
  toFun e :=
    ⟨(oneSubdivisionOrigVert e, Sym2.Mem.other (origVert_mem_subdivVert e)), by
      rw [← SimpleGraph.mem_edgeSet, Sym2.other_spec]
      exact (oneSubdivisionSubdivVert e).2⟩
  invFun d :=
    ⟨s(.inl d.fst, .inr ⟨d.edge, d.edge_mem⟩),
      oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left d.fst d.snd)⟩
  left_inv e := by
    apply Subtype.ext
    rw [coe_edge_eq_s_origVert_subdivVert e]
    have hedge : (⟨s(oneSubdivisionOrigVert e, Sym2.Mem.other (origVert_mem_subdivVert e)), by
        rw [Sym2.other_spec]
        exact (oneSubdivisionSubdivVert e).2⟩ : {e₀ : Sym2 V // e₀ ∈ G.edgeSet}) =
        oneSubdivisionSubdivVert e :=
      Subtype.ext (Sym2.other_spec (origVert_mem_subdivVert e))
    exact congrArg
      (fun x ↦ (s(Sum.inl (oneSubdivisionOrigVert e), Sum.inr x) : Sym2 (OneSubdivVertex G)))
      hedge
  right_inv d := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · rfl
    · exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left d.fst d.snd))

@[simp, grind =]
theorem oneSubdivisionEdgeEquivDart_fst (G : SimpleGraph V) (e : G.oneSubdivision.edgeSet) :
    (oneSubdivisionEdgeEquivDart G e).fst = oneSubdivisionOrigVert e := rfl

@[simp]
theorem oneSubdivisionEdgeEquivDart_symm_apply (G : SimpleGraph V) (d : G.Dart) :
    (oneSubdivisionEdgeEquivDart G).symm d =
      ⟨s(.inl d.fst, .inr ⟨d.edge, d.edge_mem⟩),
        oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left d.fst d.snd)⟩ := rfl

/-- Size of the `1`-subdivision `G₁.oneSubdivision`:
$|E(S(G_1))| = 2 |E(G_1)|$. -/
theorem card_edgeFinset_oneSubdivision [Fintype V₁] [DecidableEq V₁] (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] :
    #G₁.oneSubdivision.edgeFinset = 2 * #G₁.edgeFinset := by
  rw [← SimpleGraph.card_edgeSet, Fintype.card_congr (oneSubdivisionEdgeEquivDart G₁),
    Fintype.card_congr (dartEquivSigmaNeighborSet G₁), Fintype.card_sigma]
  simp_rw [card_neighborSet_eq_degree]
  exact G₁.sum_degrees_eq_twice_card_edges

/-- Expresses `G₁.oneSubdivision.edgeWeightSum` as a sum over `G₁.oneSubdivision.edgeSet` evaluated
at `(oneSubdivisionOrigVert e, oneSubdivisionSubdivVert e)`. -/
theorem edgeWeightSum_oneSubdivision [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (w : OneSubdivVertex G₁ → OneSubdivVertex G₁ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    G₁.oneSubdivision.edgeWeightSum w hw =
      ∑ e : G₁.oneSubdivision.edgeSet,
        w (.inl (oneSubdivisionOrigVert e)) (.inr (oneSubdivisionSubdivVert e)) := by
  rw [edgeWeightSum_eq_sum_edgeSet]
  refine Fintype.sum_congr _ _ fun e ↦ ?_
  rw [coe_edge_eq_s_origVert_subdivVert e]
  rfl

/-- Evaluates any sum over `e : G₁.oneSubdivision.edgeSet` depending on `oneSubdivisionOrigVert e`
as a degree-weighted vertex sum $\sum_{u \in V_1} d_{G_1}(u) f(u)$. -/
theorem sum_oneSubdivision_edgeSet_origVert [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (f : V₁ → ℝ) :
    (∑ e : G₁.oneSubdivision.edgeSet, f (oneSubdivisionOrigVert e)) =
      ∑ u : V₁, (G₁.degree u : ℝ) * f u := by
  have h1 : (∑ e : G₁.oneSubdivision.edgeSet, f (oneSubdivisionOrigVert e)) =
      ∑ d : G₁.Dart, f d.fst :=
    Equiv.sum_comp (oneSubdivisionEdgeEquivDart G₁) (fun d ↦ f d.fst)
  have h2 : (∑ d : G₁.Dart, f d.fst) = ∑ s : (Σ u : V₁, G₁.neighborSet u), f s.1 :=
    Equiv.sum_comp (dartEquivSigmaNeighborSet G₁) (fun s ↦ f s.1)
  rw [h1, h2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, card_neighborSet_eq_degree, nsmul_eq_mul]

private lemma reachable_oneSubdivision_inl_of_reachable {G₁ : SimpleGraph V₁} {u v : V₁}
    (h : G₁.Reachable u v) : G₁.oneSubdivision.Reachable (.inl u) (.inl v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have h1 : G₁.oneSubdivision.Adj (.inl a) (.inr ⟨s(a, b), hab⟩) :=
      oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left a b)
    have h2 : G₁.oneSubdivision.Adj (.inr ⟨s(a, b), hab⟩) (.inl b) :=
      oneSubdivision_adj_inr_inl.mpr (Sym2.mem_mk_right a b)
    exact (SimpleGraph.Adj.reachable h1).trans ((SimpleGraph.Adj.reachable h2).trans ih)

/-- If `G₁` is connected, then its `1`-subdivision `G₁.oneSubdivision` is connected. -/
theorem Connected.oneSubdivision {G₁ : SimpleGraph V₁} (hG₁ : G₁.Connected) :
    G₁.oneSubdivision.Connected := by
  obtain ⟨u₀⟩ := hG₁.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl u₀, fun z ↦ ?_⟩
  rcases z with u | ⟨e, he⟩
  · exact reachable_oneSubdivision_inl_of_reachable (hG₁.preconnected u₀ u)
  · induction e using Sym2.ind with | _ a b =>
    exact (reachable_oneSubdivision_inl_of_reachable (hG₁.preconnected u₀ a)).trans
      (SimpleGraph.Adj.reachable (oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left a b)))

end OneSubdivisionAPI

/-! ### 4. Subdivision-Vertex Join Graph $G_1 \dotplus G_2$ & Lemma 2 -/

section SubdivisionVertexJoin

variable {V₁ V₁' V₂ V₂' : Type*}

/-- The **subdivision-vertex join graph** $G_1 \dotplus G_2$ of two simple graphs `G₁` and `G₂` on
vertex type `OneSubdivVertex G₁ ⊕ V₂`, obtained from `G₁.oneSubdivision` and `G₂` by joining every
edge-midpoint vertex `.inl (.inr e)` of `G₁.oneSubdivision` to every vertex `.inr v` of `G₂`. -/
def subdivisionVertexJoin (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (OneSubdivVertex G₁ ⊕ V₂) where
  Adj
    | .inl x₁, .inl x₂ => G₁.oneSubdivision.Adj x₁ x₂
    | .inr v₁, .inr v₂ => G₂.Adj v₁ v₂
    | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => True
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False
  symm := ⟨fun x y h ↦ by
    rcases x with (u₁ | e₁) | v₁ <;> rcases y with (u₂ | e₂) | v₂
    all_goals first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x₁ | v₁
    · exact G₁.oneSubdivision.loopless.irrefl x₁ h
    · exact G₂.loopless.irrefl v₁ h⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2111_11006.subdivisionVertexJoin`. -/
theorem subdivisionVertexJoin_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x y : OneSubdivVertex G₁ ⊕ V₂) :
    (subdivisionVertexJoin G₁ G₂).Adj x y ↔
      match x, y with
      | .inl x₁, .inl x₂ => G₁.oneSubdivision.Adj x₁ x₂
      | .inr v₁, .inr v₂ => G₂.Adj v₁ v₂
      | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => True
      | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False := by
  rcases x with (u₁ | e₁) | v₁ <;> rcases y with (u₂ | e₂) | v₂ <;> rfl

@[simp, grind =] theorem subdivisionVertexJoin_adj_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ x₂ : OneSubdivVertex G₁} :
    (subdivisionVertexJoin G₁ G₂).Adj (.inl x₁) (.inl x₂) ↔ G₁.oneSubdivision.Adj x₁ x₂ := Iff.rfl
@[simp, grind =] theorem subdivisionVertexJoin_adj_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ v₂ : V₂} : (subdivisionVertexJoin G₁ G₂).Adj (.inr v₁) (.inr v₂) ↔ G₂.Adj v₁ v₂ := Iff.rfl
@[simp, grind .] theorem subdivisionVertexJoin_adj_subdiv_inr {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}) (v : V₂) :
    (subdivisionVertexJoin G₁ G₂).Adj (.inl (.inr e)) (.inr v) := trivial
@[simp, grind .] theorem subdivisionVertexJoin_adj_inr_subdiv {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (v : V₂) (e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}) :
    (subdivisionVertexJoin G₁ G₂).Adj (.inr v) (.inl (.inr e)) := trivial
@[simp] theorem subdivisionVertexJoin_adj_orig_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : V₁} {v : V₂} : ¬(subdivisionVertexJoin G₁ G₂).Adj (.inl (.inl u)) (.inr v) := id
@[simp] theorem subdivisionVertexJoin_adj_inr_orig {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v : V₂} {u : V₁} : ¬(subdivisionVertexJoin G₁ G₂).Adj (.inr v) (.inl (.inl u)) := id

/-- Decidability of adjacency in `subdivisionVertexJoin G₁ G₂`. -/
instance instDecidableRelSubdivisionVertexJoinAdj [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    DecidableRel (subdivisionVertexJoin G₁ G₂).Adj
  | .inl x₁, .inl x₂ => inferInstanceAs (Decidable (G₁.oneSubdivision.Adj x₁ x₂))
  | .inr v₁, .inr v₂ => inferInstanceAs (Decidable (G₂.Adj v₁ v₂))
  | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => isTrue trivial
  | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => isFalse id

section SubdivisionVertexJoinCongr
variable {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
  {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}

/-- Congruence isomorphism `subdivisionVertexJoin G₁ G₂ ≃g subdivisionVertexJoin G₁' G₂'` induced
by isomorphisms of the factor graphs. -/
def Iso.subdivisionVertexJoinCongr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    subdivisionVertexJoin G₁ G₂ ≃g subdivisionVertexJoin G₁' G₂' where
  toFun
    | .inl (.inl u) => .inl (.inl (e₁ u))
    | .inl (.inr e) => .inl (.inr (e₁.toHom.mapEdgeSet e))
    | .inr v => .inr (e₂ v)
  invFun
    | .inl (.inl u') => .inl (.inl (e₁.symm u'))
    | .inl (.inr e') => .inl (.inr (e₁.symm.toHom.mapEdgeSet e'))
    | .inr v' => .inr (e₂.symm v')
  left_inv x := by
    rcases x with (u | e) | v
    · simp
    · simp only [Sum.inl.injEq, Sum.inr.injEq]; ext1
      simp [SimpleGraph.Hom.mapEdgeSet_coe, Sym2.map_map]
    · simp
  right_inv y := by
    rcases y with (u' | e') | v'
    · simp
    · simp only [Sum.inl.injEq, Sum.inr.injEq]; ext1
      simp [SimpleGraph.Hom.mapEdgeSet_coe, Sym2.map_map]
    · simp
  map_rel_iff' {x y} := by
    rcases x with (u₁ | ⟨a₁, ha₁⟩) | v₁ <;> rcases y with (u₂ | ⟨a₂, ha₂⟩) | v₂
    · simp
    · induction a₂ using Sym2.ind with | _ _ _ =>
        simp [SimpleGraph.Hom.mapEdgeSet_coe, e₁.injective.eq_iff]
    · simp
    · induction a₁ using Sym2.ind with | _ _ _ =>
        simp [SimpleGraph.Hom.mapEdgeSet_coe, e₁.injective.eq_iff]
    · simp
    · simp
    · simp
    · simp
    · simp [e₂.map_adj_iff]

@[simp] theorem Iso.subdivisionVertexJoinCongr_apply_orig (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (u : V₁) : Iso.subdivisionVertexJoinCongr e₁ e₂ (.inl (.inl u)) = .inl (.inl (e₁ u)) := rfl
@[simp] theorem Iso.subdivisionVertexJoinCongr_apply_subdiv (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}) :
    Iso.subdivisionVertexJoinCongr e₁ e₂ (.inl (.inr e)) =
      .inl (.inr (e₁.toHom.mapEdgeSet e)) := rfl
@[simp] theorem Iso.subdivisionVertexJoinCongr_apply_inr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (v : V₂) : Iso.subdivisionVertexJoinCongr e₁ e₂ (.inr v) = .inr (e₂ v) := rfl
@[simp] theorem Iso.subdivisionVertexJoinCongr_symm_apply_orig (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (u' : V₁') :
    (Iso.subdivisionVertexJoinCongr e₁ e₂).symm (.inl (.inl u')) = .inl (.inl (e₁.symm u')) := rfl
@[simp] theorem Iso.subdivisionVertexJoinCongr_symm_apply_subdiv (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (e' : {e₀ : Sym2 V₁' // e₀ ∈ G₁'.edgeSet}) :
    (Iso.subdivisionVertexJoinCongr e₁ e₂).symm (.inl (.inr e')) =
      .inl (.inr (e₁.symm.toHom.mapEdgeSet e')) := rfl
@[simp] theorem Iso.subdivisionVertexJoinCongr_symm_apply_inr (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (v' : V₂') :
    (Iso.subdivisionVertexJoinCongr e₁ e₂).symm (.inr v') = .inr (e₂.symm v') := rfl

end SubdivisionVertexJoinCongr

/-- If `G₁` is connected on a nontrivial vertex type `[Nontrivial V₁]` and `G₂` is connected, then
`subdivisionVertexJoin G₁ G₂` is connected. -/
theorem Connected.subdivisionVertexJoin {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Nontrivial V₁]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    (subdivisionVertexJoin G₁ G₂).Connected := by
  obtain ⟨u₀, u₁, hne⟩ := exists_pair_ne V₁
  obtain ⟨w₀, hadj₀⟩ := (SimpleGraph.mem_support G₁).mp
    (SimpleGraph.mem_support_of_reachable hne (hG₁.preconnected u₀ u₁))
  obtain ⟨v₀⟩ := hG₂.nonempty
  let e₀ : {e : Sym2 V₁ // e ∈ G₁.edgeSet} := ⟨s(u₀, w₀), hadj₀⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl (.inr e₀), fun z ↦ ?_⟩
  rcases z with x | v
  · exact ((Connected.oneSubdivision hG₁).preconnected (.inr e₀) x).map ⟨Sum.inl, fun h ↦ h⟩
  · exact (SimpleGraph.Adj.reachable (subdivisionVertexJoin_adj_subdiv_inr e₀ v₀)).trans
      ((hG₂.preconnected v₀ v).map ⟨Sum.inr, fun h ↦ h⟩)

/-- Sharpness witness for `[Nontrivial V₁]` in
`Papers.arxiv_2111_11006.Connected.subdivisionVertexJoin`: although `(⊥ : SimpleGraph Unit)` is
connected ($K_1$), its `1`-subdivision has zero subdivision vertices, so
`subdivisionVertexJoin (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph Unit)` is disconnected ($2K_1$). -/
theorem not_connected_subdivisionVertexJoin_unit :
    ¬(subdivisionVertexJoin (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph Unit)).Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected (.inl (.inl ())) (.inr ())
  have hnotadj : ∀ x y : OneSubdivVertex (⊥ : SimpleGraph Unit) ⊕ Unit,
      ¬(subdivisionVertexJoin (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph Unit)).Adj x y := by
    intro x y hadj
    rcases x with (u₁ | ⟨_, he₁⟩) | v₁
    · rcases y with (u₂ | ⟨_, he₂⟩) | v₂
      exacts [oneSubdivision_adj_inl_inl (subdivisionVertexJoin_adj_inl.mp hadj),
        Set.notMem_empty _ (SimpleGraph.edgeSet_bot (V := Unit) ▸ he₂), hadj]
    · exact Set.notMem_empty _ (SimpleGraph.edgeSet_bot (V := Unit) ▸ he₁)
    · rcases y with (u₂ | ⟨_, he₂⟩) | v₂
      exacts [hadj, Set.notMem_empty _ (SimpleGraph.edgeSet_bot (V := Unit) ▸ he₂), hadj]
  cases p with
  | cons hadj _ => exact hnotadj _ _ hadj

private def subdivJoinNeighborOrigEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) :
    (subdivisionVertexJoin G₁ G₂).neighborSet (.inl (.inl u)) ≃
      G₁.oneSubdivision.neighborSet (.inl u) where
  toFun | ⟨.inl x, h⟩ => ⟨x, h⟩ | ⟨.inr _, h⟩ => False.elim h
  invFun x := ⟨.inl x.1, x.2⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => False.elim h
  right_inv := fun ⟨_, _⟩ ↦ rfl

private def subdivJoinNeighborSubdivEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}) :
    (subdivisionVertexJoin G₁ G₂).neighborSet (.inl (.inr e)) ≃
      G₁.oneSubdivision.neighborSet (.inr e) ⊕ V₂ where
  toFun | ⟨.inl x, h⟩ => .inl ⟨x, h⟩ | ⟨.inr v, _⟩ => .inr v
  invFun | .inl x => ⟨.inl x.1, x.2⟩ | .inr v => ⟨.inr v, trivial⟩
  left_inv | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ | .inr _ => rfl

private def subdivJoinNeighborRightEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v : V₂) :
    (subdivisionVertexJoin G₁ G₂).neighborSet (.inr v) ≃
      G₂.neighborSet v ⊕ {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet} where
  toFun
    | ⟨.inl (.inl _), h⟩ => False.elim h
    | ⟨.inl (.inr e), _⟩ => .inr e
    | ⟨.inr v', h⟩ => .inl ⟨v', h⟩
  invFun | .inl v' => ⟨.inr v'.1, v'.2⟩ | .inr e => ⟨.inl (.inr e), trivial⟩
  left_inv
    | ⟨.inl (.inl _), h⟩ => False.elim h
    | ⟨.inl (.inr _), _⟩ | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ | .inr _ => rfl

/-- Degree of an original vertex `.inl (.inl u)` in `subdivisionVertexJoin G₁ G₂`:
$d_{G_1 \dotplus G_2}(u) = d_{G_1}(u)$. -/
@[simp, grind =] theorem degree_subdivisionVertexJoin_orig [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) :
    (subdivisionVertexJoin G₁ G₂).degree (.inl (.inl u)) = G₁.degree u := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (subdivJoinNeighborOrigEquiv G₁ G₂ u),
    card_neighborSet_eq_degree, degree_oneSubdivision_inl]

/-- Degree of a subdivision vertex `.inl (.inr e)` in `subdivisionVertexJoin G₁ G₂`:
$d_{G_1 \dotplus G_2}(e) = 2 + |V_2|$. -/
@[simp, grind =] theorem degree_subdivisionVertexJoin_subdiv [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}) :
    (subdivisionVertexJoin G₁ G₂).degree (.inl (.inr e)) = 2 + Fintype.card V₂ := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (subdivJoinNeighborSubdivEquiv G₁ G₂ e),
    Fintype.card_sum, card_neighborSet_eq_degree, degree_oneSubdivision_inr]

/-- Degree of a right-factor vertex `.inr v` in `subdivisionVertexJoin G₁ G₂`:
$d_{G_1 \dotplus G_2}(v) = d_{G_2}(v) + |E(G_1)|$. -/
@[simp, grind =] theorem degree_subdivisionVertexJoin_right [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v : V₂) :
    (subdivisionVertexJoin G₁ G₂).degree (.inr v) = G₂.degree v + #G₁.edgeFinset := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (subdivJoinNeighborRightEquiv G₁ G₂ v),
    Fintype.card_sum, card_neighborSet_eq_degree, card_edgeSet_subtype]

/-- Decomposes a vertex sum over `OneSubdivVertex G₁ ⊕ V₂` into sums over original vertices of
`G₁`, subdivision vertices of `G₁`, and vertices of `G₂`. -/
theorem sum_subdivisionVertexJoin_verts {M : Type*} [AddCommMonoid M] [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (f : (OneSubdivVertex G₁ ⊕ V₂) → M) :
    (∑ z : OneSubdivVertex G₁ ⊕ V₂, f z) =
      (∑ u : V₁, f (.inl (.inl u))) +
      (∑ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}, f (.inl (.inr e))) +
      ∑ v : V₂, f (.inr v) := by
  rw [Fintype.sum_sum_type, sum_oneSubdivVertex]

private def subdivisionVertexJoinEdgeEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (subdivisionVertexJoin G₁ G₂).edgeSet ≃
      G₁.oneSubdivision.edgeSet ⊕ G₂.edgeSet ⊕ ({e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet} × V₂) where
  toFun := fun ⟨e, he⟩ ↦
    e.fromRelNdrec (sym := (subdivisionVertexJoin G₁ G₂).symm) he
      (fun
        | .inl x₁, .inl x₂, h => .inl ⟨s(x₁, x₂), h⟩
        | .inr v₁, .inr v₂, h => .inr (.inl ⟨s(v₁, v₂), h⟩)
        | .inl (.inr e₀), .inr v, _ | .inr v, .inl (.inr e₀), _ => .inr (.inr (e₀, v))
        | .inl (.inl _), .inr _, h | .inr _, .inl (.inl _), h => False.elim h)
      (fun a b h ↦ by
        rcases a with (u₁ | e₁) | v₁ <;> rcases b with (u₂ | e₂) | v₂
        all_goals first
          | exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
          | exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext Sym2.eq_swap)
          | exact False.elim h
          | rfl)
  invFun
    | .inl ⟨e₁, he₁⟩ =>
      e₁.fromRelNdrec (sym := G₁.oneSubdivision.symm) he₁
        (fun x₁ x₂ h ↦ ⟨s(.inl x₁, .inl x₂), h⟩) (fun _ _ _ ↦ Subtype.ext Sym2.eq_swap)
    | .inr (.inl ⟨e₂, he₂⟩) =>
      e₂.fromRelNdrec (sym := G₂.symm) he₂
        (fun v₁ v₂ h ↦ ⟨s(.inr v₁, .inr v₂), h⟩) (fun _ _ _ ↦ Subtype.ext Sym2.eq_swap)
    | .inr (.inr (e₀, v)) => ⟨s(.inl (.inr e₀), .inr v), trivial⟩
  left_inv := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ x y =>
    rcases x with (u₁ | e₁) | v₁ <;> rcases y with (u₂ | e₂) | v₂
    exacts [rfl, rfl, False.elim he, rfl, rfl, rfl, False.elim he, Subtype.ext Sym2.eq_swap, rfl]
  right_inv
    | .inl ⟨e₁, _⟩ => by induction e₁ using Sym2.ind with | _ _ _ => rfl
    | .inr (.inl ⟨e₂, _⟩) => by induction e₂ using Sym2.ind with | _ _ _ => rfl
    | .inr (.inr (_, _)) => rfl

/-- Partition of `SimpleGraph.edgeWeightSum` on `subdivisionVertexJoin G₁ G₂` into the edges of
`G₁.oneSubdivision`, the edges of `G₂`, and the `|E(G₁)| · |V₂|` join edges between the subdivision
vertices of `G₁` and the vertices of `G₂`. -/
theorem edgeWeightSum_subdivisionVertexJoin [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (w : (OneSubdivVertex G₁ ⊕ V₂) → (OneSubdivVertex G₁ ⊕ V₂) → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    (subdivisionVertexJoin G₁ G₂).edgeWeightSum w hw =
      (∑ e : G₁.oneSubdivision.edgeSet,
        w (.inl (.inl (oneSubdivisionOrigVert e))) (.inl (.inr (oneSubdivisionSubdivVert e)))) +
      G₂.edgeWeightSum (fun v₁ v₂ ↦ w (.inr v₁) (.inr v₂)) (fun _ _ ↦ hw _ _) +
      ∑ e : {e₀ : Sym2 V₁ // e₀ ∈ G₁.edgeSet}, ∑ v : V₂, w (.inl (.inr e)) (.inr v) := by
  rw [edgeWeightSum_eq_sum_edgeSet,
    ← Equiv.sum_comp (subdivisionVertexJoinEdgeEquiv G₁ G₂).symm,
    Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1
  · refine Fintype.sum_congr _ _ fun e ↦ ?_
    have hmap :
        ((subdivisionVertexJoinEdgeEquiv G₁ G₂).symm (.inl e)).1 = e.1.map Sum.inl := by
      rcases e with ⟨e₁, he₁⟩
      induction e₁ using Sym2.ind with | _ _ _ => rfl
    rw [hmap, coe_edge_eq_s_origVert_subdivVert e]
    rfl
  · congr 1
    · rw [edgeWeightSum_eq_sum_edgeSet]
      refine Fintype.sum_congr _ _ fun ⟨e₂, he₂⟩ ↦ ?_
      induction e₂ using Sym2.ind with | _ _ _ => rfl
    · rw [Fintype.sum_prod_type]
      rfl

/-- Edge count of the subdivision-vertex join graph `subdivisionVertexJoin G₁ G₂`:
$|E(G_1 \dotplus G_2)| = 2 |E(G_1)| + |E(G_2)| + |E(G_1)| \cdot |V_2|$. -/
theorem card_edgeFinset_subdivisionVertexJoin [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    #(subdivisionVertexJoin G₁ G₂).edgeFinset =
      2 * #G₁.edgeFinset + #G₂.edgeFinset + #G₁.edgeFinset * Fintype.card V₂ := by
  rw [← SimpleGraph.card_edgeSet, Fintype.card_congr (subdivisionVertexJoinEdgeEquiv G₁ G₂),
    Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    SimpleGraph.card_edgeSet, card_edgeFinset_oneSubdivision, SimpleGraph.card_edgeSet,
    card_edgeSet_subtype, ← add_assoc]

end SubdivisionVertexJoin

end Papers.arxiv_2111_11006
