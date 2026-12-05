module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
   "On two graph isomorphism problems", arXiv:2111.05725 (arXiv:2111.05725v1),
   https://arxiv.org/abs/2111.05725. Original paper copyright (c) 2021 John Baptist Gauci and
   Jean Paul Zerafa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Four-Cycle Multiplicities, Edge-Factor Rigidity, and Cartesian Products of Cycles

Foundational 4-cycle counting invariants, edge-factor isomorphism rigidity theorems, and Cartesian
product (`SimpleGraph.boxProd`) cycle-factor structure underlying the isomorphism classifications
for accordion graphs and quartic circulant graphs in Gauci and Zerafa (`arXiv:2111.05725v1`).

## Main declarations

- **Directed-edge and vertex 4-cycle multiplicities**:
  - `Papers.arxiv_2111_05725.c4Pairs`, `Papers.arxiv_2111_05725.c4OnEdge`,
    `Papers.arxiv_2111_05725.c4AtVert`: finite set of 4-cycle completion pairs across `(u, v)`,
    its cardinality, and the sum of edge 4-cycle multiplicities around a vertex.
  - `Papers.arxiv_2111_05725.c4OnEdge_symm`, `Papers.arxiv_2111_05725.c4OnEdge_map`,
    `Papers.arxiv_2111_05725.c4AtVert_map`: symmetry and graph-isomorphism invariance.
- **Edge-factor decompositions and 4-cycle rigidity**:
  - `Papers.arxiv_2111_05725.IsEdgeFactorDecomp`,
    `Papers.arxiv_2111_05725.restrictIsoOfAdjIff`: edge-disjoint spanning two-factor
    decompositions `G = G₁ ⊔ G₂` and restriction of ambient equivalences to factor isomorphisms.
  - `Papers.arxiv_2111_05725.iso_maps_factors_of_distinct_c4`,
    `Papers.arxiv_2111_05725.nonempty_factor_iso_of_distinct_c4`: factor preservation when the two
    factors carry distinct constant `c4OnEdge` values.
  - `Papers.arxiv_2111_05725.HasAlternatingSquares`,
    `Papers.arxiv_2111_05725.c4Pairs_edges_of_adj_left`,
    `Papers.arxiv_2111_05725.c4Pairs_edges_of_adj_right`,
    `Papers.arxiv_2111_05725.iso_maps_factors_of_alternating_squares`,
    `Papers.arxiv_2111_05725.nonempty_factor_iso_of_alternating_squares`: alternating-square
    characterization of 4-cycles when `c4OnEdge = 2` on every edge, and global factor preservation
    (or global factor swap) on connected graphs.
- **Cartesian products (`boxProd`) of graphs and cycle graphs**:
  - `Papers.arxiv_2111_05725.boxProdLeftSubgraph`,
    `Papers.arxiv_2111_05725.boxProdRightSubgraph`,
    `Papers.arxiv_2111_05725.isEdgeFactorDecomp_boxProd`: canonical left and right factor spanning
    subgraphs of `G □ H`.
  - `Papers.arxiv_2111_05725.hasAlternatingSquares_boxProd_cycleGraph`,
    `Papers.arxiv_2111_05725.c4OnEdge_boxProd_left`,
    `Papers.arxiv_2111_05725.c4OnEdge_cycleGraph`,
    `Papers.arxiv_2111_05725.c4OnEdge_boxProd_cycleGraph_left`,
    `Papers.arxiv_2111_05725.c4OnEdge_boxProd_cycleGraph_right`: alternating squares and exact
    4-cycle multiplicities (`3` when the parallel cycle length is `4`, else `2`) on
    `cycleGraph n₁ □ cycleGraph n₂` for `3 ≤ n₁, n₂`.
  - `Papers.arxiv_2111_05725.connectedComponentBoxProdLeftCycleGraphEquiv`,
    `Papers.arxiv_2111_05725.connectedComponentBoxProdRightCycleGraphEquiv`,
    `Papers.arxiv_2111_05725.card_connectedComponent_boxProdLeftSubgraph_cycleGraph`,
    `Papers.arxiv_2111_05725.card_connectedComponent_boxProdRightSubgraph_cycleGraph`: explicit
    component bijections and `Nat.card` component counts for canonical cycle-product factors.

## Source correspondence

- Section 1 (`RemarkDrawing`) and Section 2 (`theorem iso accordions`, `theorem bip iso`,
  `theorem nonbip iso`) of `arXiv:2111.05725v1`: canonical copies in Cartesian products
  `C_{n₁} □ C_{n₂}` and 4-cycle edge-type rigidity across two-factor decompositions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_05725

open SimpleGraph

/-! ### Directed-edge and vertex 4-cycle multiplicities -/

section FourCycleCounts

variable {V W : Type*}

/-- For vertices `u, v` of a finite simple graph `G`, `c4Pairs G u v` is the finite set of ordered
pairs `(w, z)` satisfying `G.Adj v w`, `w ≠ u`, `G.Adj w z`, `z ≠ v`, `z ≠ u`, and `G.Adj z u`
(completing `(u, v, w, z)` to a 4-cycle when `G.Adj u v`). -/
def c4Pairs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Finset (V × V) :=
  Finset.univ.filter (fun p : V × V ↦
    G.Adj v p.1 ∧ p.1 ≠ u ∧ G.Adj p.1 p.2 ∧ p.2 ≠ v ∧ p.2 ≠ u ∧ G.Adj p.2 u)

theorem c4Pairs_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    c4Pairs G u v = Finset.univ.filter (fun p : V × V ↦
      G.Adj v p.1 ∧ p.1 ≠ u ∧ G.Adj p.1 p.2 ∧ p.2 ≠ v ∧ p.2 ≠ u ∧ G.Adj p.2 u) := by rfl

@[simp, grind =]
theorem mem_c4Pairs [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : V × V} :
    p ∈ c4Pairs G u v ↔
      G.Adj v p.1 ∧ p.1 ≠ u ∧ G.Adj p.1 p.2 ∧ p.2 ≠ v ∧ p.2 ≠ u ∧ G.Adj p.2 u := by
  simp [c4Pairs]

/-- The number of 4-cycle completions `(w, z) ∈ c4Pairs G u v` across `(u, v)`. When `G.Adj u v`,
this is the number of 4-cycles of `G` traversing the directed edge `u → v`. -/
def c4OnEdge [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : ℕ :=
  (c4Pairs G u v).card

theorem c4OnEdge_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : c4OnEdge G u v = (c4Pairs G u v).card := by rfl

/-- Sum of `c4OnEdge G u v` over all neighbors `v` of `u` in `G`. -/
def c4AtVert [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : ℕ :=
  ∑ v ∈ G.neighborFinset u, c4OnEdge G u v

theorem c4AtVert_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : c4AtVert G u = ∑ v ∈ G.neighborFinset u, c4OnEdge G u v := by rfl

/-- Reversing the ordered pair `(u, v)` preserves `c4OnEdge` via `(w, z) ↦ (z, w)`. -/
theorem c4OnEdge_symm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    c4OnEdge G u v = c4OnEdge G v u := by
  rw [c4OnEdge_def, c4OnEdge_def]
  refine Finset.card_nbij Prod.swap ?_ ?_ ?_
  · rintro ⟨w, z⟩ hp
    rw [Finset.mem_coe, mem_c4Pairs] at hp ⊢
    exact ⟨hp.2.2.2.2.2.symm, hp.2.2.2.1, hp.2.2.1.symm, hp.2.1, (G.ne_of_adj hp.1).symm,
      hp.1.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · rintro ⟨z, w⟩ hp
    rw [Set.mem_image]
    refine ⟨(w, z), ?_, rfl⟩
    rw [Finset.mem_coe, mem_c4Pairs] at hp ⊢
    exact ⟨hp.2.2.2.2.2.symm, hp.2.2.2.1, hp.2.2.1.symm, hp.2.1, (G.ne_of_adj hp.1).symm,
      hp.1.symm⟩

/-- Graph isomorphisms preserve `c4OnEdge`. -/
theorem c4OnEdge_map [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (u v : V) :
    c4OnEdge H (φ u) (φ v) = c4OnEdge G u v := by
  rw [c4OnEdge_def, c4OnEdge_def]
  symm
  refine Finset.card_nbij (fun p : V × V ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
  · rintro ⟨w, z⟩ hp
    rw [Finset.mem_coe, mem_c4Pairs] at hp ⊢
    exact ⟨φ.map_rel_iff.mpr hp.1, φ.injective.ne hp.2.1, φ.map_rel_iff.mpr hp.2.2.1,
      φ.injective.ne hp.2.2.2.1, φ.injective.ne hp.2.2.2.2.1, φ.map_rel_iff.mpr hp.2.2.2.2.2⟩
  · rintro ⟨w₁, z₁⟩ _ ⟨w₂, z₂⟩ _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (φ.injective h.1) (φ.injective h.2)
  · rintro ⟨w', z'⟩ hp
    rw [Set.mem_image]
    refine ⟨(φ.symm w', φ.symm z'), ?_, by simp⟩
    simp only [Finset.mem_coe, mem_c4Pairs] at hp ⊢
    have hw : φ (φ.symm w') = w' := φ.apply_symm_apply w'
    have hz : φ (φ.symm z') = z' := φ.apply_symm_apply z'
    refine ⟨?_, fun h ↦ hp.2.1 (hw ▸ congrArg φ h), ?_, fun h ↦ hp.2.2.2.1 (hz ▸ congrArg φ h),
      fun h ↦ hp.2.2.2.2.1 (hz ▸ congrArg φ h), ?_⟩
    · rw [← φ.map_rel_iff, hw]; exact hp.1
    · rw [← φ.map_rel_iff, hw, hz]; exact hp.2.2.1
    · rw [← φ.map_rel_iff, hz]; exact hp.2.2.2.2.2

/-- Graph isomorphisms preserve `c4AtVert`. -/
theorem c4AtVert_map [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (u : V) :
    c4AtVert H (φ u) = c4AtVert G u := by
  rw [c4AtVert_def, c4AtVert_def]
  symm
  refine Finset.sum_nbij (fun v ↦ φ v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    exact φ.map_rel_iff.mpr hv
  · intro v₁ _ v₂ _ h
    exact φ.injective h
  · intro w hw
    rw [Finset.mem_coe, mem_neighborFinset] at hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    rw [Finset.mem_coe, mem_neighborFinset]
    exact φ.map_rel_iff.mp ((φ.apply_symm_apply w).symm ▸ hw)
  · intro v _
    exact (c4OnEdge_map φ u v).symm

end FourCycleCounts

/-! ### Edge-factor decompositions and 4-cycle rigidity -/

section EdgeFactorRigidity

variable {V W : Type*}

/-- `IsEdgeFactorDecomp G G₁ G₂` states that `G` is the edge-disjoint union of two spanning
subgraphs `G₁` and `G₂`. -/
def IsEdgeFactorDecomp (G G₁ G₂ : SimpleGraph V) : Prop :=
  G = G₁ ⊔ G₂ ∧ Disjoint G₁ G₂

theorem isEdgeFactorDecomp_def (G G₁ G₂ : SimpleGraph V) :
    IsEdgeFactorDecomp G G₁ G₂ = (G = G₁ ⊔ G₂ ∧ Disjoint G₁ G₂) := by rfl

@[simp, grind =]
theorem isEdgeFactorDecomp_iff {G G₁ G₂ : SimpleGraph V} :
    IsEdgeFactorDecomp G G₁ G₂ ↔
      (∀ u v, G.Adj u v ↔ G₁.Adj u v ∨ G₂.Adj u v) ∧
        (∀ u v, ¬ (G₁.Adj u v ∧ G₂.Adj u v)) := by
  rw [isEdgeFactorDecomp_def, SimpleGraph.ext_iff, funext_iff, SimpleGraph.disjoint_left]
  simp only [funext_iff, sup_adj, eq_iff_iff, not_and]

/-- Swapping the two factors preserves `IsEdgeFactorDecomp`. -/
theorem IsEdgeFactorDecomp.symm {G G₁ G₂ : SimpleGraph V}
    (h : IsEdgeFactorDecomp G G₁ G₂) : IsEdgeFactorDecomp G G₂ G₁ := by
  rw [isEdgeFactorDecomp_def] at h ⊢
  exact ⟨h.1.trans (sup_comm G₁ G₂), h.2.symm⟩

/-- Build a graph isomorphism `G₁ ≃g H₁` from a vertex equivalence `e : V ≃ W` that preserves and
reflects adjacency pointwise. -/
def restrictIsoOfAdjIff {G₁ : SimpleGraph V} {H₁ : SimpleGraph W} (e : V ≃ W)
    (h : ∀ u v, G₁.Adj u v ↔ H₁.Adj (e u) (e v)) : G₁ ≃g H₁ where
  toEquiv := e
  map_rel_iff' {u v} := (h u v).symm

theorem restrictIsoOfAdjIff_def {G₁ : SimpleGraph V} {H₁ : SimpleGraph W} (e : V ≃ W)
    (h : ∀ u v, G₁.Adj u v ↔ H₁.Adj (e u) (e v)) :
    restrictIsoOfAdjIff e h = ⟨e, fun {u v} ↦ (h u v).symm⟩ := by rfl

@[simp]
theorem restrictIsoOfAdjIff_apply {G₁ : SimpleGraph V} {H₁ : SimpleGraph W} (e : V ≃ W)
    (h : ∀ u v, G₁.Adj u v ↔ H₁.Adj (e u) (e v)) (u : V) :
    restrictIsoOfAdjIff e h u = e u := by rfl

@[simp]
theorem restrictIsoOfAdjIff_symm_apply {G₁ : SimpleGraph V} {H₁ : SimpleGraph W} (e : V ≃ W)
    (h : ∀ u v, G₁.Adj u v ↔ H₁.Adj (e u) (e v)) (w : W) :
    (restrictIsoOfAdjIff e h).symm w = e.symm w := by rfl

private lemma iso_maps_left_factor_of_distinct_c4
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {c₁ c₂ : ℕ}
    (hG : IsEdgeFactorDecomp G G₁ G₂) (hH : IsEdgeFactorDecomp H H₁ H₂) (hc : c₁ ≠ c₂)
    (hG₁ : ∀ u v, G₁.Adj u v → c4OnEdge G u v = c₁)
    (hG₂ : ∀ u v, G₂.Adj u v → c4OnEdge G u v = c₂)
    (hH₁ : ∀ u v, H₁.Adj u v → c4OnEdge H u v = c₁)
    (hH₂ : ∀ u v, H₂.Adj u v → c4OnEdge H u v = c₂)
    (φ : G ≃g H) (u v : V) :
    G₁.Adj u v ↔ H₁.Adj (φ u) (φ v) := by
  rw [isEdgeFactorDecomp_iff] at hG hH
  constructor
  · intro huv
    have hGuv : G.Adj u v := (hG.1 u v).mpr (Or.inl huv)
    have hHuv : H.Adj (φ u) (φ v) := φ.map_rel_iff.mpr hGuv
    rcases (hH.1 (φ u) (φ v)).mp hHuv with h1 | h2
    · exact h1
    · exfalso
      have hmap := c4OnEdge_map φ u v
      rw [hG₁ u v huv, hH₂ (φ u) (φ v) h2] at hmap
      exact hc hmap.symm
  · intro hφuv
    have hHuv : H.Adj (φ u) (φ v) := (hH.1 (φ u) (φ v)).mpr (Or.inl hφuv)
    have hGuv : G.Adj u v := φ.map_rel_iff.mp hHuv
    rcases (hG.1 u v).mp hGuv with h1 | h2
    · exact h1
    · exfalso
      have hmap := c4OnEdge_map φ u v
      rw [hG₂ u v h2, hH₁ (φ u) (φ v) hφuv] at hmap
      exact hc hmap

/-- If `G = G₁ ⊔ G₂` and `H = H₁ ⊔ H₂` are edge-factor decompositions whose two factors carry
distinct constant 4-cycle multiplicities `c₁ ≠ c₂` in the ambient graphs, then every ambient
isomorphism `φ : G ≃g H` preserves both factor adjacency relations pointwise. -/
theorem iso_maps_factors_of_distinct_c4
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {c₁ c₂ : ℕ}
    (hG : IsEdgeFactorDecomp G G₁ G₂) (hH : IsEdgeFactorDecomp H H₁ H₂) (hc : c₁ ≠ c₂)
    (hG₁ : ∀ u v, G₁.Adj u v → c4OnEdge G u v = c₁)
    (hG₂ : ∀ u v, G₂.Adj u v → c4OnEdge G u v = c₂)
    (hH₁ : ∀ u v, H₁.Adj u v → c4OnEdge H u v = c₁)
    (hH₂ : ∀ u v, H₂.Adj u v → c4OnEdge H u v = c₂)
    (φ : G ≃g H) :
    (∀ u v, G₁.Adj u v ↔ H₁.Adj (φ u) (φ v)) ∧
      (∀ u v, G₂.Adj u v ↔ H₂.Adj (φ u) (φ v)) :=
  ⟨iso_maps_left_factor_of_distinct_c4 hG hH hc hG₁ hG₂ hH₁ hH₂ φ,
    iso_maps_left_factor_of_distinct_c4 hG.symm hH.symm hc.symm hG₂ hG₁ hH₂ hH₁ φ⟩

/-- Under the hypotheses of `iso_maps_factors_of_distinct_c4`, any isomorphism `φ : G ≃g H`
induces factor isomorphisms `G₁ ≃g H₁` and `G₂ ≃g H₂`. -/
theorem nonempty_factor_iso_of_distinct_c4
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {c₁ c₂ : ℕ}
    (hG : IsEdgeFactorDecomp G G₁ G₂) (hH : IsEdgeFactorDecomp H H₁ H₂) (hc : c₁ ≠ c₂)
    (hG₁ : ∀ u v, G₁.Adj u v → c4OnEdge G u v = c₁)
    (hG₂ : ∀ u v, G₂.Adj u v → c4OnEdge G u v = c₂)
    (hH₁ : ∀ u v, H₁.Adj u v → c4OnEdge H u v = c₁)
    (hH₂ : ∀ u v, H₂.Adj u v → c4OnEdge H u v = c₂)
    (φ : G ≃g H) :
    Nonempty (G₁ ≃g H₁) ∧ Nonempty (G₂ ≃g H₂) := by
  obtain ⟨h1, h2⟩ := iso_maps_factors_of_distinct_c4 hG hH hc hG₁ hG₂ hH₁ hH₂ φ
  exact ⟨⟨restrictIsoOfAdjIff φ.toEquiv h1⟩, ⟨restrictIsoOfAdjIff φ.toEquiv h2⟩⟩

/-- `HasAlternatingSquares G G₁ G₂` states that `G = G₁ ⊔ G₂` is an edge-factor decomposition in
which every vertex has at least two distinct `G₁`-neighbors and at least two distinct
`G₂`-neighbors, and every pair of incident `G₁`- and `G₂`-edges completes to an alternating
square. -/
def HasAlternatingSquares (G G₁ G₂ : SimpleGraph V) : Prop :=
  IsEdgeFactorDecomp G G₁ G₂ ∧
    (∀ u, ∃ v₁ v₂, v₁ ≠ v₂ ∧ G₁.Adj u v₁ ∧ G₁.Adj u v₂) ∧
    (∀ u, ∃ w₁ w₂, w₁ ≠ w₂ ∧ G₂.Adj u w₁ ∧ G₂.Adj u w₂) ∧
    (∀ u v w, G₁.Adj u v → G₂.Adj u w → ∃ x, G₂.Adj v x ∧ G₁.Adj w x)

theorem hasAlternatingSquares_def (G G₁ G₂ : SimpleGraph V) :
    HasAlternatingSquares G G₁ G₂ =
      (IsEdgeFactorDecomp G G₁ G₂ ∧
        (∀ u, ∃ v₁ v₂, v₁ ≠ v₂ ∧ G₁.Adj u v₁ ∧ G₁.Adj u v₂) ∧
        (∀ u, ∃ w₁ w₂, w₁ ≠ w₂ ∧ G₂.Adj u w₁ ∧ G₂.Adj u w₂) ∧
        (∀ u v w, G₁.Adj u v → G₂.Adj u w → ∃ x, G₂.Adj v x ∧ G₁.Adj w x)) := by rfl

@[simp, grind =]
theorem hasAlternatingSquares_iff {G G₁ G₂ : SimpleGraph V} :
    HasAlternatingSquares G G₁ G₂ ↔
      IsEdgeFactorDecomp G G₁ G₂ ∧
        (∀ u, ∃ v₁ v₂, v₁ ≠ v₂ ∧ G₁.Adj u v₁ ∧ G₁.Adj u v₂) ∧
        (∀ u, ∃ w₁ w₂, w₁ ≠ w₂ ∧ G₂.Adj u w₁ ∧ G₂.Adj u w₂) ∧
        (∀ u v w, G₁.Adj u v → G₂.Adj u w → ∃ x, G₂.Adj v x ∧ G₁.Adj w x) := by rfl

/-- Swapping the two factors preserves `HasAlternatingSquares`. -/
theorem HasAlternatingSquares.symm {G G₁ G₂ : SimpleGraph V}
    (h : HasAlternatingSquares G G₁ G₂) : HasAlternatingSquares G G₂ G₁ := by
  obtain ⟨hD, h1, h2, hSq⟩ := h
  exact ⟨hD.symm, h2, h1, fun u w v hw hv ↦ (hSq u v w hv hw).imp fun _ hx ↦ hx.symm⟩

private lemma mem_c4Pairs_of_alternating_square [Fintype V] [DecidableEq V]
    {G G₁ G₂ : SimpleGraph V} [DecidableRel G.Adj]
    (hD : IsEdgeFactorDecomp G G₁ G₂) {u v w z : V}
    (huv : G₁.Adj u v) (hvw : G₂.Adj v w) (hwz : G₁.Adj w z) (hzu : G₂.Adj z u) :
    (w, z) ∈ c4Pairs G u v := by
  rw [isEdgeFactorDecomp_iff] at hD
  simp only [mem_c4Pairs]
  refine ⟨(hD.1 v w).mpr (Or.inr hvw), ?_, (hD.1 w z).mpr (Or.inl hwz), ?_, ?_,
    (hD.1 z u).mpr (Or.inr hzu)⟩
  · exact fun hwu ↦ hD.2 u v ⟨huv, (hwu ▸ hvw).symm⟩
  · exact fun hzv ↦ hD.2 u v ⟨huv, (hzv ▸ hzu).symm⟩
  · exact G₂.ne_of_adj hzu

/-- Under `HasAlternatingSquares G G₁ G₂`, if every edge of `G` lies in at most (and hence
exactly) two 4-cycles, then every 4-cycle `(u, v, w, z)` on a `G₁`-edge `u v` alternates
`G₁, G₂, G₁, G₂`. -/
theorem c4Pairs_edges_of_adj_left [Fintype V] [DecidableEq V]
    {G G₁ G₂ : SimpleGraph V} [DecidableRel G.Adj]
    (hAlt : HasAlternatingSquares G G₁ G₂)
    (hc4 : ∀ u v, G.Adj u v → c4OnEdge G u v = 2)
    {u v w z : V} (huv : G₁.Adj u v) (hp : (w, z) ∈ c4Pairs G u v) :
    G₂.Adj v w ∧ G₁.Adj w z ∧ G₂.Adj z u := by
  obtain ⟨hD, _, hDeg₂, hSq⟩ := hAlt
  obtain ⟨z₁, z₂, hz₁₂, huz₁, huz₂⟩ := hDeg₂ u
  obtain ⟨w₁, hvw₁, hz₁w₁⟩ := hSq u v z₁ huv huz₁
  obtain ⟨w₂, hvw₂, hz₂w₂⟩ := hSq u v z₂ huv huz₂
  have hp₁ : (w₁, z₁) ∈ c4Pairs G u v :=
    mem_c4Pairs_of_alternating_square hD huv hvw₁ hz₁w₁.symm huz₁.symm
  have hp₂ : (w₂, z₂) ∈ c4Pairs G u v :=
    mem_c4Pairs_of_alternating_square hD huv hvw₂ hz₂w₂.symm huz₂.symm
  have hne : ((w₁, z₁) : V × V) ≠ (w₂, z₂) := fun h ↦ hz₁₂ (congrArg Prod.snd h)
  have hsub : ({(w₁, z₁), (w₂, z₂)} : Finset (V × V)) ⊆ c4Pairs G u v := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hGuv : G.Adj u v := ((isEdgeFactorDecomp_iff.mp hD).1 u v).mpr (Or.inl huv)
  have hcard : (c4Pairs G u v).card ≤ ({(w₁, z₁), (w₂, z₂)} : Finset (V × V)).card := by
    rw [Finset.card_pair hne, ← c4OnEdge_def, hc4 u v hGuv]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h | h <;> rw [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨hvw₁, hz₁w₁.symm, huz₁.symm⟩
  · exact ⟨hvw₂, hz₂w₂.symm, huz₂.symm⟩

/-- Under `HasAlternatingSquares G G₁ G₂`, if every edge of `G` has `c4OnEdge G u v = 2`, then
every 4-cycle `(u, v, w, z)` on a `G₂`-edge `u v` alternates `G₂, G₁, G₂, G₁`. -/
theorem c4Pairs_edges_of_adj_right [Fintype V] [DecidableEq V]
    {G G₁ G₂ : SimpleGraph V} [DecidableRel G.Adj]
    (hAlt : HasAlternatingSquares G G₁ G₂)
    (hc4 : ∀ u v, G.Adj u v → c4OnEdge G u v = 2)
    {u v w z : V} (huv : G₂.Adj u v) (hp : (w, z) ∈ c4Pairs G u v) :
    G₁.Adj v w ∧ G₂.Adj w z ∧ G₁.Adj z u :=
  c4Pairs_edges_of_adj_left hAlt.symm hc4 huv hp

private def SameFactorEdge {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    (φ : G ≃g H) (u v : V) : Prop :=
  (G₁.Adj u v ∧ H₁.Adj (φ u) (φ v)) ∨ (G₂.Adj u v ∧ H₂.Adj (φ u) (φ v))

private lemma sameFactorEdge_symm {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    (φ : G ≃g H) {u v : V} (h : SameFactorEdge (G₁ := G₁) (G₂ := G₂) (H₁ := H₁) (H₂ := H₂) φ u v) :
    SameFactorEdge (G₁ := G₁) (G₂ := G₂) (H₁ := H₁) (H₂ := H₂) φ v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

private lemma sameFactorEdge_step_one_two [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W} [DecidableRel H.Adj]
    (hAltG : HasAlternatingSquares G G₁ G₂) (hAltH : HasAlternatingSquares H H₁ H₂)
    (hc4H : ∀ x y, H.Adj x y → c4OnEdge H x y = 2)
    (φ : G ≃g H) {u v w : V}
    (huvG : G₁.Adj u v) (huvH : H₁.Adj (φ u) (φ v)) (huwG : G₂.Adj u w) :
    H₂.Adj (φ u) (φ w) := by
  obtain ⟨x, hvx, hwx⟩ := hAltG.2.2.2 u v w huvG huwG
  have hDG := isEdgeFactorDecomp_iff.mp hAltG.1
  have hpH : (φ x, φ w) ∈ c4Pairs H (φ u) (φ v) := by
    rw [mem_c4Pairs]
    exact ⟨φ.map_rel_iff.mpr ((hDG.1 v x).mpr (Or.inr hvx)),
      φ.injective.ne fun hxu ↦ hDG.2 u v ⟨huvG, (hxu ▸ hvx).symm⟩,
      φ.map_rel_iff.mpr ((hDG.1 x w).mpr (Or.inl hwx.symm)),
      φ.injective.ne fun hwv ↦ hDG.2 u v ⟨huvG, hwv ▸ huwG⟩,
      φ.injective.ne (G₂.ne_of_adj huwG.symm),
      φ.map_rel_iff.mpr ((hDG.1 w u).mpr (Or.inr huwG.symm))⟩
  exact (c4Pairs_edges_of_adj_left hAltH hc4H huvH hpH).2.2.symm

private lemma sameFactorEdge_incident [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W} [DecidableRel H.Adj]
    (hAltG : HasAlternatingSquares G G₁ G₂) (hAltH : HasAlternatingSquares H H₁ H₂)
    (hc4H : ∀ x y, H.Adj x y → c4OnEdge H x y = 2)
    (φ : G ≃g H) {u v w : V}
    (hs : SameFactorEdge (G₁ := G₁) (G₂ := G₂) (H₁ := H₁) (H₂ := H₂) φ u v)
    (huw : G.Adj u w) :
    SameFactorEdge (G₁ := G₁) (G₂ := G₂) (H₁ := H₁) (H₂ := H₂) φ u w := by
  have huw' := ((isEdgeFactorDecomp_iff.mp hAltG.1).1 u w).mp huw
  rcases hs with ⟨huvG, huvH⟩ | ⟨huvG, huvH⟩
  · rcases huw' with huwG | huwG
    · obtain ⟨y, _, _, huyG, _⟩ := hAltG.2.2.1 u
      have huyH : H₂.Adj (φ u) (φ y) :=
        sameFactorEdge_step_one_two hAltG hAltH hc4H φ huvG huvH huyG
      have huwH : H₁.Adj (φ u) (φ w) :=
        sameFactorEdge_step_one_two hAltG.symm hAltH.symm hc4H φ huyG huyH huwG
      exact Or.inl ⟨huwG, huwH⟩
    · exact Or.inr ⟨huwG, sameFactorEdge_step_one_two hAltG hAltH hc4H φ huvG huvH huwG⟩
  · rcases huw' with huwG | huwG
    · exact Or.inl ⟨huwG,
        sameFactorEdge_step_one_two hAltG.symm hAltH.symm hc4H φ huvG huvH huwG⟩
    · obtain ⟨y, _, _, huyG, _⟩ := hAltG.2.1 u
      have huyH : H₁.Adj (φ u) (φ y) :=
        sameFactorEdge_step_one_two hAltG.symm hAltH.symm hc4H φ huvG huvH huyG
      have huwH : H₂.Adj (φ u) (φ w) :=
        sameFactorEdge_step_one_two hAltG hAltH hc4H φ huyG huyH huwG
      exact Or.inr ⟨huwG, huwH⟩

private lemma sameFactorEdge_of_walk [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W} [DecidableRel H.Adj]
    (hAltG : HasAlternatingSquares G G₁ G₂) (hAltH : HasAlternatingSquares H H₁ H₂)
    (hc4H : ∀ x y, H.Adj x y → c4OnEdge H x y = 2)
    (φ : G ≃g H) {x y : V} (p : G.Walk x y) :
    ∀ {z w : V},
      SameFactorEdge (G₁ := G₁) (G₂ := G₂) (H₁ := H₁) (H₂ := H₂) φ x z →
      G.Adj y w →
      SameFactorEdge (G₁ := G₁) (G₂ := G₂) (H₁ := H₁) (H₂ := H₂) φ y w := by
  induction p with
  | nil =>
    intro z w hxz hyw
    exact sameFactorEdge_incident hAltG hAltH hc4H φ hxz hyw
  | @cons a b c hab p' ih =>
    intro z w haz hcw
    have hab' := sameFactorEdge_incident hAltG hAltH hc4H φ haz hab
    exact ih (sameFactorEdge_symm φ hab') hcw

private lemma iso_maps_factors_imp_of_seed [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W} [DecidableRel H.Adj]
    (hConn : G.Connected)
    (hAltG : HasAlternatingSquares G G₁ G₂) (hAltH : HasAlternatingSquares H H₁ H₂)
    (hc4H : ∀ x y, H.Adj x y → c4OnEdge H x y = 2)
    (φ : G ≃g H) {u₀ v₀ : V} (hseed : G₁.Adj u₀ v₀ ∧ H₁.Adj (φ u₀) (φ v₀)) :
    (∀ u v, G₁.Adj u v → H₁.Adj (φ u) (φ v)) ∧
      (∀ u v, G₂.Adj u v → H₂.Adj (φ u) (φ v)) := by
  have hAll : ∀ u v, G.Adj u v →
      SameFactorEdge (G₁ := G₁) (G₂ := G₂) (H₁ := H₁) (H₂ := H₂) φ u v := by
    intro u v huv
    obtain ⟨p⟩ := hConn u₀ u
    exact sameFactorEdge_of_walk hAltG hAltH hc4H φ p (Or.inl hseed) huv
  have hDG := isEdgeFactorDecomp_iff.mp hAltG.1
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases hAll u v ((hDG.1 u v).mpr (Or.inl huv)) with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact h1
    · exact False.elim (hDG.2 u v ⟨huv, h2⟩)
  · rcases hAll u v ((hDG.1 u v).mpr (Or.inr huv)) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact False.elim (hDG.2 u v ⟨h1, huv⟩)
    · exact h2

private lemma iso_maps_factors_of_seed [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hConn : G.Connected)
    (hAltG : HasAlternatingSquares G G₁ G₂) (hAltH : HasAlternatingSquares H H₁ H₂)
    (hc4G : ∀ x y, G.Adj x y → c4OnEdge G x y = 2)
    (hc4H : ∀ x y, H.Adj x y → c4OnEdge H x y = 2)
    (φ : G ≃g H) {u₀ v₀ : V} (hseed : G₁.Adj u₀ v₀ ∧ H₁.Adj (φ u₀) (φ v₀)) :
    (∀ u v, G₁.Adj u v ↔ H₁.Adj (φ u) (φ v)) ∧
      (∀ u v, G₂.Adj u v ↔ H₂.Adj (φ u) (φ v)) := by
  have hfwd := iso_maps_factors_imp_of_seed hConn hAltG hAltH hc4H φ hseed
  have hseed' : H₁.Adj (φ u₀) (φ v₀) ∧ G₁.Adj (φ.symm (φ u₀)) (φ.symm (φ v₀)) := by
    simpa only [RelIso.symm_apply_apply] using hseed.symm
  have hbwd := iso_maps_factors_imp_of_seed (φ.connected_iff.mp hConn) hAltH hAltG hc4G φ.symm
    hseed'
  refine ⟨fun u v ↦ ⟨hfwd.1 u v, fun h ↦ ?_⟩, fun u v ↦ ⟨hfwd.2 u v, fun h ↦ ?_⟩⟩
  · simpa only [RelIso.symm_apply_apply] using hbwd.1 (φ u) (φ v) h
  · simpa only [RelIso.symm_apply_apply] using hbwd.2 (φ u) (φ v) h

/-- If `G` is connected, `HasAlternatingSquares G G₁ G₂` and `HasAlternatingSquares H H₁ H₂` hold,
and every edge of `G` and `H` lies in exactly two 4-cycles, then any isomorphism `φ : G ≃g H`
either preserves both factor subgraphs `(G₁ ↦ H₁, G₂ ↦ H₂)` or swaps them globally
`(G₁ ↦ H₂, G₂ ↦ H₁)`. -/
theorem iso_maps_factors_of_alternating_squares
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hConn : G.Connected)
    (hAltG : HasAlternatingSquares G G₁ G₂) (hAltH : HasAlternatingSquares H H₁ H₂)
    (hc4G : ∀ u v, G.Adj u v → c4OnEdge G u v = 2)
    (hc4H : ∀ u v, H.Adj u v → c4OnEdge H u v = 2)
    (φ : G ≃g H) :
    ((∀ u v, G₁.Adj u v ↔ H₁.Adj (φ u) (φ v)) ∧
      (∀ u v, G₂.Adj u v ↔ H₂.Adj (φ u) (φ v))) ∨
    ((∀ u v, G₁.Adj u v ↔ H₂.Adj (φ u) (φ v)) ∧
      (∀ u v, G₂.Adj u v ↔ H₁.Adj (φ u) (φ v))) := by
  obtain ⟨u₀⟩ := hConn.nonempty
  obtain ⟨v₀, _, _, huv₀, _⟩ := hAltG.2.1 u₀
  have hGuv₀ : G.Adj u₀ v₀ := ((isEdgeFactorDecomp_iff.mp hAltG.1).1 u₀ v₀).mpr (Or.inl huv₀)
  have hHuv₀ : H.Adj (φ u₀) (φ v₀) := φ.map_rel_iff.mpr hGuv₀
  rcases ((isEdgeFactorDecomp_iff.mp hAltH.1).1 (φ u₀) (φ v₀)).mp hHuv₀ with h1 | h2
  · exact Or.inl (iso_maps_factors_of_seed hConn hAltG hAltH hc4G hc4H φ ⟨huv₀, h1⟩)
  · exact Or.inr (iso_maps_factors_of_seed hConn hAltG hAltH.symm hc4G hc4H φ ⟨huv₀, h2⟩)

/-- Under the hypotheses of `iso_maps_factors_of_alternating_squares`, any isomorphism `G ≃g H`
yields either `(G₁ ≃g H₁ ∧ G₂ ≃g H₂)` or `(G₁ ≃g H₂ ∧ G₂ ≃g H₁)`. -/
theorem nonempty_factor_iso_of_alternating_squares
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G G₁ G₂ : SimpleGraph V} {H H₁ H₂ : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hConn : G.Connected)
    (hAltG : HasAlternatingSquares G G₁ G₂) (hAltH : HasAlternatingSquares H H₁ H₂)
    (hc4G : ∀ u v, G.Adj u v → c4OnEdge G u v = 2)
    (hc4H : ∀ u v, H.Adj u v → c4OnEdge H u v = 2)
    (φ : G ≃g H) :
    (Nonempty (G₁ ≃g H₁) ∧ Nonempty (G₂ ≃g H₂)) ∨
      (Nonempty (G₁ ≃g H₂) ∧ Nonempty (G₂ ≃g H₁)) := by
  rcases iso_maps_factors_of_alternating_squares hConn hAltG hAltH hc4G hc4H φ with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨⟨restrictIsoOfAdjIff φ.toEquiv h1⟩, ⟨restrictIsoOfAdjIff φ.toEquiv h2⟩⟩
  · exact Or.inr ⟨⟨restrictIsoOfAdjIff φ.toEquiv h1⟩, ⟨restrictIsoOfAdjIff φ.toEquiv h2⟩⟩

end EdgeFactorRigidity

/-! ### Cartesian product (`boxProd`) factor subgraphs, `c4OnEdge`, and component counts -/

section BoxProdCycles

variable {α β : Type*}

/-- Decidability of adjacency in the Cartesian product `G □ H` when factor adjacencies and vertex
equalities are decidable. -/
scoped instance instDecidableRelBoxProdAdj [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1)
    boxProd_adj.symm

/-- The left-factor spanning subgraph of `G □ H`, retaining horizontal edges
`G.Adj p.1 q.1 ∧ p.2 = q.2`. -/
def boxProdLeftSubgraph (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj p q := (G □ H).Adj p q ∧ p.2 = q.2
  symm := ⟨fun _ _ ⟨h, h2⟩ ↦ ⟨h.symm, h2.symm⟩⟩
  loopless := ⟨fun p ⟨h, _⟩ ↦ (G □ H).loopless.irrefl p h⟩

@[simp, grind =]
theorem boxProdLeftSubgraph_adj {G : SimpleGraph α} {H : SimpleGraph β} {p q : α × β} :
    (boxProdLeftSubgraph G H).Adj p q ↔ G.Adj p.1 q.1 ∧ p.2 = q.2 := by
  simp only [boxProdLeftSubgraph, boxProd_adj]
  exact ⟨fun ⟨h, h2⟩ ↦ h.resolve_right fun ⟨hH, _⟩ ↦ H.ne_of_adj hH h2,
    fun ⟨hG, h2⟩ ↦ ⟨Or.inl ⟨hG, h2⟩, h2⟩⟩

theorem boxProdLeftSubgraph_def (G : SimpleGraph α) (H : SimpleGraph β) :
    boxProdLeftSubgraph G H =
      { Adj := fun p q ↦ G.Adj p.1 q.1 ∧ p.2 = q.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩ } := by
  ext p q
  simp

/-- Decidability of adjacency in `boxProdLeftSubgraph G H`. -/
instance instDecidableRelBoxProdLeftSubgraphAdj [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj] :
    DecidableRel (boxProdLeftSubgraph G H).Adj :=
  fun p q ↦ decidable_of_iff (G.Adj p.1 q.1 ∧ p.2 = q.2) boxProdLeftSubgraph_adj.symm

/-- The right-factor spanning subgraph of `G □ H`, retaining vertical edges
`H.Adj p.2 q.2 ∧ p.1 = q.1`. -/
def boxProdRightSubgraph (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj p q := (G □ H).Adj p q ∧ p.1 = q.1
  symm := ⟨fun _ _ ⟨h, h1⟩ ↦ ⟨h.symm, h1.symm⟩⟩
  loopless := ⟨fun p ⟨h, _⟩ ↦ (G □ H).loopless.irrefl p h⟩

@[simp, grind =]
theorem boxProdRightSubgraph_adj {G : SimpleGraph α} {H : SimpleGraph β} {p q : α × β} :
    (boxProdRightSubgraph G H).Adj p q ↔ H.Adj p.2 q.2 ∧ p.1 = q.1 := by
  simp only [boxProdRightSubgraph, boxProd_adj]
  exact ⟨fun ⟨h, h1⟩ ↦ h.resolve_left fun ⟨hG, _⟩ ↦ G.ne_of_adj hG h1,
    fun ⟨hH, h1⟩ ↦ ⟨Or.inr ⟨hH, h1⟩, h1⟩⟩

theorem boxProdRightSubgraph_def (G : SimpleGraph α) (H : SimpleGraph β) :
    boxProdRightSubgraph G H =
      { Adj := fun p q ↦ H.Adj p.2 q.2 ∧ p.1 = q.1
        symm := ⟨fun _ _ ⟨h2, h1⟩ ↦ ⟨h2.symm, h1.symm⟩⟩
        loopless := ⟨fun _ ⟨h2, _⟩ ↦ H.loopless.irrefl _ h2⟩ } := by
  ext p q
  simp

/-- Decidability of adjacency in `boxProdRightSubgraph G H`. -/
instance instDecidableRelBoxProdRightSubgraphAdj [DecidableEq α]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel H.Adj] :
    DecidableRel (boxProdRightSubgraph G H).Adj :=
  fun p q ↦ decidable_of_iff (H.Adj p.2 q.2 ∧ p.1 = q.1) boxProdRightSubgraph_adj.symm

/-- Every Cartesian product `G □ H` decomposes as the edge-disjoint union of
`boxProdLeftSubgraph G H` and `boxProdRightSubgraph G H`. -/
theorem isEdgeFactorDecomp_boxProd (G : SimpleGraph α) (H : SimpleGraph β) :
    IsEdgeFactorDecomp (G □ H) (boxProdLeftSubgraph G H) (boxProdRightSubgraph G H) := by
  rw [isEdgeFactorDecomp_iff]
  refine ⟨fun p q ↦ by simp [boxProd_adj], ?_⟩
  intro p q ⟨hL, hR⟩
  rw [boxProdLeftSubgraph_adj] at hL
  rw [boxProdRightSubgraph_adj] at hR
  exact G.ne_of_adj hL.1 hR.2

private lemma two_neighbors_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    ∃ v₁ v₂ : Fin n, v₁ ≠ v₂ ∧
      (SimpleGraph.cycleGraph n).Adj u v₁ ∧ (SimpleGraph.cycleGraph n).Adj u v₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨u - 1, u + 1, ?_, ?_, TauCeti.cycleGraph_adj_add_one (by omega) u⟩
  · simp only [ne_eq, sub_eq_iff_eq_add, add_assoc u, left_eq_add]
    exact ne_of_beq_false rfl
  · have hadj := TauCeti.cycleGraph_adj_add_one (m := m + 3) (by omega) (u - 1)
    rw [sub_add_cancel] at hadj
    exact hadj.symm

/-- For `3 ≤ n₁` and `3 ≤ n₂`, the Cartesian product `cycleGraph n₁ □ cycleGraph n₂` satisfies
`HasAlternatingSquares` with respect to its canonical left and right factor subgraphs. -/
theorem hasAlternatingSquares_boxProd_cycleGraph {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) :
    HasAlternatingSquares
      (SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂)
      (boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂))
      (boxProdRightSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)) := by
  rw [hasAlternatingSquares_iff]
  refine ⟨isEdgeFactorDecomp_boxProd _ _, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := two_neighbors_cycleGraph hn₁ a
    exact ⟨(v₁, b), (v₂, b), fun h ↦ hne (congrArg Prod.fst h),
      boxProdLeftSubgraph_adj.mpr ⟨hv₁, rfl⟩, boxProdLeftSubgraph_adj.mpr ⟨hv₂, rfl⟩⟩
  · rintro ⟨a, b⟩
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := two_neighbors_cycleGraph hn₂ b
    exact ⟨(a, w₁), (a, w₂), fun h ↦ hne (congrArg Prod.snd h),
      boxProdRightSubgraph_adj.mpr ⟨hw₁, rfl⟩, boxProdRightSubgraph_adj.mpr ⟨hw₂, rfl⟩⟩
  · rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ⟨w₁, w₂⟩ huv huw
    obtain ⟨huv₁, rfl⟩ := boxProdLeftSubgraph_adj.mp huv
    obtain ⟨huw₂, rfl⟩ := boxProdRightSubgraph_adj.mp huw
    exact ⟨(v₁, w₂), boxProdRightSubgraph_adj.mpr ⟨huw₂, rfl⟩,
      boxProdLeftSubgraph_adj.mpr ⟨huv₁, rfl⟩⟩

/-- On a horizontal edge `(a₁, b) -- (a₂, b)` of a Cartesian product `G □ H` (with `G.Adj a₁ a₂`),
the 4-cycle multiplicity decomposes as `c4OnEdge G a₁ a₂ + H.degree b`: horizontal 4-cycles in the
fiber `G × {b}` plus one canonical square for each `H`-neighbor of `b`. -/
theorem c4OnEdge_boxProd_left [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {a₁ a₂ : α} (b : β) (ha : G.Adj a₁ a₂) :
    c4OnEdge (G □ H) (a₁, b) (a₂, b) = c4OnEdge G a₁ a₂ + H.degree b := by
  let embH : α × α ↪ (α × β) × (α × β) :=
    ⟨fun p ↦ ((p.1, b), (p.2, b)), fun p₁ p₂ h ↦ by
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      exact Prod.ext h.1.1 h.2.1⟩
  let embV : β ↪ (α × β) × (α × β) :=
    ⟨fun y ↦ ((a₂, y), (a₁, y)), fun y₁ y₂ h ↦ by
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      exact h.1.2⟩
  have hdisj : Disjoint ((c4Pairs G a₁ a₂).map embH) ((H.neighborFinset b).map embV) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    obtain ⟨⟨w₁, z₁⟩, _, rfl⟩ := hx₁
    obtain ⟨y, hy, heq⟩ := hx₂
    rw [mem_neighborFinset] at hy
    have hby : y = b := congrArg (fun q : (α × β) × (α × β) ↦ q.1.2) heq
    exact H.ne_of_adj hy hby.symm
  have hunion : c4Pairs (G □ H) (a₁, b) (a₂, b) =
      (c4Pairs G a₁ a₂).map embH ∪ (H.neighborFinset b).map embV := by
    ext ⟨⟨w₁, w₂⟩, ⟨z₁, z₂⟩⟩
    simp only [mem_c4Pairs, Finset.mem_union, Finset.mem_map, mem_neighborFinset]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
      rw [boxProd_adj] at h₁ h₃ h₆
      dsimp only at h₁ h₃ h₆
      rcases h₁ with ⟨ha₂w₁, hbw₂⟩ | ⟨hbw₂, ha₂w₁⟩ <;>
        rcases h₆ with ⟨hz₁a₁, hz₂b⟩ | ⟨hz₂b, hz₁a₁⟩
      · subst hbw₂ hz₂b
        have hw₁z₁ : G.Adj w₁ z₁ :=
          (h₃.resolve_right fun ⟨hbb, _⟩ ↦ H.loopless.irrefl _ hbb).1
        refine Or.inl ⟨(w₁, z₁), ⟨ha₂w₁, ?_, hw₁z₁, ?_, ?_, hz₁a₁⟩, rfl⟩
        · exact fun h ↦ h₂ (Prod.ext h rfl)
        · exact fun h ↦ h₄ (Prod.ext h rfl)
        · exact fun h ↦ h₅ (Prod.ext h rfl)
      · have hw₁z₁ : w₁ = z₁ :=
          (h₃.resolve_left fun ⟨_, hw₂z₂⟩ ↦ H.ne_of_adj hz₂b (hbw₂ ▸ hw₂z₂).symm).2
        exact False.elim (h₂ (Prod.ext (hw₁z₁.trans hz₁a₁) hbw₂.symm))
      · have hw₁z₁ : w₁ = z₁ :=
          (h₃.resolve_left fun ⟨_, hw₂b⟩ ↦ H.ne_of_adj hbw₂ (hz₂b ▸ hw₂b).symm).2
        exact False.elim (h₄ (Prod.ext (ha₂w₁.trans hw₁z₁).symm hz₂b))
      · have hw₂z₂ : w₂ = z₂ :=
          (h₃.resolve_right fun ⟨_, hw₁z₁⟩ ↦ G.ne_of_adj ha (hz₁a₁ ▸ ha₂w₁.trans hw₁z₁).symm).2
        exact Or.inr ⟨w₂, hbw₂, Prod.ext (Prod.ext ha₂w₁ rfl) (Prod.ext hz₁a₁.symm hw₂z₂)⟩
    · rintro (⟨⟨x₁, y₁⟩, hx, heq⟩ | ⟨y, hy, heq⟩)
      · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
        refine ⟨boxProd_adj_left.mpr hx.1, ?_, boxProd_adj_left.mpr hx.2.2.1, ?_, ?_,
          boxProd_adj_left.mpr hx.2.2.2.2.2⟩
        · exact fun h ↦ hx.2.1 (congrArg Prod.fst h)
        · exact fun h ↦ hx.2.2.2.1 (congrArg Prod.fst h)
        · exact fun h ↦ hx.2.2.2.2.1 (congrArg Prod.fst h)
      · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
        have hyb : y ≠ b := (H.ne_of_adj hy).symm
        refine ⟨boxProd_adj_right.mpr hy, ?_, boxProd_adj_left.mpr ha.symm, ?_, ?_,
          boxProd_adj_right.mpr hy.symm⟩
        · exact fun h ↦ hyb (congrArg Prod.snd h)
        · exact fun h ↦ hyb (congrArg Prod.snd h)
        · exact fun h ↦ hyb (congrArg Prod.snd h)
  rw [c4OnEdge_def, hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    ← c4OnEdge_def, card_neighborFinset_eq_degree]

private lemma c4OnEdge_cycleGraph_succ {m : ℕ} (u : Fin (m + 3)) :
    c4OnEdge (SimpleGraph.cycleGraph (m + 3)) u (u + 1) =
      if m + 3 = 4 then 1 else 0 := by
  have hsub : c4Pairs (SimpleGraph.cycleGraph (m + 3)) u (u + 1) ⊆ {(u + 1 + 1, u - 1)} := by
    rintro ⟨w, z⟩ hp
    rw [mem_c4Pairs] at hp
    have hw : w ∈ (SimpleGraph.cycleGraph ((m + 1) + 2)).neighborSet (u + 1) := hp.1
    have hz : z ∈ (SimpleGraph.cycleGraph ((m + 1) + 2)).neighborSet u := hp.2.2.2.2.2.symm
    rw [SimpleGraph.cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hw hz
    rw [add_sub_cancel_right] at hw
    have hw' : w = u + 1 + 1 := hw.resolve_left hp.2.1
    have hz' : z = u - 1 := hz.resolve_right hp.2.2.2.1
    rw [Finset.mem_singleton, hw', hz']
  split_ifs with hm
  · have hm1 : m = 1 := by omega
    subst hm1
    have hmem : ((u + 1 + 1, u - 1) : Fin 4 × Fin 4) ∈
        c4Pairs (SimpleGraph.cycleGraph 4) u (u + 1) := by
      rw [mem_c4Pairs]; fin_cases u <;> decide
    have heq : c4Pairs (SimpleGraph.cycleGraph 4) u (u + 1) = {(u + 1 + 1, u - 1)} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
    rw [c4OnEdge_def, heq, Finset.card_singleton]
  · have hempty : c4Pairs (SimpleGraph.cycleGraph (m + 3)) u (u + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp' := Finset.mem_singleton.mp (hsub hp)
      subst hp'
      rw [mem_c4Pairs] at hp
      have hadj : u - 1 ∈ (SimpleGraph.cycleGraph ((m + 1) + 2)).neighborSet (u + 1 + 1) :=
        hp.2.2.1
      rw [SimpleGraph.cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
        add_sub_cancel_right] at hadj
      rcases hadj with h1 | h2
      · revert h1
        simp only [sub_eq_iff_eq_add, add_assoc u, left_eq_add]
        exact ne_of_beq_false rfl
      · rcases m with _ | _ | m
        · revert h2; simp only [sub_eq_iff_eq_add, add_assoc u, left_eq_add]
          exact ne_of_beq_false rfl
        · exact hm rfl
        · revert h2; simp only [sub_eq_iff_eq_add, add_assoc u, left_eq_add]
          exact ne_of_beq_false rfl
    rw [c4OnEdge_def, hempty, Finset.card_empty]

/-- In a cycle graph `cycleGraph n` (`3 ≤ n`), every edge lies in `1` 4-cycle when `n = 4` and in
`0` 4-cycles otherwise. -/
theorem c4OnEdge_cycleGraph {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (huv : (SimpleGraph.cycleGraph n).Adj u v) :
    c4OnEdge (SimpleGraph.cycleGraph n) u v = if n = 4 then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · exact c4OnEdge_cycleGraph_succ u
  · rw [c4OnEdge_symm]
    exact c4OnEdge_cycleGraph_succ v

/-- Every left-factor edge of `cycleGraph n₁ □ cycleGraph n₂` (`3 ≤ n₁`, `3 ≤ n₂`) has
`c4OnEdge = 3` when `n₁ = 4` and `2` otherwise. -/
theorem c4OnEdge_boxProd_cycleGraph_left {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {p q : Fin n₁ × Fin n₂}
    (hpq : (boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁)
      (SimpleGraph.cycleGraph n₂)).Adj p q) :
    c4OnEdge (SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂) p q =
      if n₁ = 4 then 3 else 2 := by
  obtain ⟨p₁, b⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  rw [boxProdLeftSubgraph_adj] at hpq
  obtain ⟨hpq₁, hbq⟩ := hpq
  dsimp only at hpq₁ hbq
  subst hbq
  rw [c4OnEdge_boxProd_left _ _ b hpq₁, c4OnEdge_cycleGraph hn₁ hpq₁]
  obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = m₂ + 3 := ⟨n₂ - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_degree_three_le]
  split_ifs <;> rfl

/-- Every right-factor edge of `cycleGraph n₁ □ cycleGraph n₂` (`3 ≤ n₁`, `3 ≤ n₂`) has
`c4OnEdge = 3` when `n₂ = 4` and `2` otherwise. -/
theorem c4OnEdge_boxProd_cycleGraph_right {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {p q : Fin n₁ × Fin n₂}
    (hpq : (boxProdRightSubgraph (SimpleGraph.cycleGraph n₁)
      (SimpleGraph.cycleGraph n₂)).Adj p q) :
    c4OnEdge (SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂) p q =
      if n₂ = 4 then 3 else 2 := by
  let φ := SimpleGraph.boxProdComm (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)
  rw [← c4OnEdge_map φ p q]
  refine c4OnEdge_boxProd_cycleGraph_left hn₂ hn₁ ?_
  rw [boxProdRightSubgraph_adj] at hpq
  rw [boxProdLeftSubgraph_adj]
  exact hpq

/-! ### Connected components of `boxProdLeftSubgraph` and `boxProdRightSubgraph` -/

private lemma snd_eq_of_boxProdLeftSubgraph_walk {G : SimpleGraph α} {H : SimpleGraph β}
    {p q : α × β} (w : (boxProdLeftSubgraph G H).Walk p q) : p.2 = q.2 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (boxProdLeftSubgraph_adj.mp hadj).2.trans ih

private lemma fst_eq_of_boxProdRightSubgraph_walk {G : SimpleGraph α} {H : SimpleGraph β}
    {p q : α × β} (w : (boxProdRightSubgraph G H).Walk p q) : p.1 = q.1 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (boxProdRightSubgraph_adj.mp hadj).2.trans ih

private lemma reachable_boxProdLeftSubgraph_of_preconnected {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Preconnected) {p q : α × β} (h : p.2 = q.2) :
    (boxProdLeftSubgraph G H).Reachable p q := by
  obtain ⟨a₁, b⟩ := p
  obtain ⟨a₂, b'⟩ := q
  dsimp only at h
  subst h
  let f : G →g boxProdLeftSubgraph G H :=
    { toFun := fun a ↦ (a, b)
      map_rel' := fun hadj ↦ boxProdLeftSubgraph_adj.mpr ⟨hadj, rfl⟩ }
  exact (hG a₁ a₂).map f

private lemma reachable_boxProdRightSubgraph_of_preconnected {G : SimpleGraph α}
    {H : SimpleGraph β} (hH : H.Preconnected) {p q : α × β} (h : p.1 = q.1) :
    (boxProdRightSubgraph G H).Reachable p q := by
  obtain ⟨a, b₁⟩ := p
  obtain ⟨a', b₂⟩ := q
  dsimp only at h
  subst h
  let f : H →g boxProdRightSubgraph G H :=
    { toFun := fun b ↦ (a, b)
      map_rel' := fun hadj ↦ boxProdRightSubgraph_adj.mpr ⟨hadj, rfl⟩ }
  exact (hH b₁ b₂).map f

/-- Explicit bijection between the connected components of the left-factor subgraph of
`cycleGraph n₁ □ cycleGraph n₂` (`1 ≤ n₁`) and `Fin n₂`, projecting the component of `(a, b)`
to `b`. -/
def connectedComponentBoxProdLeftCycleGraphEquiv {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) :
    (boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁)
      (SimpleGraph.cycleGraph n₂)).ConnectedComponent ≃ Fin n₂ where
  toFun := ConnectedComponent.lift Prod.snd fun _ _ p _ ↦ snd_eq_of_boxProdLeftSubgraph_walk p
  invFun b := (boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁)
    (SimpleGraph.cycleGraph n₂)).connectedComponentMk (⟨0, hn₁⟩, b)
  left_inv := ConnectedComponent.ind fun ⟨_, b⟩ ↦ by
    simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]
    exact reachable_boxProdLeftSubgraph_of_preconnected SimpleGraph.preconnected_cycleGraph rfl
  right_inv _ := rfl

@[simp]
theorem connectedComponentBoxProdLeftCycleGraphEquiv_apply_mk {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (p : Fin n₁ × Fin n₂) :
    connectedComponentBoxProdLeftCycleGraphEquiv hn₁
      ((boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁)
        (SimpleGraph.cycleGraph n₂)).connectedComponentMk p) = p.2 := by rfl

@[simp]
theorem connectedComponentBoxProdLeftCycleGraphEquiv_symm_apply {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (b : Fin n₂) :
    (connectedComponentBoxProdLeftCycleGraphEquiv hn₁).symm b =
      (boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁)
        (SimpleGraph.cycleGraph n₂)).connectedComponentMk (⟨0, hn₁⟩, b) := by rfl

/-- Explicit bijection between the connected components of the right-factor subgraph of
`cycleGraph n₁ □ cycleGraph n₂` (`1 ≤ n₂`) and `Fin n₁`, projecting the component of `(a, b)`
to `a`. -/
def connectedComponentBoxProdRightCycleGraphEquiv {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) :
    (boxProdRightSubgraph (SimpleGraph.cycleGraph n₁)
      (SimpleGraph.cycleGraph n₂)).ConnectedComponent ≃ Fin n₁ where
  toFun := ConnectedComponent.lift Prod.fst fun _ _ p _ ↦ fst_eq_of_boxProdRightSubgraph_walk p
  invFun a := (boxProdRightSubgraph (SimpleGraph.cycleGraph n₁)
    (SimpleGraph.cycleGraph n₂)).connectedComponentMk (a, ⟨0, hn₂⟩)
  left_inv := ConnectedComponent.ind fun ⟨a, _⟩ ↦ by
    simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]
    exact reachable_boxProdRightSubgraph_of_preconnected SimpleGraph.preconnected_cycleGraph rfl
  right_inv _ := rfl

@[simp]
theorem connectedComponentBoxProdRightCycleGraphEquiv_apply_mk {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂)
    (p : Fin n₁ × Fin n₂) :
    connectedComponentBoxProdRightCycleGraphEquiv hn₂
      ((boxProdRightSubgraph (SimpleGraph.cycleGraph n₁)
        (SimpleGraph.cycleGraph n₂)).connectedComponentMk p) = p.1 := by rfl

@[simp]
theorem connectedComponentBoxProdRightCycleGraphEquiv_symm_apply {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂)
    (a : Fin n₁) :
    (connectedComponentBoxProdRightCycleGraphEquiv hn₂).symm a =
      (boxProdRightSubgraph (SimpleGraph.cycleGraph n₁)
        (SimpleGraph.cycleGraph n₂)).connectedComponentMk (a, ⟨0, hn₂⟩) := by rfl

/-- For `1 ≤ n₁`, the left-factor subgraph of `cycleGraph n₁ □ cycleGraph n₂` has `n₂` connected
components. -/
theorem card_connectedComponent_boxProdLeftSubgraph_cycleGraph {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) :
    Nat.card (boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁)
      (SimpleGraph.cycleGraph n₂)).ConnectedComponent = n₂ := by
  rw [Nat.card_congr (connectedComponentBoxProdLeftCycleGraphEquiv hn₁), Nat.card_fin]

/-- For `1 ≤ n₂`, the right-factor subgraph of `cycleGraph n₁ □ cycleGraph n₂` has `n₁` connected
components. -/
theorem card_connectedComponent_boxProdRightSubgraph_cycleGraph {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) :
    Nat.card (boxProdRightSubgraph (SimpleGraph.cycleGraph n₁)
      (SimpleGraph.cycleGraph n₂)).ConnectedComponent = n₁ := by
  rw [Nat.card_congr (connectedComponentBoxProdRightCycleGraphEquiv hn₂), Nat.card_fin]

end BoxProdCycles

end Papers.arxiv_2111_05725
