module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10828.MatrixDefs

/-!
# The Third (Bipartite Matrix) VRSP Decomposition Theorem

This module formalizes Claim 1 and Theorem 3 of Section 5
of `arXiv:2105.10828`:
- `BipartiteGridSubgraph`: semicomplete directed bipartite grid subgraph on a single arc label;
- `BipartiteMatrixGraph`: matrix graph decomposed into `BipartiteGridSubgraph`s with no same-row
  or same-column arcs and slice-intersection-connected row/column slice covers;
- `claim3`: isomorphism between `G` and the induced subgraph on real coordinate pairs `Z` inside
  `(G.contractSeq rowSlices) ⊠ (G.contractSeq colSlices)`;
- `theorem_5_vrspIn` and `theorem_5_vrsp`: repaired versions of Theorem 3
  under `vrspIn` and `vrsp` (including `theorem_5_vrsp_of_no_isolated` when `G` has no isolated
  vertices).

## Main declarations

- `BipartiteGridSubgraph`, `BipartiteMatrixGraph`, `BipartiteMatrixGraph.ofSliceConnected`
- `claim3`, `theorem_5_vrspIn`, `theorem_5_vrsp`, `theorem_5_vrsp_of_no_isolated`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{theorem_5}`, lines 1712–1742, 2099–2180).

## Formalization Notes

See `README.md#formalization-notes`, `Errata.lean`, and `ErrataBipartite.lean` for the
same-row/column arc
omission, non-uniform source/sink row/column counterexample (`vrsp` and `vrspIn`), phantom
`in-deg_Box = 0` omission (`vrspIn`), and isolated phantom vertex omission under edgeless
semicomplete subgraphs (`vrsp`).
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section BipartiteMatrixDefs

universe u u₁ u₂ u₃ v

/-- A semicomplete bipartite grid subgraph `B(tailSet, headSet)` arc-induced by all arcs carrying
`label`, with all arcs oriented from `tailSet` to `headSet` (encoding both forward-only and
backward-only `[X_a, X_b]` orientations). -/
structure BipartiteGridSubgraph {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    (G : LabelledDigraph V L) (row : V → I) (col : V → J) where
  /-- Arc label identifying this bipartite subgraph. -/
  label : L
  /-- Tail-side vertex grid. -/
  tailSet : Set V
  /-- Head-side vertex grid. -/
  headSet : Set V
  /-- `tailSet` is a rectangular grid. -/
  tail_isGrid : IsGrid row col tailSet
  /-- `headSet` is a rectangular grid. -/
  head_isGrid : IsGrid row col headSet
  /-- The two partite vertex sets are disjoint. -/
  disjoint : Disjoint tailSet headSet
  /-- Every arc carrying `label` has tail in `tailSet` and head in `headSet`. -/
  adj_mem : ∀ u v, G.Adj u v label → u ∈ tailSet ∧ v ∈ headSet
  /-- Either all pairs in `tailSet × headSet` have a `label`-arc or none do. -/
  semicomplete : (∀ u ∈ tailSet, ∀ v ∈ headSet, G.Adj u v label) ∨
    (∀ u ∈ tailSet, ∀ v ∈ headSet, ¬ G.Adj u v label)

/-- Repaired bipartite matrix graph structure for Theorem 3: injective matrix
coordinates `(row, col)`, semicomplete bipartite grid subgraphs covering all arcs, no same-row or
same-column arcs, and row/column slice lists generating the `row`/`col` equivalence relations. -/
structure BipartiteMatrixGraph {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} (G : LabelledDigraph V L) where
  /-- Row coordinate projection. -/
  row : V → I
  /-- Column coordinate projection. -/
  col : V → J
  /-- Distinct vertices occupy distinct matrix coordinates `(row v, col v)`. -/
  coord_inj : Injective (fun v ↦ (row v, col v))
  /-- Semicomplete bipartite grid subgraphs. -/
  parts : ι → BipartiteGridSubgraph G row col
  /-- Every arc of `G` belongs to one of the bipartite grid subgraphs. -/
  parts_cover_arcs : ∀ u v l, G.Adj u v l → ∃ s : ι, l = (parts s).label
  /-- No arc connects two vertices in the same row or in the same column. -/
  no_same_row_col : ∀ u v l, G.Adj u v l → row u ≠ row v ∧ col u ≠ col v
  /-- Row slices contracted sequentially in the first factor. -/
  rowSlices : List (Set V)
  /-- Column slices contracted sequentially in the second factor. -/
  colSlices : List (Set V)
  /-- Each row slice lies within a single matrix row. -/
  rowSlices_const : ∀ s ∈ rowSlices, ∃ i : I, ∀ v ∈ s, row v = i
  /-- Each column slice lies within a single matrix column. -/
  colSlices_const : ∀ s ∈ colSlices, ∃ j : J, ∀ v ∈ s, col v = j
  /-- Slices in `rowSlices` connect all vertices of each row via `OverlapRel`. -/
  rowSlices_overlap : ∀ u v : V, row u = row v → OverlapRel rowSlices u v
  /-- Slices in `colSlices` connect all vertices of each column via `OverlapRel`. -/
  colSlices_overlap : ∀ u v : V, col u = col v → OverlapRel colSlices u v

lemma fiber_overlapRel_of_sliceConnected {V : Type u} {K : Type u₁}
    {slices : List (Set V)} (coord : V → K)
    (hcover : ∀ v : V, ∃ s ∈ slices, v ∈ s)
    (hconn : ∀ k : K, SliceFiberConnected slices coord k)
    (hconst : ∀ s ∈ slices, ∃ k : K, ∀ v ∈ s, coord v = k)
    {u v : V} (heq : coord u = coord v) : OverlapRel slices u v := by
  have mem_fiber : ∀ x, coord x = coord u →
      ∃ s ∈ slices, (∀ w ∈ s, coord w = coord u) ∧ x ∈ s := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hcover x
    obtain ⟨k, hk⟩ := hconst s hs
    have hku : k = coord u := (hk x hxs).symm.trans hx
    exact ⟨s, hs, fun w hw ↦ (hk w hw).trans hku, hxs⟩
  exact (hconn (coord u)).overlapRel (mem_fiber u rfl) (mem_fiber v heq.symm)

/-- Construct a `BipartiteMatrixGraph` directly from covering row/column slice lists satisfying
`SliceFiberConnected` on each row/column fiber (Requirements 3–6 of Section 5). -/
@[expose] def BipartiteMatrixGraph.ofSliceConnected {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (row : V → I) (col : V → J) (hinj : Injective (fun v ↦ (row v, col v)))
    (parts : ι → BipartiteGridSubgraph G row col)
    (hcover_arcs : ∀ u v l, G.Adj u v l → ∃ s : ι, l = (parts s).label)
    (hnsc : ∀ u v l, G.Adj u v l → row u ≠ row v ∧ col u ≠ col v)
    (rowSlices colSlices : List (Set V))
    (hrow_cover : ∀ v, ∃ s ∈ rowSlices, v ∈ s) (hcol_cover : ∀ v, ∃ s ∈ colSlices, v ∈ s)
    (hrow_const : ∀ s ∈ rowSlices, ∃ i, ∀ v ∈ s, row v = i)
    (hcol_const : ∀ s ∈ colSlices, ∃ j, ∀ v ∈ s, col v = j)
    (hrow_conn : ∀ i : I, SliceFiberConnected rowSlices row i)
    (hcol_conn : ∀ j : J, SliceFiberConnected colSlices col j) :
    BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G where
  row := row
  col := col
  coord_inj := hinj
  parts := parts
  parts_cover_arcs := hcover_arcs
  no_same_row_col := hnsc
  rowSlices := rowSlices
  colSlices := colSlices
  rowSlices_const := hrow_const
  colSlices_const := hcol_const
  rowSlices_overlap _ _ heq :=
    fiber_overlapRel_of_sliceConnected row hrow_cover hrow_conn hrow_const heq
  colSlices_overlap _ _ heq :=
    fiber_overlapRel_of_sliceConnected col hcol_cover hcol_conn hcol_const heq

end BipartiteMatrixDefs

section BipartiteClaimAndTheorem

universe u u₁ u₂ u₃ v

private lemma mem_grid_of_row_col {V : Type u} {I : Type u₁} {J : Type u₂}
    {row : V → I} {col : V → J} {X : Set V} (hgrid : IsGrid row col X)
    {u x₁ x₂ : V} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hr : row x₁ = row u) (hc : col x₂ = col u) :
    u ∈ X := by
  rcases hgrid with ⟨I_X, J_X, -, -, -, rfl⟩
  exact ⟨hr ▸ hx₁.1, hc ▸ hx₂.2⟩

private lemma coordQuot_labels_eq {V : Type u} {K : Type u₁} {L : Type v}
    {G : LabelledDigraph V L} (coord : V → K)
    (hneq : ∀ u v l, G.Adj u v l → coord u ≠ coord v) :
    (coordQuotient G coord).labels = G.labels := by
  ext l
  simp only [LabelledDigraph.mem_labels, coordQuotient_adj]
  constructor
  · rintro ⟨a, b, -, u, v, -, -, huv⟩
    exact ⟨u, v, huv⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨⟨coord u, u, rfl⟩, ⟨coord v, v, rfl⟩,
      fun heq ↦ hneq u v l huv (congrArg Subtype.val heq), u, v, rfl, rfl, huv⟩

private noncomputable def rowSeqIso {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G) :
    Iso (G.contractSeq M.rowSlices) (coordQuotient G M.row) :=
  contractSeqIsoCoordQuotient G M.rowSlices M.row
    (overlapRel_iff_coord_eq M.row M.rowSlices_const M.rowSlices_overlap)

private noncomputable def colSeqIso {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G) :
    Iso (G.contractSeq M.colSlices) (coordQuotient G M.col) :=
  contractSeqIsoCoordQuotient G M.colSlices M.col
    (overlapRel_iff_coord_eq M.col M.colSlices_const M.colSlices_overlap)

/-- Matrix coordinate image `(row v, col v)` in `(range M.row) × (range M.col)`. -/
@[expose] def BipartiteMatrixGraph.coordPair {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G) (v : V) :
    Set.range M.row × Set.range M.col :=
  (⟨M.row v, v, rfl⟩, ⟨M.col v, v, rfl⟩)

private lemma coordPair_inj {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G) :
    Injective M.coordPair := by
  intro u v heq
  exact M.coord_inj (Prod.ext (congrArg Subtype.val (congrArg Prod.fst heq))
    (congrArg Subtype.val (congrArg Prod.snd heq)))

private lemma bipartite_adj_iff_interm {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G) (u v : V) (l : L) :
    (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).Adj
        (M.coordPair u) (M.coordPair v) l ↔ G.Adj u v l := by
  have hrow_lbl := coordQuot_labels_eq M.row fun x y l' h ↦ (M.no_same_row_col x y l' h).1
  have hcol_lbl := coordQuot_labels_eq M.col fun x y l' h ↦ (M.no_same_row_col x y l' h).2
  simp only [intermProd_adj, BipartiteMatrixGraph.coordPair, hrow_lbl, hcol_lbl,
    coordQuotient_adj]
  constructor
  · rintro (⟨⟨-, x, y, -, -, hxy⟩, hl, -⟩ | ⟨-, ⟨-, x, y, -, -, hxy⟩, hl⟩ |
      ⟨⟨-, x₁, y₁, hx₁, hy₁, h₁⟩, ⟨-, x₂, y₂, hx₂, hy₂, h₂⟩⟩)
    · exact absurd ⟨x, y, hxy⟩ hl
    · exact absurd ⟨x, y, hxy⟩ hl
    · obtain ⟨s, rfl⟩ := M.parts_cover_arcs x₁ y₁ l h₁
      have hm₁ := (M.parts s).adj_mem x₁ y₁ h₁
      have hm₂ := (M.parts s).adj_mem x₂ y₂ h₂
      have hu := mem_grid_of_row_col (M.parts s).tail_isGrid hm₁.1 hm₂.1 hx₁ hx₂
      have hv := mem_grid_of_row_col (M.parts s).head_isGrid hm₁.2 hm₂.2 hy₁ hy₂
      rcases (M.parts s).semicomplete with hfull | hempty
      · exact hfull u hu v hv
      · exact absurd h₁ (hempty x₁ hm₁.1 y₁ hm₁.2)
  · intro huv
    have hne := M.no_same_row_col u v l huv
    exact Or.inr (Or.inr
      ⟨⟨fun h ↦ hne.1 (congrArg Subtype.val h), u, v, rfl, rfl, huv⟩,
       ⟨fun h ↦ hne.2 (congrArg Subtype.val h), u, v, rfl, rfl, huv⟩⟩)

/-- Claim 1 in Section 5: the subgraph of
`G.contractSeq rowSlices ⊠ G.contractSeq colSlices` induced by the coordinate image `Z` of `V(G)`
is isomorphic to `G`. -/
noncomputable def claim3 {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G) :
    Iso G ((intermProd (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)).induce
      (Set.range fun v : V ↦
        (Quotient.mk (overlapSetoid M.rowSlices) v,
          Quotient.mk (overlapSetoid M.colSlices) v))) := by
  let ψ := intermProdCongr (rowSeqIso M) (colSeqIso M)
  let Zq : Set (Set.range M.row × Set.range M.col) := Set.range M.coordPair
  let Zs : Set (Quotient (overlapSetoid M.rowSlices) ×
      Quotient (overlapSetoid M.colSlices)) :=
    Set.range fun v : V ↦
      (Quotient.mk (overlapSetoid M.rowSlices) v, Quotient.mk (overlapSetoid M.colSlices) v)
  have hiso_q : Iso G ((intermProd (coordQuotient G M.row) (coordQuotient G M.col)).induce Zq) :=
    { toEquiv := Equiv.ofInjective M.coordPair (coordPair_inj M)
      map_adj_iff := fun u v l ↦ by
        simp only [LabelledDigraph.induce_adj]
        exact bipartite_adj_iff_interm M u v l }
  have himg : ψ.toEquiv '' Zs = Zq := by
    ext p
    simp only [Set.mem_image, Zs, Zq, Set.mem_range, ψ, intermProdCongr_apply]
    constructor
    · rintro ⟨q, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(Quotient.mk _ v, Quotient.mk _ v), ⟨v, rfl⟩, by
        simp [rowSeqIso, colSeqIso, BipartiteMatrixGraph.coordPair]⟩
  let e_sub : Zs ≃ Zq :=
    { toFun := fun p ↦ ⟨ψ.toEquiv p.1, himg ▸ ⟨p.1, p.2, rfl⟩⟩
      invFun := fun q ↦ ⟨ψ.toEquiv.symm q.1, by
        have hq : q.1 ∈ ψ.toEquiv '' Zs := himg.symm ▸ q.2
        obtain ⟨x, hx, hxeq⟩ := hq
        exact (ψ.toEquiv.symm_apply_eq.mpr hxeq.symm) ▸ hx⟩
      left_inv := fun p ↦ Subtype.ext (ψ.toEquiv.symm_apply_apply p.1)
      right_inv := fun q ↦ Subtype.ext (ψ.toEquiv.apply_symm_apply q.1) }
  have hiso_Z : Iso ((intermProd (G.contractSeq M.rowSlices)
      (G.contractSeq M.colSlices)).induce Zs)
      ((intermProd (coordQuotient G M.row) (coordQuotient G M.col)).induce Zq) :=
    { toEquiv := e_sub
      map_adj_iff := fun u v l ↦ by
        simp only [LabelledDigraph.induce_adj, e_sub]
        exact ψ.map_adj_iff u.1 v.1 l }
  exact hiso_q.trans hiso_Z.symm

private lemma phantom_no_interm_in_out {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G)
    {p : Set.range M.row × Set.range M.col} (hp : p ∉ Set.range M.coordPair) :
    (∀ q, ¬ (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p) ∧
    (∀ q, ¬ (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge p q) := by
  have hrow_lbl := coordQuot_labels_eq M.row fun x y l' h ↦ (M.no_same_row_col x y l' h).1
  have hcol_lbl := coordQuot_labels_eq M.col fun x y l' h ↦ (M.no_same_row_col x y l' h).2
  have sync_of : ∀ {a b l},
      (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).Adj a b l →
      (coordQuotient G M.row).Adj a.1 b.1 l ∧ (coordQuotient G M.col).Adj a.2 b.2 l := by
    intro a b l h
    simp only [intermProd_adj, hrow_lbl, hcol_lbl] at h
    rcases h with ⟨⟨-, u, v, -, -, huv⟩, hl, -⟩ | ⟨-, ⟨-, u, v, -, -, huv⟩, hl⟩ | h
    · exact absurd ⟨u, v, huv⟩ hl
    · exact absurd ⟨u, v, huv⟩ hl
    · exact h
  refine ⟨fun q ⟨l, h⟩ ↦ ?_, fun q ⟨l, h⟩ ↦ ?_⟩
  · obtain ⟨⟨-, x₁, y₁, -, hy₁, h₁⟩, ⟨-, x₂, y₂, -, hy₂, h₂⟩⟩ := sync_of h
    obtain ⟨s, rfl⟩ := M.parts_cover_arcs x₁ y₁ l h₁
    have hm₁ := (M.parts s).adj_mem x₁ y₁ h₁
    have hm₂ := (M.parts s).adj_mem x₂ y₂ h₂
    rcases (M.parts s).head_isGrid with ⟨I_h, J_h, -, -, hreal, hhead⟩
    rw [hhead] at hm₁ hm₂
    obtain ⟨v, hvr, hvc⟩ := hreal (M.row y₁) hm₁.2.1 (M.col y₂) hm₂.2.2
    apply hp
    refine ⟨v, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact hvr.trans hy₁
    · exact hvc.trans hy₂
  · obtain ⟨⟨-, x₁, y₁, hx₁, -, h₁⟩, ⟨-, x₂, y₂, hx₂, -, h₂⟩⟩ := sync_of h
    obtain ⟨s, rfl⟩ := M.parts_cover_arcs x₁ y₁ l h₁
    have hm₁ := (M.parts s).adj_mem x₁ y₁ h₁
    have hm₂ := (M.parts s).adj_mem x₂ y₂ h₂
    rcases (M.parts s).tail_isGrid with ⟨I_t, J_t, -, -, hreal, htail⟩
    rw [htail] at hm₁ hm₂
    obtain ⟨v, hvr, hvc⟩ := hreal (M.row x₁) hm₁.1.1 (M.col x₂) hm₂.1.2
    apply hp
    refine ⟨v, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact hvr.trans hx₁
    · exact hvc.trans hx₂

private lemma coord_vrspInSet_eq {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G)
    (hsrc_unif : ∀ v ∈ G.sources,
      (∀ u, M.row u = M.row v → u ∈ G.sources) ∧ (∀ u, M.col u = M.col v → u ∈ G.sources))
    (hphant_in : ∀ p ∉ Set.range M.coordPair,
      ∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p) :
    vrspInSet (coordQuotient G M.row) (coordQuotient G M.col) = Set.range M.coordPair := by
  let H := coordQuotient G M.row
  let K := coordQuotient G M.col
  let Z : Set (Set.range M.row × Set.range M.col) := Set.range M.coordPair
  have hZ_sub : Z ⊆ vrspInSet H K := by
    refine subset_vrspInSet ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v, rfl⟩, fun hbox ↦ ?_⟩
    have hv_ns : v ∉ G.sources := by
      intro hvs
      obtain ⟨q, hq⟩ := hbox
      rw [cartesianProd_hasEdge_iff] at hq
      rcases hq with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩
      · exact (hsrc_unif v hvs).1 y hy x ⟨l, hxy⟩
      · exact (hsrc_unif v hvs).2 y hy x ⟨l, hxy⟩
    obtain ⟨u, l, huv⟩ := (G.notMem_sources_iff v).mp hv_ns
    exact ⟨M.coordPair u, ⟨u, rfl⟩, l, (bipartite_adj_iff_interm M u v l).mpr huv⟩
  refine subset_antisymm ?_ hZ_sub
  intro p hp
  by_contra hpZ
  have hp_fix := (vrspInSet_fixed H K).symm ▸ hp
  obtain ⟨q, -, hqp⟩ := hp_fix.2 (hphant_in p hpZ)
  exact (phantom_no_interm_in_out M hpZ).1 q hqp

private lemma coord_vrspSet_eq {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G)
    (hsrc_unif : ∀ v ∈ G.sources,
      (∀ u, M.row u = M.row v → u ∈ G.sources) ∧ (∀ u, M.col u = M.col v → u ∈ G.sources))
    (hsnk_unif : ∀ v ∈ G.sinks,
      (∀ u, M.row u = M.row v → u ∈ G.sinks) ∧ (∀ u, M.col u = M.col v → u ∈ G.sinks))
    (hphant_deg : ∀ p ∉ Set.range M.coordPair,
      (∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p) ∨
      (∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge p q)) :
    vrspSet (coordQuotient G M.row) (coordQuotient G M.col) = Set.range M.coordPair := by
  let H := coordQuotient G M.row
  let K := coordQuotient G M.col
  let Z : Set (Set.range M.row × Set.range M.col) := Set.range M.coordPair
  have hZ_sub : Z ⊆ vrspSet H K := by
    refine subset_vrspSet ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v, rfl⟩, fun hbox ↦ ?_, fun hbox ↦ ?_⟩
    · have hv_ns : v ∉ G.sources := by
        intro hvs
        obtain ⟨q, hq⟩ := hbox
        rw [cartesianProd_hasEdge_iff] at hq
        rcases hq with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩
        · exact (hsrc_unif v hvs).1 y hy x ⟨l, hxy⟩
        · exact (hsrc_unif v hvs).2 y hy x ⟨l, hxy⟩
      obtain ⟨u, l, huv⟩ := (G.notMem_sources_iff v).mp hv_ns
      exact ⟨M.coordPair u, ⟨u, rfl⟩, l, (bipartite_adj_iff_interm M u v l).mpr huv⟩
    · have hv_ns : v ∉ G.sinks := by
        intro hvs
        obtain ⟨q, hq⟩ := hbox
        rw [cartesianProd_hasEdge_iff] at hq
        rcases hq with ⟨⟨l, -, x, y, hx, -, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, hx, -, hxy⟩⟩
        · exact (hsnk_unif v hvs).1 x hx y ⟨l, hxy⟩
        · exact (hsnk_unif v hvs).2 x hx y ⟨l, hxy⟩
      obtain ⟨w, l, hvw⟩ := (G.notMem_sinks_iff v).mp hv_ns
      exact ⟨M.coordPair w, ⟨w, rfl⟩, l, (bipartite_adj_iff_interm M v w l).mpr hvw⟩
  refine subset_antisymm ?_ hZ_sub
  intro p hp
  by_contra hpZ
  have hp_fix := (vrspSet_fixed H K).symm ▸ hp
  rcases hphant_deg p hpZ with hin | hout
  · obtain ⟨q, -, hqp⟩ := hp_fix.2.1 hin
    exact (phantom_no_interm_in_out M hpZ).1 q hqp
  · obtain ⟨q, -, hpq⟩ := hp_fix.2.2 hout
    exact (phantom_no_interm_in_out M hpZ).2 q hpq

/-- Repaired Theorem 3 under `vrspIn`: requires row/column source uniformity
and positive Cartesian in-degree at every phantom coordinate pair. -/
noncomputable def theorem_5_vrspIn {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G)
    (hsrc_unif : ∀ v ∈ G.sources,
      (∀ u, M.row u = M.row v → u ∈ G.sources) ∧ (∀ u, M.col u = M.col v → u ∈ G.sources))
    (hphant_in : ∀ p ∉ Set.range M.coordPair,
      ∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p) :
    Iso G (vrspIn (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) :=
  (isoVrspInOfSetEq (coord_vrspInSet_eq M hsrc_unif hphant_in)
    (Equiv.ofInjective M.coordPair (coordPair_inj M)) (bipartite_adj_iff_interm M)).trans
    (vrspInCongr (rowSeqIso M) (colSeqIso M)).symm

/-- Repaired Theorem 3 under full `vrsp`: requires row/column source and
sink uniformity, and positive total Cartesian degree at every phantom coordinate pair. -/
noncomputable def theorem_5_vrsp {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G)
    (hsrc_unif : ∀ v ∈ G.sources,
      (∀ u, M.row u = M.row v → u ∈ G.sources) ∧ (∀ u, M.col u = M.col v → u ∈ G.sources))
    (hsnk_unif : ∀ v ∈ G.sinks,
      (∀ u, M.row u = M.row v → u ∈ G.sinks) ∧ (∀ u, M.col u = M.col v → u ∈ G.sinks))
    (hphant_deg : ∀ p ∉ Set.range M.coordPair,
      (∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p) ∨
      (∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge p q)) :
    Iso G (vrsp (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) :=
  (isoVrspOfSetEq (coord_vrspSet_eq M hsrc_unif hsnk_unif hphant_deg)
    (Equiv.ofInjective M.coordPair (coordPair_inj M)) (bipartite_adj_iff_interm M)).trans
    (vrspCongr (rowSeqIso M) (colSeqIso M)).symm

/-- Corollary of `theorem_5_vrsp`: when `G` has no isolated vertices (for example, when every
bipartite subgraph is complete rather than edgeless), every phantom coordinate pair automatically
has positive Cartesian degree. -/
noncomputable def theorem_5_vrsp_of_no_isolated {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι : Type u₃} {L : Type v} {G : LabelledDigraph V L}
    (M : BipartiteMatrixGraph (I := I) (J := J) (ι := ι) G)
    (hno_iso : ∀ v : V, ¬ (v ∈ G.sources ∧ v ∈ G.sinks))
    (hsrc_unif : ∀ v ∈ G.sources,
      (∀ u, M.row u = M.row v → u ∈ G.sources) ∧ (∀ u, M.col u = M.col v → u ∈ G.sources))
    (hsnk_unif : ∀ v ∈ G.sinks,
      (∀ u, M.row u = M.row v → u ∈ G.sinks) ∧ (∀ u, M.col u = M.col v → u ∈ G.sinks)) :
    Iso G (vrsp (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) := by
  refine theorem_5_vrsp M hsrc_unif hsnk_unif fun p _ ↦ ?_
  obtain ⟨v, hv⟩ := p.1.2
  by_cases hvs : v ∈ G.sources
  · have hnsnk : v ∉ G.sinks := fun h ↦ hno_iso v ⟨hvs, h⟩
    obtain ⟨w, l, hvw⟩ := (G.notMem_sinks_iff v).mp hnsnk
    refine Or.inr ⟨(⟨M.row w, w, rfl⟩, p.2), l, Or.inl ⟨?_, rfl⟩⟩
    exact ⟨fun heq ↦ (M.no_same_row_col v w l hvw).1 (hv.trans (congrArg Subtype.val heq)),
      v, w, hv, rfl, hvw⟩
  · obtain ⟨u, l, huv⟩ := (G.notMem_sources_iff v).mp hvs
    refine Or.inl ⟨(⟨M.row u, u, rfl⟩, p.2), l, Or.inl ⟨?_, rfl⟩⟩
    exact ⟨fun heq ↦ (M.no_same_row_col u v l huv).1 ((congrArg Subtype.val heq).trans hv.symm),
      u, v, rfl, hv, huv⟩

end BipartiteClaimAndTheorem

end Papers.arxiv_2105_10828
