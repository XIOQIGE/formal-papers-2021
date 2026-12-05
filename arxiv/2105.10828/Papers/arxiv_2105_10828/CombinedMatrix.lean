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

public import Papers.arxiv_2105_10828.BipartiteDecomp

/-!
# Combined Matrix Graph Structure and Intermediate-Product Isomorphism

This module formalizes the `CombinedMatrixGraph` carrier and Claim 2 of
Section 5 of `arXiv:2105.10828`:
- `CombinedMatrixGraph`: matrix graph combining pairwise vertex-disjoint, row-and-column isolated
  maximal `AlignedCartesianBlock`s with `BipartiteGridSubgraph`s having no same-row or
  same-column arcs;
- `CombinedMatrixGraph.ofSliceConnected` and `CombinedMatrixGraph.ofLists`: constructors from
  slice-intersection-connected covers or explicit coordinate index lists;
- structural trichotomy `interm_adj_cases` and `combined_adj_iff_interm`;
- `claim4`: isomorphism between `G` and the subgraph of `(G.contractSeq rowSlices) ⊠
  (G.contractSeq colSlices)` induced by the real coordinate pairs `Z`.

The full VRSP elimination theorems (`theorem_7_vrspIn` and `theorem_7_vrsp`) live in
`CombinedDecomp.lean`.

## Main declarations

- `CombinedMatrixGraph`, `CombinedMatrixGraph.ofSliceConnected`, `CombinedMatrixGraph.ofLists`
- `CombinedMatrixGraph.coordPair`, `CombinedMatrixGraph.rowSeqIso`,
  `CombinedMatrixGraph.colSeqIso`
- `interm_adj_cases`, `combined_adj_iff_interm`, `claim4`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{claim4}`,
  lines 2561–2572, 2916–2962).

## Formalization Notes

See `README.md#formalization-notes`, `ErrataMatrix.lean`, and `ErrataCombined.lean` for the omitted
hypotheses for
Claim 2: Cartesian block row/column isolation and global
non-same-row/column bipartite arcs.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section CombinedMatrixDefs

universe u u₁ u₂ u₃ u₄ v

/-- Repaired combined Cartesian-and-bipartite matrix graph structure: injective coordinates
`(row, col)`, pairwise disjoint isolated maximal Cartesian blocks, semicomplete bipartite grid
subgraphs with no same-row or same-column arcs and labels disjoint from the Cartesian blocks, and
row/column slice lists generating the `row` and `col` equivalences. -/
structure CombinedMatrixGraph {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} (G : LabelledDigraph V L) where
  /-- Row coordinate projection. -/
  row : V → I
  /-- Column coordinate projection. -/
  col : V → J
  /-- Distinct vertices occupy distinct matrix coordinates `(row v, col v)`. -/
  coord_inj : Injective (fun v ↦ (row v, col v))
  /-- Maximal Cartesian matrix subgraphs. -/
  cartBlocks : ι_M → AlignedCartesianBlock G row col
  /-- Semicomplete bipartite grid subgraphs. -/
  bipParts : ι_B → BipartiteGridSubgraph G row col
  /-- Each Cartesian block is maximal in `G`. -/
  cart_maximal : ∀ x : ι_M, (cartBlocks x).IsMaximal
  /-- Distinct Cartesian blocks have disjoint vertex sets. -/
  cart_disjoint : Pairwise (fun x y : ι_M ↦ Disjoint (cartBlocks x).verts (cartBlocks y).verts)
  /-- Each Cartesian block is row-and-column isolated in `G`. -/
  cart_isolated : ∀ x : ι_M, (cartBlocks x).IsIsolated
  /-- Row labels of any Cartesian block are disjoint from column labels of any Cartesian block. -/
  cart_row_col_disjoint : ∀ x y : ι_M,
    Disjoint (cartBlocks x).rowLabels (cartBlocks y).colLabels
  /-- Bipartite labels are disjoint from all Cartesian row and column labels. -/
  cart_bip_disjoint : ∀ x : ι_M, ∀ s : ι_B,
    (bipParts s).label ∉ (cartBlocks x).rowLabels ∧
    (bipParts s).label ∉ (cartBlocks x).colLabels
  /-- Every arc of `G` belongs either to a Cartesian block or to a bipartite subgraph. -/
  arcs_covered : ∀ u v l, G.Adj u v l →
    (∃ x : ι_M, l ∈ (cartBlocks x).rowLabels ∪ (cartBlocks x).colLabels) ∨
    (∃ s : ι_B, l = (bipParts s).label)
  /-- Bipartite arcs never connect vertices in the same row or in the same column. -/
  bip_no_same_row_col : ∀ u v l, (∃ s : ι_B, l = (bipParts s).label) → G.Adj u v l →
    row u ≠ row v ∧ col u ≠ col v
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

/-- Construct a `CombinedMatrixGraph` from covering row/column slice lists satisfying
`SliceFiberConnected` on each coordinate fiber. -/
@[expose] def CombinedMatrixGraph.ofSliceConnected {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (row : V → I) (col : V → J) (hinj : Injective (fun v ↦ (row v, col v)))
    (cartBlocks : ι_M → AlignedCartesianBlock G row col)
    (bipParts : ι_B → BipartiteGridSubgraph G row col)
    (hmax : ∀ x : ι_M, (cartBlocks x).IsMaximal)
    (hdisj : Pairwise (fun x y : ι_M ↦ Disjoint (cartBlocks x).verts (cartBlocks y).verts))
    (hisol : ∀ x : ι_M, (cartBlocks x).IsIsolated)
    (hrc : ∀ x y : ι_M, Disjoint (cartBlocks x).rowLabels (cartBlocks y).colLabels)
    (hcb : ∀ x : ι_M, ∀ s : ι_B,
      (bipParts s).label ∉ (cartBlocks x).rowLabels ∧
      (bipParts s).label ∉ (cartBlocks x).colLabels)
    (harcs : ∀ u v l, G.Adj u v l →
      (∃ x : ι_M, l ∈ (cartBlocks x).rowLabels ∪ (cartBlocks x).colLabels) ∨
      (∃ s : ι_B, l = (bipParts s).label))
    (hnsc : ∀ u v l, (∃ s : ι_B, l = (bipParts s).label) → G.Adj u v l →
      row u ≠ row v ∧ col u ≠ col v)
    (rowSlices colSlices : List (Set V))
    (hrow_cover : ∀ v, ∃ s ∈ rowSlices, v ∈ s) (hcol_cover : ∀ v, ∃ s ∈ colSlices, v ∈ s)
    (hrow_const : ∀ s ∈ rowSlices, ∃ i, ∀ v ∈ s, row v = i)
    (hcol_const : ∀ s ∈ colSlices, ∃ j, ∀ v ∈ s, col v = j)
    (hrow_conn : ∀ i : I, SliceFiberConnected rowSlices row i)
    (hcol_conn : ∀ j : J, SliceFiberConnected colSlices col j) :
    CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G where
  row := row
  col := col
  coord_inj := hinj
  cartBlocks := cartBlocks
  bipParts := bipParts
  cart_maximal := hmax
  cart_disjoint := hdisj
  cart_isolated := hisol
  cart_row_col_disjoint := hrc
  cart_bip_disjoint := hcb
  arcs_covered := harcs
  bip_no_same_row_col := hnsc
  rowSlices := rowSlices
  colSlices := colSlices
  rowSlices_const := hrow_const
  colSlices_const := hcol_const
  rowSlices_overlap _ _ heq :=
    fiber_overlapRel_of_sliceConnected row hrow_cover hrow_conn hrow_const heq
  colSlices_overlap _ _ heq :=
    fiber_overlapRel_of_sliceConnected col hcol_cover hcol_conn hcol_const heq

/-- Construct a `CombinedMatrixGraph` directly from explicit lists of row and column indices
covering all vertices of `G`. -/
@[expose] def CombinedMatrixGraph.ofLists {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (row : V → I) (col : V → J) (hinj : Injective (fun v ↦ (row v, col v)))
    (cartBlocks : ι_M → AlignedCartesianBlock G row col)
    (bipParts : ι_B → BipartiteGridSubgraph G row col)
    (hmax : ∀ x : ι_M, (cartBlocks x).IsMaximal)
    (hdisj : Pairwise (fun x y : ι_M ↦ Disjoint (cartBlocks x).verts (cartBlocks y).verts))
    (hisol : ∀ x : ι_M, (cartBlocks x).IsIsolated)
    (hrc : ∀ x y : ι_M, Disjoint (cartBlocks x).rowLabels (cartBlocks y).colLabels)
    (hcb : ∀ x : ι_M, ∀ s : ι_B,
      (bipParts s).label ∉ (cartBlocks x).rowLabels ∧
      (bipParts s).label ∉ (cartBlocks x).colLabels)
    (harcs : ∀ u v l, G.Adj u v l →
      (∃ x : ι_M, l ∈ (cartBlocks x).rowLabels ∪ (cartBlocks x).colLabels) ∨
      (∃ s : ι_B, l = (bipParts s).label))
    (hnsc : ∀ u v l, (∃ s : ι_B, l = (bipParts s).label) → G.Adj u v l →
      row u ≠ row v ∧ col u ≠ col v)
    (is : List I) (js : List J)
    (his : ∀ v : V, row v ∈ is) (hjs : ∀ v : V, col v ∈ js) :
    CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G where
  row := row
  col := col
  coord_inj := hinj
  cartBlocks := cartBlocks
  bipParts := bipParts
  cart_maximal := hmax
  cart_disjoint := hdisj
  cart_isolated := hisol
  cart_row_col_disjoint := hrc
  cart_bip_disjoint := hcb
  arcs_covered := harcs
  bip_no_same_row_col := hnsc
  rowSlices := is.map (matrixRow row)
  colSlices := js.map (matrixCol col)
  rowSlices_const := by
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨i, _, rfl⟩ := hs
    exact ⟨i, fun _ hv ↦ hv⟩
  colSlices_const := by
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨j, _, rfl⟩ := hs
    exact ⟨j, fun _ hv ↦ hv⟩
  rowSlices_overlap u v heq :=
    EqvGen.rel u v ⟨matrixRow row (row u), List.mem_map.mpr ⟨row u, his u, rfl⟩, rfl, heq.symm⟩
  colSlices_overlap u v heq :=
    EqvGen.rel u v ⟨matrixCol col (col u), List.mem_map.mpr ⟨col u, hjs u, rfl⟩, rfl, heq.symm⟩

/-- Matrix coordinate image `(row v, col v)` in `(range M.row) × (range M.col)`. -/
@[expose] def CombinedMatrixGraph.coordPair {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G) (v : V) :
    Set.range M.row × Set.range M.col :=
  (⟨M.row v, v, rfl⟩, ⟨M.col v, v, rfl⟩)

end CombinedMatrixDefs

section CombinedStructureAndClaim

universe u u₁ u₂ u₃ u₄ v

/-- Canonical isomorphism `G.contractSeq M.rowSlices ≅ coordQuotient G M.row`. -/
noncomputable def CombinedMatrixGraph.rowSeqIso {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G) :
    Iso (G.contractSeq M.rowSlices) (coordQuotient G M.row) :=
  contractSeqIsoCoordQuotient G M.rowSlices M.row
    (overlapRel_iff_coord_eq M.row M.rowSlices_const M.rowSlices_overlap)

/-- Canonical isomorphism `G.contractSeq M.colSlices ≅ coordQuotient G M.col`. -/
noncomputable def CombinedMatrixGraph.colSeqIso {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G) :
    Iso (G.contractSeq M.colSlices) (coordQuotient G M.col) :=
  contractSeqIsoCoordQuotient G M.colSlices M.col
    (overlapRel_iff_coord_eq M.col M.colSlices_const M.colSlices_overlap)

lemma CombinedMatrixGraph.coordPair_inj {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G) :
    Injective M.coordPair := by
  intro u v heq
  exact M.coord_inj (Prod.ext (congrArg Subtype.val (congrArg Prod.fst heq))
    (congrArg Subtype.val (congrArg Prod.snd heq)))

private lemma mem_grid_of_row_col {V : Type u} {I : Type u₁} {J : Type u₂}
    {row : V → I} {col : V → J} {X : Set V} (hgrid : IsGrid row col X)
    {u x₁ x₂ : V} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hr : row x₁ = row u) (hc : col x₂ = col u) :
    u ∈ X := by
  rcases hgrid with ⟨I_X, J_X, -, -, -, rfl⟩
  exact ⟨hr ▸ hx₁.1, hc ▸ hx₂.2⟩

lemma CombinedMatrixGraph.cart_rowIndices_disjoint {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {x y : ι_M} (hxy : x ≠ y) :
    Disjoint (M.cartBlocks x).rowIndices (M.cartBlocks y).rowIndices := by
  rw [Set.disjoint_left]
  intro i hix hiy
  obtain ⟨j, hj⟩ := (M.cartBlocks y).colIndices_nonempty
  obtain ⟨v, hvr, hvc⟩ := (M.cartBlocks y).realizes i hiy j hj
  have hvy : v ∈ (M.cartBlocks y).verts := ⟨hvr.symm ▸ hiy, hvc.symm ▸ hj⟩
  have hvx : v ∈ (M.cartBlocks x).verts := M.cart_isolated x v (Or.inl (hvr.symm ▸ hix))
  exact (M.cart_disjoint hxy).le_bot ⟨hvx, hvy⟩

lemma CombinedMatrixGraph.cart_colIndices_disjoint {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {x y : ι_M} (hxy : x ≠ y) :
    Disjoint (M.cartBlocks x).colIndices (M.cartBlocks y).colIndices := by
  rw [Set.disjoint_left]
  intro j hjx hjy
  obtain ⟨i, hi⟩ := (M.cartBlocks y).rowIndices_nonempty
  obtain ⟨v, hvr, hvc⟩ := (M.cartBlocks y).realizes i hi j hjy
  have hvy : v ∈ (M.cartBlocks y).verts := ⟨hvr.symm ▸ hi, hvc.symm ▸ hjy⟩
  have hvx : v ∈ (M.cartBlocks x).verts := M.cart_isolated x v (Or.inr (hvc.symm ▸ hjx))
  exact (M.cart_disjoint hxy).le_bot ⟨hvx, hvy⟩

private lemma rowQuot_adj_label_cases {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {a b : Set.range M.row} {l : L} (hadj : (coordQuotient G M.row).Adj a b l) :
    (∃ z : ι_M, l ∈ (M.cartBlocks z).colLabels) ∨ (∃ s : ι_B, l = (M.bipParts s).label) := by
  obtain ⟨hne, x, y, hx, hy, hxy⟩ := hadj
  have hr : M.row x ≠ M.row y := fun h ↦ hne (Subtype.ext (hx.symm.trans (h.trans hy)))
  rcases M.arcs_covered x y l hxy with ⟨z, hl | hl⟩ | ⟨s, hs⟩
  · exact absurd ((M.cartBlocks z).label_mem_iff x y l |>.1 hl hxy).2.2.2 hr
  · exact Or.inl ⟨z, hl⟩
  · exact Or.inr ⟨s, hs⟩

private lemma colQuot_adj_label_cases {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {a b : Set.range M.col} {l : L} (hadj : (coordQuotient G M.col).Adj a b l) :
    (∃ z : ι_M, l ∈ (M.cartBlocks z).rowLabels) ∨ (∃ s : ι_B, l = (M.bipParts s).label) := by
  obtain ⟨hne, x, y, hx, hy, hxy⟩ := hadj
  have hc : M.col x ≠ M.col y := fun h ↦ hne (Subtype.ext (hx.symm.trans (h.trans hy)))
  rcases M.arcs_covered x y l hxy with ⟨z, hl | hl⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨z, hl⟩
  · exact absurd ((M.cartBlocks z).label_mem_iff x y l |>.2 hl hxy).2.2.2 hc
  · exact Or.inr ⟨s, hs⟩

private lemma not_mem_colQuot_of_colLabel {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {z : ι_M} {l : L} (hl : l ∈ (M.cartBlocks z).colLabels) :
    l ∉ (coordQuotient G M.col).labels := by
  rintro ⟨a, b, hadj⟩
  rcases colQuot_adj_label_cases M hadj with ⟨z', hz'⟩ | ⟨s, rfl⟩
  · exact (M.cart_row_col_disjoint z' z).le_bot ⟨hz', hl⟩
  · exact (M.cart_bip_disjoint z s).2 hl

private lemma not_mem_rowQuot_of_rowLabel {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {z : ι_M} {l : L} (hl : l ∈ (M.cartBlocks z).rowLabels) :
    l ∉ (coordQuotient G M.row).labels := by
  rintro ⟨a, b, hadj⟩
  rcases rowQuot_adj_label_cases M hadj with ⟨z', hz'⟩ | ⟨s, rfl⟩
  · exact (M.cart_row_col_disjoint z z').le_bot ⟨hl, hz'⟩
  · exact (M.cart_bip_disjoint z s).1 hl

/-- Every arc of `intermProd (coordQuotient G M.row) (coordQuotient G M.col)` is either a
vertical asynchronous Cartesian block arc, a horizontal asynchronous Cartesian block arc, or a
synchronous bipartite arc. -/
lemma interm_adj_cases {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {p q : Set.range M.row × Set.range M.col} {l : L}
    (hadj : (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).Adj p q l) :
    (p.2 = q.2 ∧ ∃ z : ι_M, l ∈ (M.cartBlocks z).colLabels ∧
      (coordQuotient G M.row).Adj p.1 q.1 l) ∨
    (p.1 = q.1 ∧ ∃ z : ι_M, l ∈ (M.cartBlocks z).rowLabels ∧
      (coordQuotient G M.col).Adj p.2 q.2 l) ∨
    (∃ s : ι_B, l = (M.bipParts s).label ∧
      (coordQuotient G M.row).Adj p.1 q.1 l ∧ (coordQuotient G M.col).Adj p.2 q.2 l) := by
  rcases hadj with ⟨h1, hK, h2⟩ | ⟨h1, h2, hH⟩ | ⟨h1, h2⟩
  · rcases rowQuot_adj_label_cases M h1 with ⟨z, hz⟩ | ⟨s, rfl⟩
    · exact Or.inl ⟨h2, z, hz, h1⟩
    · exfalso
      obtain ⟨-, x, y, -, -, hxy⟩ := h1
      have hne := M.bip_no_same_row_col x y (M.bipParts s).label ⟨s, rfl⟩ hxy
      exact hK ⟨⟨M.col x, x, rfl⟩, ⟨M.col y, y, rfl⟩,
        fun heq ↦ hne.2 (congrArg Subtype.val heq), x, y, rfl, rfl, hxy⟩
  · rcases colQuot_adj_label_cases M h2 with ⟨z, hz⟩ | ⟨s, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, z, hz, h2⟩)
    · exfalso
      obtain ⟨-, x, y, -, -, hxy⟩ := h2
      have hne := M.bip_no_same_row_col x y (M.bipParts s).label ⟨s, rfl⟩ hxy
      exact hH ⟨⟨M.row x, x, rfl⟩, ⟨M.row y, y, rfl⟩,
        fun heq ↦ hne.1 (congrArg Subtype.val heq), x, y, rfl, rfl, hxy⟩
  · rcases rowQuot_adj_label_cases M h1 with ⟨z, hz⟩ | ⟨s, rfl⟩
    · exact absurd ⟨p.2, q.2, h2⟩ (not_mem_colQuot_of_colLabel M hz)
    · exact Or.inr (Or.inr ⟨s, rfl, h1, h2⟩)

/-- Adjacency correspondence on real coordinate pairs `M.coordPair` inside
`intermProd (coordQuotient G M.row) (coordQuotient G M.col)`. -/
lemma combined_adj_iff_interm {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (u v : V) (l : L) :
    (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).Adj
        (M.coordPair u) (M.coordPair v) l ↔ G.Adj u v l := by
  constructor
  · intro hadj
    rcases interm_adj_cases M hadj with ⟨hcol, z, hz, h1⟩ | ⟨hrow, z, hz, h2⟩ | ⟨s, rfl, h1, h2⟩
    · obtain ⟨-, x, y, hx, hy, hxy⟩ := h1
      change M.row x = M.row u at hx
      change M.row y = M.row v at hy
      have hmx := ((M.cartBlocks z).label_mem_iff x y l).2 hz hxy
      have hur : M.row u ∈ (M.cartBlocks z).rowIndices := hx ▸ hmx.1
      have huc : M.col u ∈ (M.cartBlocks z).colIndices := (M.cart_isolated z u (Or.inl hur)).2
      have hcol_uv : M.col v = M.col u := (congrArg Subtype.val hcol).symm
      exact ((M.cartBlocks z).col_aligned u v x y l hz huc hcol_uv hmx.2.2.1 hmx.2.2.2.symm
        hx.symm hy.symm).mpr hxy
    · obtain ⟨-, x, y, hx, hy, hxy⟩ := h2
      change M.col x = M.col u at hx
      change M.col y = M.col v at hy
      have hmx := ((M.cartBlocks z).label_mem_iff x y l).1 hz hxy
      have huc : M.col u ∈ (M.cartBlocks z).colIndices := hx ▸ hmx.2.1
      have hur : M.row u ∈ (M.cartBlocks z).rowIndices := (M.cart_isolated z u (Or.inr huc)).1
      have hrow_uv : M.row v = M.row u := (congrArg Subtype.val hrow).symm
      exact ((M.cartBlocks z).row_aligned u v x y l hz hur hrow_uv hmx.1 hmx.2.2.2.symm
        hx.symm hy.symm).mpr hxy
    · obtain ⟨-, x₁, y₁, hx₁, hy₁, h₁⟩ := h1
      obtain ⟨-, x₂, y₂, hx₂, hy₂, h₂⟩ := h2
      have hm₁ := (M.bipParts s).adj_mem x₁ y₁ h₁
      have hm₂ := (M.bipParts s).adj_mem x₂ y₂ h₂
      have hu := mem_grid_of_row_col (M.bipParts s).tail_isGrid hm₁.1 hm₂.1 hx₁ hx₂
      have hv := mem_grid_of_row_col (M.bipParts s).head_isGrid hm₁.2 hm₂.2 hy₁ hy₂
      rcases (M.bipParts s).semicomplete with hfull | hempty
      · exact hfull u hu v hv
      · exact absurd h₁ (hempty x₁ hm₁.1 y₁ hm₁.2)
  · intro huv
    rcases M.arcs_covered u v l huv with ⟨z, hz | hz⟩ | ⟨s, rfl⟩
    · have hr := ((M.cartBlocks z).label_mem_iff u v l).1 hz huv |>.2.2.2
      have hne : (⟨M.col u, u, rfl⟩ : Set.range M.col) ≠ ⟨M.col v, v, rfl⟩ := by
        intro heq
        have hc := congrArg Subtype.val heq
        have heq_uv := M.coord_inj (Prod.ext hr hc)
        exact hacyc v (.single ⟨l, heq_uv ▸ huv⟩)
      exact Or.inr (Or.inl ⟨Subtype.ext hr, ⟨hne, u, v, rfl, rfl, huv⟩,
        not_mem_rowQuot_of_rowLabel M hz⟩)
    · have hc := ((M.cartBlocks z).label_mem_iff u v l).2 hz huv |>.2.2.2
      have hne : (⟨M.row u, u, rfl⟩ : Set.range M.row) ≠ ⟨M.row v, v, rfl⟩ := by
        intro heq
        have hr := congrArg Subtype.val heq
        have heq_uv := M.coord_inj (Prod.ext hr hc)
        exact hacyc v (.single ⟨l, heq_uv ▸ huv⟩)
      exact Or.inl ⟨⟨hne, u, v, rfl, rfl, huv⟩, not_mem_colQuot_of_colLabel M hz, Subtype.ext hc⟩
    · have hne := M.bip_no_same_row_col u v (M.bipParts s).label ⟨s, rfl⟩ huv
      exact Or.inr (Or.inr
        ⟨⟨fun heq ↦ hne.1 (congrArg Subtype.val heq), u, v, rfl, rfl, huv⟩,
         ⟨fun heq ↦ hne.2 (congrArg Subtype.val heq), u, v, rfl, rfl, huv⟩⟩)

/-- Subgraph isomorphism for a combined matrix graph: the subgraph of
`G.contractSeq rowSlices ⊠ G.contractSeq colSlices` induced by the coordinate image `Z` of `V(G)`
is isomorphic to `G`. -/
noncomputable def claim4 {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G) :
    Iso G ((intermProd (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)).induce
      (Set.range fun v : V ↦
        (Quotient.mk (overlapSetoid M.rowSlices) v,
          Quotient.mk (overlapSetoid M.colSlices) v))) := by
  let ψ := intermProdCongr M.rowSeqIso M.colSeqIso
  let Zq : Set (Set.range M.row × Set.range M.col) := Set.range M.coordPair
  let Zs : Set (Quotient (overlapSetoid M.rowSlices) ×
      Quotient (overlapSetoid M.colSlices)) :=
    Set.range fun v : V ↦
      (Quotient.mk (overlapSetoid M.rowSlices) v, Quotient.mk (overlapSetoid M.colSlices) v)
  have hiso_q : Iso G ((intermProd (coordQuotient G M.row) (coordQuotient G M.col)).induce Zq) :=
    { toEquiv := Equiv.ofInjective M.coordPair M.coordPair_inj
      map_adj_iff := fun u v l ↦ by
        simp only [LabelledDigraph.induce_adj]
        exact combined_adj_iff_interm hacyc M u v l }
  have himg : ψ.toEquiv '' Zs = Zq := by
    ext p
    simp only [Set.mem_image, Zs, Zq, Set.mem_range, ψ, intermProdCongr_apply]
    constructor
    · rintro ⟨q, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(Quotient.mk _ v, Quotient.mk _ v), ⟨v, rfl⟩, by
        simp [CombinedMatrixGraph.rowSeqIso, CombinedMatrixGraph.colSeqIso,
          CombinedMatrixGraph.coordPair]⟩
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

end CombinedStructureAndClaim

end Papers.arxiv_2105_10828
