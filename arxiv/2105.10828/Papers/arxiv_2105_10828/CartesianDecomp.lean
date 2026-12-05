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
# The Fourth (Cartesian Matrix) VRSP Decomposition Theorem

This module formalizes Theorem 4 and the iterative `n`-fold Cartesian
VRSP decomposition remark in Section 5 of `arXiv:2105.10828`:
- `CartesianMatrixGraph`: coordinate-aligned Cartesian matrix graph structure pairing
  an `AlignedCartesianBlock` covering the full vertex set and arc set with row/column
  slice covers;
- `CartesianMatrixGraph.ofLists`: constructor from explicit row/column index lists;
- `CartesianMatrixGraph.row_induce_iso` and `CartesianMatrixGraph.col_induce_iso`: row and
  column subgraph isomorphisms `G[R_x] ≅ G[R_y]` and `G[C_x] ≅ G[C_y]`;
- `theorem_6_vrspIn` and `theorem_6_vrsp`: `G ≅ (G.contractSeq rowSlices) \boxbackslash
  (G.contractSeq colSlices)` (for acyclic `G`);
- `vrspList_iso_cartesianProdList` and `cartesianProd_cartesianMatrixGraph`: iterative `n`-fold
  decomposition of label-disjoint VRSP products.

## Main declarations

- `CartesianMatrixGraph`, `CartesianMatrixGraph.ofLists`, `CartesianMatrixGraph.coordPair`
- `CartesianMatrixGraph.row_induce_iso`, `CartesianMatrixGraph.col_induce_iso`
- `CartesianMatrixGraph.block_isMaximal`
- `theorem_6_cartesianProd`, `theorem_6_vrspIn`, `theorem_6_vrsp`
- `vrspList_iso_cartesianProdList`, `cartesianProd_rowQuotient_iso`,
  `cartesianProd_colQuotient_iso`, `cartesianProd_cartesianMatrixGraph`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{theorem_6}`,
  lines 1743, 2501–2530).

## Formalization Notes

See `README.md#formalization-notes` and `ErrataMatrix.lean` for the coordinate-aligned vs unaligned
row/column
subgraph isomorphism counterexample for Theorem 4.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section CartesianMatrixDefs

universe u u₁ u₂ v

/-- Repaired Cartesian matrix graph structure: injective matrix coordinates `(row, col)`, a
full-grid `AlignedCartesianBlock` covering every vertex and arc of `G`, and row/column slice
lists whose overlap equivalence relations match `row` and `col`. -/
structure CartesianMatrixGraph {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} (G : LabelledDigraph V L) where
  /-- Row coordinate projection. -/
  row : V → I
  /-- Column coordinate projection. -/
  col : V → J
  /-- Distinct vertices occupy distinct matrix coordinates `(row v, col v)`. -/
  coord_inj : Injective (fun v ↦ (row v, col v))
  /-- Underlying coordinate-aligned Cartesian grid block. -/
  block : AlignedCartesianBlock G row col
  /-- Every vertex of `G` belongs to the Cartesian block. -/
  verts_eq_univ : ∀ v : V, v ∈ block.verts
  /-- Every arc of `G` belongs to the row or column arc set of the block. -/
  arcs_covered : ∀ u v l, G.Adj u v l → l ∈ block.rowLabels ∪ block.colLabels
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

lemma matrixSlice_const {V : Type u} {K : Type u₁} (coord : V → K) (ks : List K) :
    ∀ s ∈ ks.map (matrixRow coord), ∃ k : K, ∀ v ∈ s, coord v = k := by
  intro s hs
  rw [List.mem_map] at hs
  obtain ⟨k, _, rfl⟩ := hs
  exact ⟨k, fun _ hv ↦ hv⟩

lemma matrixSlice_overlap {V : Type u} {K : Type u₁} (coord : V → K) (ks : List K)
    (hcover : ∀ v : V, coord v ∈ ks) {u v : V} (heq : coord u = coord v) :
    OverlapRel (ks.map (matrixRow coord)) u v :=
  EqvGen.rel u v ⟨matrixRow coord (coord u),
    List.mem_map.mpr ⟨coord u, hcover u, rfl⟩, rfl, heq.symm⟩

/-- Construct a `CartesianMatrixGraph` directly from explicit lists of row and column indices
covering all vertices of `G`, using full rows `R_i` and columns `C_j` as the contracted
slices. -/
@[expose] def CartesianMatrixGraph.ofLists {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (row : V → I) (col : V → J) (hinj : Injective (fun v ↦ (row v, col v)))
    (block : AlignedCartesianBlock G row col)
    (hverts : ∀ v : V, v ∈ block.verts)
    (harcs : ∀ u v l, G.Adj u v l → l ∈ block.rowLabels ∪ block.colLabels)
    (is : List I) (js : List J)
    (his : ∀ v : V, row v ∈ is) (hjs : ∀ v : V, col v ∈ js) :
    CartesianMatrixGraph (I := I) (J := J) G where
  row := row
  col := col
  coord_inj := hinj
  block := block
  verts_eq_univ := hverts
  arcs_covered := harcs
  rowSlices := is.map (matrixRow row)
  colSlices := js.map (matrixCol col)
  rowSlices_const := matrixSlice_const row is
  colSlices_const := matrixSlice_const col js
  rowSlices_overlap _ _ heq := matrixSlice_overlap row is his heq
  colSlices_overlap _ _ heq := matrixSlice_overlap col js hjs heq

/-- Matrix coordinate image `(row v, col v)` in `(range M.row) × (range M.col)`. -/
@[expose] def CartesianMatrixGraph.coordPair {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (M : CartesianMatrixGraph (I := I) (J := J) G) (v : V) :
    Set.range M.row × Set.range M.col :=
  (⟨M.row v, v, rfl⟩, ⟨M.col v, v, rfl⟩)

end CartesianMatrixDefs

section CartesianTheorem

universe u u₁ u₂ v

private noncomputable def rowSeqIso {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Iso (G.contractSeq M.rowSlices) (coordQuotient G M.row) :=
  contractSeqIsoCoordQuotient G M.rowSlices M.row
    (overlapRel_iff_coord_eq M.row M.rowSlices_const M.rowSlices_overlap)

private noncomputable def colSeqIso {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Iso (G.contractSeq M.colSlices) (coordQuotient G M.col) :=
  contractSeqIsoCoordQuotient G M.colSlices M.col
    (overlapRel_iff_coord_eq M.col M.colSlices_const M.colSlices_overlap)

private lemma rowLabels_iff_sameRow {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G)
    {u v : V} {l : L} (huv : G.Adj u v l) :
    l ∈ M.block.rowLabels ↔ M.row u = M.row v := by
  constructor
  · intro hl
    exact ((M.block.label_mem_iff u v l).1 hl huv).2.2.2
  · intro hrow
    rcases M.arcs_covered u v l huv with hl | hl
    · exact hl
    · have hcol := ((M.block.label_mem_iff u v l).2 hl huv).2.2.2
      have heq := M.coord_inj (Prod.ext hrow hcol)
      exact False.elim (hacyc v (.single ⟨l, heq ▸ huv⟩))

private lemma colLabels_iff_sameCol {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G)
    {u v : V} {l : L} (huv : G.Adj u v l) :
    l ∈ M.block.colLabels ↔ M.col u = M.col v := by
  constructor
  · intro hl
    exact ((M.block.label_mem_iff u v l).2 hl huv).2.2.2
  · intro hcol
    rcases M.arcs_covered u v l huv with hl | hl
    · have hrow := ((M.block.label_mem_iff u v l).1 hl huv).2.2.2
      have heq := M.coord_inj (Prod.ext hrow hcol)
      exact False.elim (hacyc v (.single ⟨l, heq ▸ huv⟩))
    · exact hl

/-- Rows `R_x` and `R_y` induce isomorphic `LabelledDigraph`s `G[R_x] ≅ G[R_y]`. -/
noncomputable def CartesianMatrixGraph.row_induce_iso {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G)
    {x y : I} (hx : x ∈ M.block.rowIndices) (hy : y ∈ M.block.rowIndices) :
    Iso (G.induce (matrixRow M.row x)) (G.induce (matrixRow M.row y)) := by
  have heq : ∀ z : I, M.block.verts ∩ matrixRow M.row z = matrixRow M.row z := by
    intro z
    ext v
    simp [M.verts_eq_univ v]
  have hiso := M.block.rowIso M.coord_inj (fun u v l h ↦ rowLabels_iff_sameRow hacyc M h) hx hy
  rw [heq x, heq y] at hiso
  exact hiso

/-- Columns `C_x` and `C_y` induce isomorphic `LabelledDigraph`s `G[C_x] ≅ G[C_y]`. -/
noncomputable def CartesianMatrixGraph.col_induce_iso {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G)
    {x y : J} (hx : x ∈ M.block.colIndices) (hy : y ∈ M.block.colIndices) :
    Iso (G.induce (matrixCol M.col x)) (G.induce (matrixCol M.col y)) := by
  have heq : ∀ z : J, M.block.verts ∩ matrixCol M.col z = matrixCol M.col z := by
    intro z
    ext v
    simp [M.verts_eq_univ v]
  have hiso := M.block.colIso M.coord_inj (fun u v l h ↦ colLabels_iff_sameCol hacyc M h) hx hy
  rw [heq x, heq y] at hiso
  exact hiso

/-- A full-graph `CartesianMatrixGraph` has a maximal `AlignedCartesianBlock` in `G`. -/
lemma CartesianMatrixGraph.block_isMaximal {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    M.block.IsMaximal := by
  intro M' hV hA
  refine ⟨subset_antisymm (fun v _ ↦ M.verts_eq_univ v) hV,
    subset_antisymm (fun e he ↦ ⟨he.1, M.arcs_covered e.1 e.2.1 e.2.2 he.1⟩) hA⟩

/-- The row contraction quotient and column contraction quotient share no arc labels. -/
lemma CartesianMatrixGraph.quotient_labels_disjoint {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Disjoint (coordQuotient G M.row).labels (coordQuotient G M.col).labels := by
  rw [Set.disjoint_left]
  rintro l ⟨a, b, hne₁, u₁, v₁, hu₁, hv₁, h₁⟩ ⟨c, d, hne₂, u₂, v₂, hu₂, hv₂, h₂⟩
  have hr : M.row u₁ ≠ M.row v₁ := fun h ↦ hne₁ (Subtype.ext (hu₁.symm.trans (h.trans hv₁)))
  have hc : M.col u₂ ≠ M.col v₂ := fun h ↦ hne₂ (Subtype.ext (hu₂.symm.trans (h.trans hv₂)))
  have hl_col : l ∈ M.block.colLabels := by
    rcases M.arcs_covered u₁ v₁ l h₁ with hl | hl
    · exact absurd ((M.block.label_mem_iff u₁ v₁ l).1 hl h₁).2.2.2 hr
    · exact hl
  have hc_eq := ((M.block.label_mem_iff u₂ v₂ l).2 hl_col h₂).2.2.2
  exact hc hc_eq

/-- The row contraction sequence and column contraction sequence share no arc labels. -/
lemma CartesianMatrixGraph.seq_labels_disjoint {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Disjoint (G.contractSeq M.rowSlices).labels (G.contractSeq M.colSlices).labels := by
  rw [← (rowSeqIso M).labels_eq, ← (colSeqIso M).labels_eq]
  exact M.quotient_labels_disjoint

private lemma coordPair_bijective {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L}
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Bijective M.coordPair := by
  refine ⟨fun u v heq ↦ M.coord_inj (Prod.ext (congrArg Subtype.val (congrArg Prod.fst heq))
    (congrArg Subtype.val (congrArg Prod.snd heq))), ?_⟩
  rintro ⟨⟨i, u, rfl⟩, ⟨j, w, rfl⟩⟩
  obtain ⟨v, hvr, hvc⟩ := M.block.realizes (M.row u) (M.verts_eq_univ u).1
    (M.col w) (M.verts_eq_univ w).2
  exact ⟨v, Prod.ext (Subtype.ext hvr) (Subtype.ext hvc)⟩

private lemma cartesian_adj_iff_prod {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G) (u v : V) (l : L) :
    (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).Adj
        (M.coordPair u) (M.coordPair v) l ↔ G.Adj u v l := by
  simp only [cartesianProd_adj, CartesianMatrixGraph.coordPair, coordQuotient_adj]
  constructor
  · rintro (⟨⟨hne, x, y, hx, hy, hxy⟩, hcol⟩ | ⟨hrow, ⟨hne, x, y, hx, hy, hxy⟩⟩)
    · have hr : M.row x ≠ M.row y := by
        intro h
        exact hne (Subtype.ext (hx.symm.trans (h.trans hy)))
      have hl : l ∈ M.block.colLabels := by
        rcases M.arcs_covered x y l hxy with h | h
        · exact absurd ((M.block.label_mem_iff x y l).1 h hxy).2.2.2 hr
        · exact h
      have hmx := (M.block.label_mem_iff x y l).2 hl hxy
      have hcol_uv : M.col v = M.col u := (congrArg Subtype.val hcol).symm
      exact (M.block.col_aligned u v x y l hl (M.verts_eq_univ u).2 hcol_uv
        hmx.2.2.1 hmx.2.2.2.symm hx.symm hy.symm).mpr hxy
    · have hc : M.col x ≠ M.col y := by
        intro h
        exact hne (Subtype.ext (hx.symm.trans (h.trans hy)))
      have hl : l ∈ M.block.rowLabels := by
        rcases M.arcs_covered x y l hxy with h | h
        · exact h
        · exact absurd ((M.block.label_mem_iff x y l).2 h hxy).2.2.2 hc
      have hmx := (M.block.label_mem_iff x y l).1 hl hxy
      have hrow_uv : M.row v = M.row u := (congrArg Subtype.val hrow).symm
      exact (M.block.row_aligned u v x y l hl (M.verts_eq_univ u).1 hrow_uv
        hmx.1 hmx.2.2.2.symm hx.symm hy.symm).mpr hxy
  · intro huv
    rcases M.arcs_covered u v l huv with hl | hl
    · have hr := ((M.block.label_mem_iff u v l).1 hl huv).2.2.2
      have hne : (⟨M.col u, u, rfl⟩ : Set.range M.col) ≠ ⟨M.col v, v, rfl⟩ := by
        intro heq
        have hc := congrArg Subtype.val heq
        have heq_uv := M.coord_inj (Prod.ext hr hc)
        exact hacyc v (.single ⟨l, heq_uv ▸ huv⟩)
      exact Or.inr ⟨Subtype.ext hr, hne, u, v, rfl, rfl, huv⟩
    · have hc := ((M.block.label_mem_iff u v l).2 hl huv).2.2.2
      have hne : (⟨M.row u, u, rfl⟩ : Set.range M.row) ≠ ⟨M.row v, v, rfl⟩ := by
        intro heq
        have hr := congrArg Subtype.val heq
        have heq_uv := M.coord_inj (Prod.ext hr hc)
        exact hacyc v (.single ⟨l, heq_uv ▸ huv⟩)
      exact Or.inl ⟨⟨hne, u, v, rfl, rfl, huv⟩, Subtype.ext hc⟩

/-- Cartesian product form of the Cartesian matrix decomposition: for an acyclic
`CartesianMatrixGraph`, `G ≅ (G.contractSeq rowSlices) □ (G.contractSeq colSlices)`. -/
noncomputable def theorem_6_cartesianProd {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Iso G (cartesianProd (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) :=
  let hiso_q : Iso G (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)) :=
    { toEquiv := Equiv.ofBijective M.coordPair (coordPair_bijective M)
      map_adj_iff := fun u v l ↦ by
        simpa using cartesian_adj_iff_prod hacyc M u v l }
  hiso_q.trans (cartesianProdCongr (rowSeqIso M) (colSeqIso M)).symm

/-- In-degree-only VRSP form of the Cartesian matrix decomposition:
`G ≅ (G.contractSeq rowSlices) \boxbackslash_{in} (G.contractSeq colSlices)` for acyclic `G`. -/
noncomputable def theorem_6_vrspIn {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Iso G (vrspIn (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) :=
  (theorem_6_cartesianProd hacyc M).trans (vrspIn_of_disjoint_iso M.seq_labels_disjoint).symm

/-- Full VRSP form of the Cartesian matrix decomposition:
`G ≅ (G.contractSeq rowSlices) \boxbackslash (G.contractSeq colSlices)` for acyclic `G`. -/
noncomputable def theorem_6_vrsp {V : Type u} {I : Type u₁} {J : Type u₂}
    {L : Type v} {G : LabelledDigraph V L} (hacyc : G.IsAcyclic)
    (M : CartesianMatrixGraph (I := I) (J := J) G) :
    Iso G (vrsp (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) :=
  (theorem_6_cartesianProd hacyc M).trans (vrsp_of_disjoint_iso M.seq_labels_disjoint).symm

end CartesianTheorem

section NFoldCartesianDecomposition

universe u₁ u₂ v

private lemma cartesianProd_labels_subset {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (H : LabelledDigraph V₁ L) (K : LabelledDigraph V₂ L) :
    (cartesianProd H K).labels ⊆ H.labels ∪ K.labels := by
  rintro l ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · exact Or.inl ⟨_, _, h1⟩
  · exact Or.inr ⟨_, _, h2⟩

private lemma cartesianProdList_labels_subset {L : Type v} :
    ∀ (n : ℕ) (Gs : Fin n → Σ V : Type u₁, LabelledDigraph V L),
      (cartesianProdList n Gs).2.labels ⊆ ⋃ i : Fin n, (Gs i).2.labels
  | 0, _, _, ⟨_, _, h⟩ => False.elim h
  | 1, Gs, l, hl => Set.mem_iUnion.mpr ⟨0, hl⟩
  | n + 2, Gs, l, hl => by
    have hsub := cartesianProd_labels_subset _ _ hl
    rcases hsub with htail | hlast
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
        (cartesianProdList_labels_subset (n + 1) (fun i ↦ Gs i.castSucc) htail)
      exact Set.mem_iUnion.mpr ⟨Fin.castSucc i, hi⟩
    · exact Set.mem_iUnion.mpr ⟨Fin.last (n + 1), hlast⟩

/-- An `n`-fold iterated VRSP of label-disjoint `LabelledDigraph`s is isomorphic to their `n`-fold
Cartesian product (Section 5, line 2529). -/
noncomputable def vrspList_iso_cartesianProdList {L : Type v} :
    ∀ (n : ℕ) (Gs : Fin n → Σ V : Type u₁, LabelledDigraph V L),
      Pairwise (Disjoint on fun i ↦ (Gs i).2.labels) →
      Iso (vrspList n Gs).2 (cartesianProdList n Gs).2
  | 0, _, _ => Iso.refl _
  | 1, _, _ => Iso.refl _
  | n + 2, Gs, hdisj => by
    let Gs' : Fin (n + 1) → Σ V : Type u₁, LabelledDigraph V L := fun i ↦ Gs i.castSucc
    have hdisj' : Pairwise (Disjoint on fun i ↦ (Gs' i).2.labels) :=
      fun i j hij ↦ hdisj (Fin.castSucc_injective (n + 1) |>.ne hij)
    have ih := vrspList_iso_cartesianProdList (n + 1) Gs' hdisj'
    have hdisj_last : Disjoint (vrspList (n + 1) Gs').2.labels
        (Gs (Fin.last (n + 1))).2.labels := by
      rw [← ih.labels_eq, Set.disjoint_left]
      intro l hl₁ hl₂
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cartesianProdList_labels_subset (n + 1) Gs' hl₁)
      exact (hdisj (Fin.castSucc_lt_last i).ne).le_bot ⟨hi, hl₂⟩
    exact (vrsp_of_disjoint_iso hdisj_last).trans (cartesianProdCongr ih (Iso.refl _))

/-- Row-quotient recovery for a Cartesian product of acyclic graphs:
`coordQuotient (H □ K) Prod.fst ≅ H` whenever `V₂` is nonempty. -/
noncomputable def cartesianProd_rowQuotient_iso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (H : LabelledDigraph V₁ L) (K : LabelledDigraph V₂ L)
    (hH : H.IsAcyclic) [Nonempty V₂] :
    Iso (coordQuotient (cartesianProd H K) Prod.fst) H where
  toEquiv :=
    { toFun := fun a ↦ a.1
      invFun := fun u ↦ ⟨u, Set.mem_range.mpr ⟨(u, Classical.arbitrary V₂), rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  map_adj_iff a b l := by
    change H.Adj a.1 b.1 l ↔ (coordQuotient (cartesianProd H K) Prod.fst).Adj a b l
    constructor
    · intro h
      have hne : a ≠ b := by
        intro heq
        have heq1 : a.1 = b.1 := congrArg Subtype.val heq
        exact hH b.1 (.single ⟨l, heq1 ▸ h⟩)
      exact ⟨hne, (a.1, Classical.arbitrary V₂), (b.1, Classical.arbitrary V₂), rfl, rfl,
        Or.inl ⟨h, rfl⟩⟩
    · intro hadj
      obtain ⟨hne, ⟨u₁, u₂⟩, ⟨v₁, v₂⟩, hu, hv, huv⟩ := hadj
      have hne1 : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hu : u₁ = a.1) ▸ (hv : v₁ = b.1) ▸ h1
      · exact False.elim (hne1 ((hu : u₁ = a.1) ▸ (hv : v₁ = b.1) ▸ h1))

/-- Column-quotient recovery for a Cartesian product of acyclic graphs:
`coordQuotient (H □ K) Prod.snd ≅ K` whenever `V₁` is nonempty. -/
noncomputable def cartesianProd_colQuotient_iso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (H : LabelledDigraph V₁ L) (K : LabelledDigraph V₂ L)
    (hK : K.IsAcyclic) [Nonempty V₁] :
    Iso (coordQuotient (cartesianProd H K) Prod.snd) K where
  toEquiv :=
    { toFun := fun a ↦ a.1
      invFun := fun v ↦ ⟨v, Set.mem_range.mpr ⟨(Classical.arbitrary V₁, v), rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  map_adj_iff a b l := by
    change K.Adj a.1 b.1 l ↔ (coordQuotient (cartesianProd H K) Prod.snd).Adj a b l
    constructor
    · intro h
      have hne : a ≠ b := by
        intro heq
        have heq1 : a.1 = b.1 := congrArg Subtype.val heq
        exact hK b.1 (.single ⟨l, heq1 ▸ h⟩)
      exact ⟨hne, (Classical.arbitrary V₁, a.1), (Classical.arbitrary V₁, b.1), rfl, rfl,
        Or.inr ⟨rfl, h⟩⟩
    · intro hadj
      obtain ⟨hne, ⟨u₁, u₂⟩, ⟨v₁, v₂⟩, hu, hv, huv⟩ := hadj
      have hne1 : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
      rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact False.elim (hne1 ((hu : u₂ = a.1) ▸ (hv : v₂ = b.1) ▸ h2))
      · exact (hu : u₂ = a.1) ▸ (hv : v₂ = b.1) ▸ h2

/-- Every finite Cartesian product `H □ K` of nonempty acyclic label-disjoint graphs is a
`CartesianMatrixGraph` recovering `H` and `K` via row and column contractions. -/
noncomputable def cartesianProd_cartesianMatrixGraph {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (H : LabelledDigraph V₁ L) (K : LabelledDigraph V₂ L)
    [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    (hdisj : Disjoint H.labels K.labels) :
    CartesianMatrixGraph (I := V₁) (J := V₂) (cartesianProd H K) := by
  classical
  let : Fintype V₁ := Fintype.ofFinite V₁
  let : Fintype V₂ := Fintype.ofFinite V₂
  let block : AlignedCartesianBlock (cartesianProd H K) Prod.fst Prod.snd :=
    { rowIndices := Set.univ
      colIndices := Set.univ
      rowIndices_nonempty := Set.univ_nonempty
      colIndices_nonempty := Set.univ_nonempty
      realizes := fun i _ j _ ↦ ⟨(i, j), rfl, rfl⟩
      rowLabels := K.labels
      colLabels := H.labels
      labels_disjoint := hdisj.symm
      label_mem_iff := fun u v l ↦ by
        refine ⟨fun hl huv ↦ ?_, fun hl huv ↦ ?_⟩
        · rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim (hdisj.le_bot ⟨⟨_, _, h1⟩, hl⟩)
          · exact ⟨trivial, trivial, trivial, h1⟩
        · rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact ⟨trivial, trivial, trivial, h2⟩
          · exact False.elim (hdisj.le_bot ⟨hl, ⟨_, _, h2⟩⟩)
      row_aligned := fun u₁ v₁ u₂ v₂ l hl _ hr1 _ hr2 hc1 hc2 ↦ by
        simp only [cartesianProd_adj, hr1, hr2, hc1, hc2]
        constructor <;>
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact False.elim (hdisj.le_bot ⟨⟨_, _, h1⟩, hl⟩)
            · exact Or.inr ⟨trivial, h2⟩
      col_aligned := fun u₁ v₁ u₂ v₂ l hl _ hc1 _ hc2 hr1 hr2 ↦ by
        simp only [cartesianProd_adj, hc1, hc2, hr1, hr2]
        constructor <;>
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact Or.inl ⟨h1, trivial⟩
            · exact False.elim (hdisj.le_bot ⟨hl, ⟨_, _, h2⟩⟩) }
  exact CartesianMatrixGraph.ofLists Prod.fst Prod.snd
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ h) block (fun _ ↦ ⟨trivial, trivial⟩)
    (fun _ _ _ huv ↦ by
      rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inr ⟨_, _, h1⟩
      · exact Or.inl ⟨_, _, h2⟩)
    Finset.univ.toList Finset.univ.toList
    (fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _))
    (fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _))

end NFoldCartesianDecomposition

end Papers.arxiv_2105_10828
