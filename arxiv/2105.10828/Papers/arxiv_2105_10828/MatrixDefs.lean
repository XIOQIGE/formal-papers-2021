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

public import Papers.arxiv_2105_10828.DecompositionCore

/-!
# Matrix Graphs, Grids, Row/Column Contractions, and Subgraph Classes

This module formalizes the Section 5 matrix-graph framework of `arXiv:2105.10828`:
- matrix coordinate projections `(row, col) : V → I × J` with `Injective (fun v ↦ (row v, col v))`,
  rows `R_i`, columns `C_j`, and rectangular vertex grids `IsGrid` with `|X| = |I_X| · |J_X|`;
- slice intersection hypergraph connectivity `SliceIntersectionConnected` (the repaired formulation
  of Requirements 4 and 6 of Section 5) and the canonical isomorphism between iterated
  row/column slice contractions `G.contractSeq slices` and `coordQuotient G coord`;
- coordinate-aligned Cartesian matrix blocks (`AlignedCartesianBlock`), isolation/maximality
  predicates, and coordinate-aligned row/column slice isomorphisms.

## Main declarations

- `matrixRow`, `matrixCol`, `IsGrid`, `isGrid_ncard_eq`, `IsGrid.inter`, `gridRowSlice`,
  `gridColSlice`
- `SliceIntersectionConnected`, `SliceIntersectionConnected.overlapRel`, `overlapRel_iff_coord_eq`,
  `contractSeqIsoCoordQuotient`
- `AlignedCartesianBlock`, `AlignedCartesianBlock.verts`, `AlignedCartesianBlock.arcs`,
  `AlignedCartesianBlock.isGrid`, `AlignedCartesianBlock.IsIsolated`,
  `AlignedCartesianBlock.IsMaximal`, `AlignedCartesianBlock.rowIso`, `AlignedCartesianBlock.colIso`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{sec:decomp}`,
  lines 1712–1744, 2142–2154, 2501–2530).

## Formalization Notes

See `README.md#formalization-notes` for Requirements 4 and 6 (partitioning slices vs vertex subsets)
and the
unaligned isomorphism `G[R_x] ≅ G[R_y]` vs coordinate-aligned row/column isomorphism.
-/

@[expose] public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section MatrixGrids

universe u u₁ u₂ v

/-- Row `R_i = {v | row v = i}` in a matrix graph. -/
def matrixRow {V : Type u} {I : Type u₁} (row : V → I) (i : I) : Set V :=
  {v | row v = i}

/-- Column `C_j = {v | col v = j}` in a matrix graph. -/
def matrixCol {V : Type u} {J : Type u₂} (col : V → J) (j : J) : Set V :=
  {v | col v = j}

@[simp, grind =]
lemma mem_matrixRow {V : Type u} {I : Type u₁} (row : V → I) (i : I) (v : V) :
    v ∈ matrixRow row i ↔ row v = i := Iff.rfl

@[simp, grind =]
lemma mem_matrixCol {V : Type u} {J : Type u₂} (col : V → J) (j : J) (v : V) :
    v ∈ matrixCol col j ↔ col v = j := Iff.rfl

/-- A vertex subset `X ⊆ V` is a rectangular grid on index sets `I_X ⊆ I`, `J_X ⊆ J` if both
`I_X` and `J_X` are nonempty, every `(i, j) ∈ I_X × J_X` is realized by a vertex, and
`X = {v | row v ∈ I_X ∧ col v ∈ J_X}` (Section 5, lines 1716–1718). -/
def IsGrid {V : Type u} {I : Type u₁} {J : Type u₂}
    (row : V → I) (col : V → J) (X : Set V) : Prop :=
  ∃ (I_X : Set I) (J_X : Set J), I_X.Nonempty ∧ J_X.Nonempty ∧
    (∀ i ∈ I_X, ∀ j ∈ J_X, ∃ v : V, row v = i ∧ col v = j) ∧
    X = {v | row v ∈ I_X ∧ col v ∈ J_X}

/-- Cardinality of a grid `X` on finite `V` equals `|I_X| * |J_X|`. -/
lemma isGrid_ncard_eq {V : Type u} {I : Type u₁} {J : Type u₂} [Finite V]
    {row : V → I} {col : V → J} (hinj : Injective (fun v ↦ (row v, col v)))
    {X : Set V} {I_X : Set I} {J_X : Set J}
    (hreal : ∀ i ∈ I_X, ∀ j ∈ J_X, ∃ v : V, row v = i ∧ col v = j)
    (hX : X = {v | row v ∈ I_X ∧ col v ∈ J_X}) :
    X.ncard = I_X.ncard * J_X.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : V → I × J := fun v ↦ (row v, col v)
  have himg : f '' X = I_X ×ˢ J_X := by
    ext ⟨i, j⟩
    simp only [Set.mem_image, hX, Set.mem_ofPred_eq, Set.mem_prod, f]
    constructor
    · rintro ⟨v, ⟨hi, hj⟩, heq⟩
      cases heq
      exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      obtain ⟨v, hvi, hvj⟩ := hreal i hi j hj
      exact ⟨v, ⟨hvi ▸ hi, hvj ▸ hj⟩, Prod.ext hvi hvj⟩
  have hcard_eq : X.ncard = (f '' X).ncard := (Set.ncard_image_of_injective X hinj).symm
  have hprod_fin : (I_X ×ˢ J_X).Finite := by
    rw [← himg]
    exact (Set.toFinite X).image f
  by_cases hI : I_X.Nonempty
  · by_cases hJ : J_X.Nonempty
    · have : I_X.Finite := by
        obtain ⟨j₀, hj₀⟩ := hJ
        exact (hprod_fin.image Prod.fst).subset fun i hi ↦ ⟨(i, j₀), ⟨hi, hj₀⟩, rfl⟩
      have : J_X.Finite := by
        obtain ⟨i₀, hi₀⟩ := hI
        exact (hprod_fin.image Prod.snd).subset fun j hj ↦ ⟨(i₀, j), ⟨hi₀, hj⟩, rfl⟩
      rw [hcard_eq, himg, Set.ncard_prod]
    · rw [Set.not_nonempty_iff_eq_empty] at hJ
      subst hJ
      simp [hX]
  · rw [Set.not_nonempty_iff_eq_empty] at hI
    subst hI
    simp [hX]

/-- A nonempty intersection of two grids is automatically a grid. -/
lemma IsGrid.inter {V : Type u} {I : Type u₁} {J : Type u₂}
    {row : V → I} {col : V → J} {X Y : Set V}
    (hX : IsGrid row col X) (hY : IsGrid row col Y) (hne : (X ∩ Y).Nonempty) :
    IsGrid row col (X ∩ Y) := by
  rcases hX with ⟨I₁, J₁, -, -, hreal₁, rfl⟩
  rcases hY with ⟨I₂, J₂, -, -, -, rfl⟩
  obtain ⟨v₀, hv₁, hv₂⟩ := hne
  refine ⟨I₁ ∩ I₂, J₁ ∩ J₂, ⟨row v₀, hv₁.1, hv₂.1⟩, ⟨col v₀, hv₁.2, hv₂.2⟩,
    fun i hi j hj ↦ hreal₁ i hi.1 j hj.1, ?_⟩
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Row slice `X'_i = {v ∈ X | row v = i}` of a grid `X`. -/
def gridRowSlice {V : Type u} {I : Type u₁} (row : V → I) (X : Set V) (i : I) : Set V :=
  X ∩ matrixRow row i

/-- Column slice `X''_j = {v ∈ X | col v = j}` of a grid `X`. -/
def gridColSlice {V : Type u} {J : Type u₂} (col : V → J) (X : Set V) (j : J) : Set V :=
  X ∩ matrixCol col j

@[simp, grind =]
lemma mem_gridRowSlice {V : Type u} {I : Type u₁} (row : V → I) (X : Set V) (i : I) (v : V) :
    v ∈ gridRowSlice row X i ↔ v ∈ X ∧ row v = i := Iff.rfl

@[simp, grind =]
lemma mem_gridColSlice {V : Type u} {J : Type u₂} (col : V → J) (X : Set V) (j : J) (v : V) :
    v ∈ gridColSlice col X j ↔ v ∈ X ∧ col v = j := Iff.rfl

end MatrixGrids

section HypergraphContraction

universe u u₁ v

/-- Repaired slice-intersection connectivity condition (Requirements 4 and 6 of Section 5,
lines 1733, 1735, 2145, 2150): for every bipartition of the collection of slices `slices`
into two nonempty subcollections `A₁, A₂`, some slice in `A₁` meets some slice in `A₂`. -/
def SliceIntersectionConnected {V : Type u} (slices : List (Set V)) : Prop :=
  ∀ A₁ A₂ : Set (Set V),
    (∀ s ∈ slices, s ∈ A₁ ∨ s ∈ A₂) →
    (∃ s ∈ slices, s ∈ A₁) →
    (∃ s ∈ slices, s ∈ A₂) →
    ∃ s₁ ∈ slices, ∃ s₂ ∈ slices, s₁ ∈ A₁ ∧ s₂ ∈ A₂ ∧ (s₁ ∩ s₂).Nonempty

/-- Slice-intersection connectivity ensures every pair of vertices covered by `slices` is
related by `OverlapRel slices`. -/
lemma SliceIntersectionConnected.overlapRel {V : Type u} {slices : List (Set V)}
    (hconn : SliceIntersectionConnected slices) {u v : V}
    (hu : ∃ s ∈ slices, u ∈ s) (hv : ∃ s ∈ slices, v ∈ s) :
    OverlapRel slices u v := by
  obtain ⟨s₀, hs₀, hus₀⟩ := hu
  obtain ⟨s₁, hs₁, hvs₁⟩ := hv
  let A₁ : Set (Set V) := {s | ∀ x ∈ s, OverlapRel slices u x}
  let A₂ : Set (Set V) := {s | ¬ ∀ x ∈ s, OverlapRel slices u x}
  have hs₀_A₁ : s₀ ∈ A₁ := fun x hx ↦ EqvGen.rel u x ⟨s₀, hs₀, hus₀, hx⟩
  by_cases hs₁_A₁ : s₁ ∈ A₁
  · exact hs₁_A₁ v hvs₁
  · exfalso
    have hsplit : ∀ s ∈ slices, s ∈ A₁ ∨ s ∈ A₂ := fun s _ ↦ em _
    obtain ⟨t₁, ht₁, t₂, ht₂, ht₁_A₁, ht₂_A₂, z, hz₁, hz₂⟩ :=
      hconn A₁ A₂ hsplit ⟨s₀, hs₀, hs₀_A₁⟩ ⟨s₁, hs₁, hs₁_A₁⟩
    apply ht₂_A₂
    intro x hx
    exact EqvGen.trans u z x (ht₁_A₁ z hz₁) (EqvGen.rel z x ⟨t₂, ht₂, hz₂, hx⟩)

/-- Fiber-restricted slice-intersection connectivity (without `Decidable` filtering). -/
def SliceFiberConnected {V : Type u} {K : Type u₁} (slices : List (Set V))
    (coord : V → K) (k : K) : Prop :=
  ∀ A₁ A₂ : Set (Set V),
    (∀ s ∈ slices, (∀ v ∈ s, coord v = k) → s ∈ A₁ ∨ s ∈ A₂) →
    (∃ s ∈ slices, (∀ v ∈ s, coord v = k) ∧ s ∈ A₁) →
    (∃ s ∈ slices, (∀ v ∈ s, coord v = k) ∧ s ∈ A₂) →
    ∃ s₁ ∈ slices, ∃ s₂ ∈ slices,
      (∀ v ∈ s₁, coord v = k) ∧ (∀ v ∈ s₂, coord v = k) ∧
      s₁ ∈ A₁ ∧ s₂ ∈ A₂ ∧ (s₁ ∩ s₂).Nonempty

lemma SliceFiberConnected.overlapRel {V : Type u} {K : Type u₁} {slices : List (Set V)}
    {coord : V → K} {k : K} (hconn : SliceFiberConnected slices coord k)
    {u v : V}
    (hu : ∃ s ∈ slices, (∀ w ∈ s, coord w = k) ∧ u ∈ s)
    (hv : ∃ s ∈ slices, (∀ w ∈ s, coord w = k) ∧ v ∈ s) :
    OverlapRel slices u v := by
  obtain ⟨s₀, hs₀, hk₀, hus₀⟩ := hu
  obtain ⟨s₁, hs₁, hk₁, hvs₁⟩ := hv
  let A₁ : Set (Set V) := {s | ∀ x ∈ s, OverlapRel slices u x}
  let A₂ : Set (Set V) := {s | ¬ ∀ x ∈ s, OverlapRel slices u x}
  have hs₀_A₁ : s₀ ∈ A₁ := fun x hx ↦ EqvGen.rel u x ⟨s₀, hs₀, hus₀, hx⟩
  by_cases hs₁_A₁ : s₁ ∈ A₁
  · exact hs₁_A₁ v hvs₁
  · exfalso
    have hsplit : ∀ s ∈ slices, (∀ w ∈ s, coord w = k) → s ∈ A₁ ∨ s ∈ A₂ :=
      fun s _ _ ↦ em _
    obtain ⟨t₁, ht₁, t₂, ht₂, -, -, ht₁_A₁, ht₂_A₂, z, hz₁, hz₂⟩ :=
      hconn A₁ A₂ hsplit ⟨s₀, hs₀, hk₀, hs₀_A₁⟩ ⟨s₁, hs₁, hk₁, hs₁_A₁⟩
    apply ht₂_A₂
    intro x hx
    exact EqvGen.trans u z x (ht₁_A₁ z hz₁) (EqvGen.rel z x ⟨t₂, ht₂, hz₂, hx⟩)

/-- If every slice in `slices` is constant on `coord : V → K`, `slices` covers `V`, and every
coordinate fiber of `slices` is pairwise `OverlapRel`-connected, then `OverlapRel slices u v ↔
coord u = coord v`. -/
lemma overlapRel_iff_coord_eq {V : Type u} {K : Type u₁} {slices : List (Set V)}
    (coord : V → K)
    (hconst : ∀ s ∈ slices, ∃ k : K, ∀ v ∈ s, coord v = k)
    (hrel : ∀ u v : V, coord u = coord v → OverlapRel slices u v) (u v : V) :
    OverlapRel slices u v ↔ coord u = coord v := by
  constructor
  · intro h
    induction h with
    | rel a b hr =>
      obtain ⟨s, hs, ha, hb⟩ := hr
      obtain ⟨k, hk⟩ := hconst s hs
      exact (hk a ha).trans (hk b hb).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · exact hrel u v

/-- Canonical isomorphism `G.contractSeq slices ≅ coordQuotient G coord` when `OverlapRel slices`
coincides with the kernel of `coord : V → K`. -/
noncomputable def contractSeqIsoCoordQuotient {V : Type u} {K : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (slices : List (Set V)) (coord : V → K)
    (hiff : ∀ u v : V, OverlapRel slices u v ↔ coord u = coord v) :
    Iso (G.contractSeq slices) (coordQuotient G coord) := by
  classical
  let f : Quotient (overlapSetoid slices) → Set.range coord :=
    Quotient.lift (fun v ↦ ⟨coord v, v, rfl⟩) fun u v h ↦
      Subtype.ext ((hiff u v).mp h)
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨u, rfl⟩ := Quotient.exists_rep a
      obtain ⟨v, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((hiff u v).mpr (congrArg Subtype.val hab))
    · rintro ⟨k, v, rfl⟩
      exact ⟨Quotient.mk _ v, rfl⟩
  exact
    { toEquiv := Equiv.ofBijective f hf_bij
      map_adj_iff := fun a b l ↦ by
        obtain ⟨u, rfl⟩ := Quotient.exists_rep a
        obtain ⟨v, rfl⟩ := Quotient.exists_rep b
        simp only [Equiv.ofBijective_apply, coordQuotient_adj, LabelledDigraph.contractSeq_adj]
        constructor
        · rintro ⟨hne, x, y, hx, hy, hxy⟩
          refine ⟨fun heq ↦ hne (congrArg f heq), x, y, ?_, ?_, hxy⟩
          · exact Quotient.sound ((hiff x u).mpr hx)
          · exact Quotient.sound ((hiff y v).mpr hy)
        · rintro ⟨hne, x, y, hx, hy, hxy⟩
          refine ⟨fun heq ↦ hne (Quotient.sound ((hiff u v).mpr (congrArg Subtype.val heq))),
            x, y, congrArg (fun q ↦ (f q).1) hx, congrArg (fun q ↦ (f q).1) hy, hxy⟩ }

@[simp]
lemma contractSeqIsoCoordQuotient_apply {V : Type u} {K : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (slices : List (Set V)) (coord : V → K)
    (hiff : ∀ u v : V, OverlapRel slices u v ↔ coord u = coord v) (v : V) :
    (contractSeqIsoCoordQuotient G slices coord hiff).toEquiv
        (Quotient.mk (overlapSetoid slices) v) = ⟨coord v, v, rfl⟩ :=
  rfl

end HypergraphContraction

section SubgraphClasses

universe u u₁ u₂ v

/-- Coordinate-aligned Cartesian matrix structure on a vertex subset `M ⊆ V` (Theorem 4 and
Theorem 5): `M` is a nonempty rectangular grid `I_M × J_M`, its internal arcs are either
horizontal (same row) or vertical (same column), row labels and column labels are disjoint,
internal row graphs are isomorphic via matching column indices, and internal column graphs are
isomorphic via matching row indices. -/
structure AlignedCartesianBlock {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    (G : LabelledDigraph V L) (row : V → I) (col : V → J) where
  /-- Row index set `I_M`. -/
  rowIndices : Set I
  /-- Column index set `J_M`. -/
  colIndices : Set J
  /-- Nonemptiness of `I_M`. -/
  rowIndices_nonempty : rowIndices.Nonempty
  /-- Nonemptiness of `J_M`. -/
  colIndices_nonempty : colIndices.Nonempty
  /-- Every `(i, j) ∈ I_M × J_M` corresponds to a vertex of `G`. -/
  realizes : ∀ i ∈ rowIndices, ∀ j ∈ colIndices, ∃ v : V, row v = i ∧ col v = j
  /-- Horizontal (row-internal) arc labels of the block. -/
  rowLabels : Set L
  /-- Vertical (column-internal) arc labels of the block. -/
  colLabels : Set L
  /-- Row and column labels of the block are disjoint. -/
  labels_disjoint : Disjoint rowLabels colLabels
  /-- Every block label stays within the block and is either horizontal or vertical. -/
  label_mem_iff : ∀ u v l,
    (l ∈ rowLabels → (G.Adj u v l →
      row u ∈ rowIndices ∧ col u ∈ colIndices ∧ col v ∈ colIndices ∧ row u = row v)) ∧
    (l ∈ colLabels → (G.Adj u v l →
      row u ∈ rowIndices ∧ row v ∈ rowIndices ∧ col u ∈ colIndices ∧ col u = col v))
  /-- Coordinate-aligned row isomorphism: horizontal adjacency depends only on column indices. -/
  row_aligned : ∀ u₁ v₁ u₂ v₂ l, l ∈ rowLabels →
    row u₁ ∈ rowIndices → row v₁ = row u₁ →
    row u₂ ∈ rowIndices → row v₂ = row u₂ →
    col u₁ = col u₂ → col v₁ = col v₂ →
    (G.Adj u₁ v₁ l ↔ G.Adj u₂ v₂ l)
  /-- Coordinate-aligned column isomorphism: vertical adjacency depends only on row indices. -/
  col_aligned : ∀ u₁ v₁ u₂ v₂ l, l ∈ colLabels →
    col u₁ ∈ colIndices → col v₁ = col u₁ →
    col u₂ ∈ colIndices → col v₂ = col u₂ →
    row u₁ = row u₂ → row v₁ = row v₂ →
    (G.Adj u₁ v₁ l ↔ G.Adj u₂ v₂ l)

/-- Vertex set `V(M)` of an `AlignedCartesianBlock`. -/
def AlignedCartesianBlock.verts {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    {G : LabelledDigraph V L} {row : V → I} {col : V → J}
    (M : AlignedCartesianBlock G row col) : Set V :=
  {v | row v ∈ M.rowIndices ∧ col v ∈ M.colIndices}

/-- Arc set `A(M)` of an `AlignedCartesianBlock`. -/
def AlignedCartesianBlock.arcs {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    {G : LabelledDigraph V L} {row : V → I} {col : V → J}
    (M : AlignedCartesianBlock G row col) : Set (V × V × L) :=
  {e | G.Adj e.1 e.2.1 e.2.2 ∧ e.2.2 ∈ M.rowLabels ∪ M.colLabels}

/-- `M.verts` is a rectangular grid. -/
lemma AlignedCartesianBlock.isGrid {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    {G : LabelledDigraph V L} {row : V → I} {col : V → J}
    (M : AlignedCartesianBlock G row col) : IsGrid row col M.verts :=
  ⟨M.rowIndices, M.colIndices, M.rowIndices_nonempty, M.colIndices_nonempty, M.realizes, rfl⟩

/-- `M` is row-and-column isolated in `G` if no vertex outside `M.verts` shares a row or column
with `M`. -/
def AlignedCartesianBlock.IsIsolated {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    {G : LabelledDigraph V L} {row : V → I} {col : V → J}
    (M : AlignedCartesianBlock G row col) : Prop :=
  ∀ v : V, row v ∈ M.rowIndices ∨ col v ∈ M.colIndices → v ∈ M.verts

/-- Maximality of an `AlignedCartesianBlock` in `G`: no strictly larger aligned Cartesian block
contains `M`'s vertices and arcs. -/
def AlignedCartesianBlock.IsMaximal {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    {G : LabelledDigraph V L} {row : V → I} {col : V → J}
    (M : AlignedCartesianBlock G row col) : Prop :=
  ∀ M' : AlignedCartesianBlock G row col,
    M.verts ⊆ M'.verts → M.arcs ⊆ M'.arcs → M'.verts = M.verts ∧ M'.arcs = M.arcs

/-- Coordinate-aligned rows induce isomorphic `LabelledDigraph`s `G[R_x] ≅ G[R_y]` on a full
grid block. -/
noncomputable def AlignedCartesianBlock.rowIso {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    {G : LabelledDigraph V L} {row : V → I} {col : V → J}
    (hinj : Injective (fun v ↦ (row v, col v)))
    (M : AlignedCartesianBlock G row col)
    (hfull : ∀ u v l, G.Adj u v l → (l ∈ M.rowLabels ↔ row u = row v))
    {x y : I} (hx : x ∈ M.rowIndices) (hy : y ∈ M.rowIndices) :
    Iso (G.induce (M.verts ∩ matrixRow row x)) (G.induce (M.verts ∩ matrixRow row y)) := by
  classical
  let f : ↑(M.verts ∩ matrixRow row x) → ↑(M.verts ∩ matrixRow row y) := fun u ↦
    let h := M.realizes y hy (col u.1) u.2.1.2
    ⟨h.choose, ⟨h.choose_spec.1.symm ▸ hy, h.choose_spec.2.symm ▸ u.2.1.2⟩, h.choose_spec.1⟩
  have hf_col : ∀ u, col (f u).1 = col u.1 := fun u ↦
    (M.realizes y hy (col u.1) u.2.1.2).choose_spec.2
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ heq
      have hcol : col u₁.1 = col u₂.1 := by
        rw [← hf_col u₁, ← hf_col u₂, heq]
      have hrow : row u₁.1 = row u₂.1 := u₁.2.2.trans u₂.2.2.symm
      exact Subtype.ext (hinj (Prod.ext hrow hcol))
    · intro w
      obtain ⟨u, hu_row, hu_col⟩ := M.realizes x hx (col w.1) w.2.1.2
      refine ⟨⟨u, ⟨hu_row.symm ▸ hx, hu_col.symm ▸ w.2.1.2⟩, hu_row⟩, Subtype.ext (hinj ?_)⟩
      exact Prod.ext ((f _).2.2.trans w.2.2.symm) ((hf_col _).trans hu_col)
  refine
    { toEquiv := Equiv.ofBijective f hf_bij
      map_adj_iff := fun u v l ↦ ?_ }
  change G.Adj (f u).1 (f v).1 l ↔ G.Adj u.1 v.1 l
  by_cases hl : l ∈ M.rowLabels
  · exact (M.row_aligned u.1 v.1 (f u).1 (f v).1 l hl
      (u.2.1.1) (v.2.2.trans u.2.2.symm)
      ((f u).2.1.1) ((f v).2.2.trans (f u).2.2.symm)
      (hf_col u).symm (hf_col v).symm).symm
  · constructor
    · intro h
      exact absurd ((hfull _ _ _ h).mpr ((f u).2.2.trans (f v).2.2.symm)) hl
    · intro h
      exact absurd ((hfull _ _ _ h).mpr (u.2.2.trans v.2.2.symm)) hl

/-- Coordinate-aligned columns induce isomorphic `LabelledDigraph`s `G[C_x] ≅ G[C_y]` on a full
grid block. -/
noncomputable def AlignedCartesianBlock.colIso {V : Type u} {I : Type u₁} {J : Type u₂} {L : Type v}
    {G : LabelledDigraph V L} {row : V → I} {col : V → J}
    (hinj : Injective (fun v ↦ (row v, col v)))
    (M : AlignedCartesianBlock G row col)
    (hfull : ∀ u v l, G.Adj u v l → (l ∈ M.colLabels ↔ col u = col v))
    {x y : J} (hx : x ∈ M.colIndices) (hy : y ∈ M.colIndices) :
    Iso (G.induce (M.verts ∩ matrixCol col x)) (G.induce (M.verts ∩ matrixCol col y)) := by
  classical
  let f : ↑(M.verts ∩ matrixCol col x) → ↑(M.verts ∩ matrixCol col y) := fun u ↦
    let h := M.realizes (row u.1) u.2.1.1 y hy
    ⟨h.choose, ⟨h.choose_spec.1.symm ▸ u.2.1.1, h.choose_spec.2.symm ▸ hy⟩, h.choose_spec.2⟩
  have hf_row : ∀ u, row (f u).1 = row u.1 := fun u ↦
    (M.realizes (row u.1) u.2.1.1 y hy).choose_spec.1
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ heq
      have hrow : row u₁.1 = row u₂.1 := by
        rw [← hf_row u₁, ← hf_row u₂, heq]
      have hcol : col u₁.1 = col u₂.1 := u₁.2.2.trans u₂.2.2.symm
      exact Subtype.ext (hinj (Prod.ext hrow hcol))
    · intro w
      obtain ⟨u, hu_row, hu_col⟩ := M.realizes (row w.1) w.2.1.1 x hx
      refine ⟨⟨u, ⟨hu_row.symm ▸ w.2.1.1, hu_col.symm ▸ hx⟩, hu_col⟩, Subtype.ext (hinj ?_)⟩
      exact Prod.ext ((hf_row _).trans hu_row) ((f _).2.2.trans w.2.2.symm)
  refine
    { toEquiv := Equiv.ofBijective f hf_bij
      map_adj_iff := fun u v l ↦ ?_ }
  change G.Adj (f u).1 (f v).1 l ↔ G.Adj u.1 v.1 l
  by_cases hl : l ∈ M.colLabels
  · exact (M.col_aligned u.1 v.1 (f u).1 (f v).1 l hl
      (u.2.1.2) (v.2.2.trans u.2.2.symm)
      ((f u).2.1.2) ((f v).2.2.trans (f u).2.2.symm)
      (hf_row u).symm (hf_row v).symm).symm
  · constructor
    · intro h
      exact absurd ((hfull _ _ _ h).mpr ((f u).2.2.trans (f v).2.2.symm)) hl
    · intro h
      exact absurd ((hfull _ _ _ h).mpr (u.2.2.trans v.2.2.symm)) hl

end SubgraphClasses

end Papers.arxiv_2105_10828
