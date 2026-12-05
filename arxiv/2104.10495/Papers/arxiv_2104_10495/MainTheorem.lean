module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Frolkina, "Most Cantor sets in
   $\mathbb R^N$ are in general position with respect to all projections", arXiv:2104.10495,
   https://arxiv.org/abs/2104.10495, DOI: https://doi.org/10.4064/ba221106-7-11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10495.CompactGeneralPosition

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Residual General Position and Cantor Projections of Cantor Sets

This module formalizes the main theorems, existence consequences, deterministic projection
preservation laws, generic Cantor-projection corollaries, and separation witnesses from Olga
Frolkina, *Most Cantor sets in $\mathbb{R}^N$ are in general position with respect to all
projections* (`arXiv:2104.10495v2`, `main.tex`):

1. **Hyperspace genericity in `CantorSubsets`** (Main Theorem 3.3, Proposition 3.7 counterpart):
   Cantor subsets in general position with respect to finite-dimensional projections (all
   projections in finite dimension) and in affine general position form dense $G_\delta$ (residual)
   subsets of `TopologicalSpace.CantorSubsets E`, specialized to `EuclideanSpace ℝ (Fin N)`
   (`2 ≤ N`) and `lp (fun _ : ℕ ↦ ℝ) 2`.
2. **Cobb's existence theorem** (`main.tex:336–341`): existence of Cantor sets in general position
   inside open subsets of complete perfect inner product spaces, on `EuclideanSpace ℝ (Fin N)`
   (`2 ≤ N`), and on `lp (fun _ : ℕ ↦ ℝ) 2`.
3. **Deterministic projection preservation and generic Cantor projections** (Corollary 3.5):
   continuous maps on Cantor sets with finite fibers and finitely many nontrivial fibers preserve
   `Descriptive.IsCantorSet`, hence general position implies every nonzero orthogonal projection
   (with finite-dimensional kernel) of a Cantor set is a Cantor set; thus typical Cantor sets in
   `ℝ^N` (`2 ≤ N`) and `ℓ₂` project to Cantor sets under all such projections.
4. **Intended-domain non-vacuity and Zoretti's planar Cantor-graph counterexamples**
   (`main.tex:112–118`): joint positive witnesses in `CantorSubsets (ℝ^N)` (`2 ≤ N`) and
   `CantorSubsets ℓ₂`, Zoretti's Cantor graph projecting onto an interval, and `N = 1` sharpness.

## Main declarations (all in `namespace Papers.arxiv_2104_10495`)

- **Main genericity theorems (`CantorSubsets`)**:
  `isGδ_cantorSubsets_isInGeneralPositionFinDimProjections`,
  `isGδ_cantorSubsets_isInAffineGeneralPosition`,
  `dense_cantorSubsets_isInGeneralPositionFinDimProjections`,
  `mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections`,
  `dense_cantorSubsets_isInAffineGeneralPosition`,
  `mem_residual_cantorSubsets_isInAffineGeneralPosition`,
  `isGδ_cantorSubsets_isInGeneralPositionAllProjections`,
  `dense_cantorSubsets_isInGeneralPositionAllProjections`,
  `mem_residual_cantorSubsets_isInGeneralPositionAllProjections`,
  `isGδ_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace`,
  `dense_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace`,
  `mem_residual_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace`,
  `dense_and_isGδ_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace`,
  `isGδ_cantorSubsets_isInGeneralPositionFinDimProjections_lp`,
  `dense_cantorSubsets_isInGeneralPositionFinDimProjections_lp`,
  `mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections_lp`,
  `dense_and_isGδ_cantorSubsets_isInGeneralPositionFinDimProjections_lp`.
- **Cobb's existence theorems**:
  `exists_isCantorSet_subset_and_isInGeneralPositionFinDimProjections`,
  `exists_isCantorSet_and_isInGeneralPositionFinDimProjections`,
  `exists_isCantorSet_and_isInGeneralPositionAllProjections_euclideanSpace`,
  `exists_isCantorSet_and_isInGeneralPositionFinDimProjections_lp`.
- **Projection preservation and generic Cantor projections**:
  `isCantorSet_image_of_finite_nontrivial_fibers`,
  `isCantorSet_orthogonalProjectionOnto_image_iff`,
  `IsInGeneralPositionWrt.isCantorSet_orthogonalProjectionOnto_image`,
  `IsInGeneralPositionWrt.isCantorSet_starProjection_image`,
  `IsInGeneralPositionFinDimProjections.isCantorSet_starProjection_image_of_ker`,
  `IsInGeneralPositionFinDimProjections.isCantorSet_orthogonalProjectionOnto_image_of_ker`,
  `IsInGeneralPositionFinDimProjections.isCantorSet_starProjection_image`,
  `IsInGeneralPositionFinDimProjections.isCantorSet_orthogonalProjectionOnto_image`,
  `IsInGeneralPositionAllProjections.isCantorSet_orthogonalProjectionOnto_image_of_ker`,
  `IsInGeneralPositionAllProjections.isCantorSet_starProjection_image_of_ker`,
  `IsInGeneralPositionAllProjections.isCantorSet_orthogonalProjectionOnto_image`,
  `IsInGeneralPositionAllProjections.isCantorSet_starProjection_image`,
  `mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto`,
  `mem_residual_cantorSubsets_forall_isCantorSet_starProjection`,
  `mem_residual_cantorSubsets_forall_ker_isCantorSet_orthogonalProjectionOnto`,
  `mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_euclideanSpace`,
  `mem_residual_cantorSubsets_forall_isCantorSet_starProjection_euclideanSpace`,
  `mem_residual_cantorSubsets_forall_ker_isCantorSet_orthogonalProjectionOnto_euclideanSpace`,
  `mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_lp`,
  `mem_residual_cantorSubsets_forall_isCantorSet_starProjection_lp`,
  `mem_residual_cantorSubsets_forall_ker_isCantorSet_orthogonalProjectionOnto_lp`.
- **Non-vacuity and Zoretti separation witnesses**:
  `zorettiCantorSet`, `zorettiCantorSet_def`, `mem_zorettiCantorSet_iff`,
  `isCantorSet_zorettiCantorSet`, `not_isCantorSet_starProjection_zorettiCantorSet`,
  `not_isCantorSet_orthogonalProjectionOnto_zorettiCantorSet`,
  `zorettiCantorSet_projection_counterexample`,
  `not_isInGeneralPositionFinDimProjections_zorettiCantorSet`,
  `exists_cantorSubsets_joint_witness_euclideanSpace`, `exists_cantorSubsets_joint_witness_lp`,
  `exists_cantorSubsets_not_cantor_projection_euclideanSpace`,
  `exists_cantorSubsets_not_cantor_projection_lp`,
  `forall_isCantorSet_orthogonalProjectionOnto_euclideanSpace_one`.

## Source correspondence

- `main.tex`:
  - Introduction (`main.tex:112–118`, Zoretti's planar Cantor graph):
    `zorettiCantorSet`, `isCantorSet_zorettiCantorSet`,
    `not_isCantorSet_orthogonalProjectionOnto_zorettiCantorSet`,
    `exists_cantorSubsets_not_cantor_projection_euclideanSpace`,
    `exists_cantorSubsets_not_cantor_projection_lp`.
  - Cobb's existence theorem (`main.tex:336–341`, Cobb 1994, Theorem 5):
    `exists_isCantorSet_and_isInGeneralPositionAllProjections_euclideanSpace`,
    `exists_isCantorSet_and_isInGeneralPositionFinDimProjections_lp`,
    `exists_isCantorSet_subset_and_isInGeneralPositionFinDimProjections`.
  - Main Theorem 3.3 (`main.tex:348–357`):
    `dense_and_isGδ_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace`,
    `dense_and_isGδ_cantorSubsets_isInGeneralPositionFinDimProjections_lp`,
    `mem_residual_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace`,
    `mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections_lp`.
  - Corollary 3.5 (`main.tex:393–404` & `163–165`):
    `isCantorSet_image_of_finite_nontrivial_fibers`,
    `IsInGeneralPositionAllProjections.isCantorSet_orthogonalProjectionOnto_image`,
    `IsInGeneralPositionFinDimProjections.isCantorSet_orthogonalProjectionOnto_image`,
    `mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_euclideanSpace`,
    `mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_lp`.
  - Proposition 3.7 Cantor counterpart (`main.tex:435–446`):
    `isGδ_cantorSubsets_isInAffineGeneralPosition`,
    `dense_cantorSubsets_isInAffineGeneralPosition`,
    `mem_residual_cantorSubsets_isInAffineGeneralPosition`.

## Formalization Notes

None (uses the fiber-indexed general-position sum from `Papers/arxiv_2104_10495/Defs.lean`).
-/

public section

namespace Papers.arxiv_2104_10495

open Filter Function Set Submodule TopologicalSpace Topology

/-! ### 1. Main Genericity Theorems in `CantorSubsets` -/

section InnerProductGenericity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Over any real inner product space `E`, Cantor subsets in general position with respect to all
nonzero proper finite-dimensional subspaces form a $G_\delta$ subset of `CantorSubsets E`. -/
theorem isGδ_cantorSubsets_isInGeneralPositionFinDimProjections :
    IsGδ {C : CantorSubsets E | IsInGeneralPositionFinDimProjections (C : Set E)} :=
  CantorSubsets.isGδ_setOf_of_isGδ isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Over any real inner product space `E`, Cantor subsets in affine general position form a
$G_\delta$ subset of `CantorSubsets E`. -/
theorem isGδ_cantorSubsets_isInAffineGeneralPosition :
    IsGδ {C : CantorSubsets E | IsInAffineGeneralPosition (C : Set E)} :=
  CantorSubsets.isGδ_setOf_of_isGδ isGδ_nonemptyCompacts_isInAffineGeneralPosition

end InnerProductGenericity

section CompletePerfectGenericity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [PerfectSpace E]

/-- Over any complete perfect real inner product space `E`, Cantor subsets in general position with
respect to finite-dimensional projections form a dense subset of `CantorSubsets E`. -/
theorem dense_cantorSubsets_isInGeneralPositionFinDimProjections :
    Dense {C : CantorSubsets E | IsInGeneralPositionFinDimProjections (C : Set E)} :=
  CantorSubsets.dense_setOf_of_dense_isGδ
    dense_nonemptyCompacts_isInGeneralPositionFinDimProjections
    isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Over any complete perfect real inner product space `E`, Cantor subsets in general position with
respect to finite-dimensional projections form a residual subset of `CantorSubsets E`. -/
theorem mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections :
    {C : CantorSubsets E | IsInGeneralPositionFinDimProjections (C : Set E)} ∈
      residual (CantorSubsets E) :=
  CantorSubsets.mem_residual_setOf_of_mem_residual
    mem_residual_nonemptyCompacts_isInGeneralPositionFinDimProjections

/-- Over any complete perfect real inner product space `E`, Cantor subsets in affine general
position form a dense subset of `CantorSubsets E`. -/
theorem dense_cantorSubsets_isInAffineGeneralPosition :
    Dense {C : CantorSubsets E | IsInAffineGeneralPosition (C : Set E)} :=
  CantorSubsets.dense_setOf_of_dense_isGδ dense_nonemptyCompacts_isInAffineGeneralPosition
    isGδ_nonemptyCompacts_isInAffineGeneralPosition

/-- Over any complete perfect real inner product space `E`, Cantor subsets in affine general
position form a residual subset of `CantorSubsets E`. -/
theorem mem_residual_cantorSubsets_isInAffineGeneralPosition :
    {C : CantorSubsets E | IsInAffineGeneralPosition (C : Set E)} ∈ residual (CantorSubsets E) :=
  CantorSubsets.mem_residual_setOf_of_mem_residual
    mem_residual_nonemptyCompacts_isInAffineGeneralPosition

end CompletePerfectGenericity

section FiniteDimensionalGenericity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Over any finite-dimensional real inner product space `E`, Cantor subsets in general position
with respect to all projections form a $G_\delta$ subset of `CantorSubsets E`. -/
theorem isGδ_cantorSubsets_isInGeneralPositionAllProjections :
    IsGδ {C : CantorSubsets E | IsInGeneralPositionAllProjections (C : Set E)} :=
  CantorSubsets.isGδ_setOf_of_isGδ isGδ_nonemptyCompacts_isInGeneralPositionAllProjections

/-- Over any finite-dimensional perfect real inner product space `E`, Cantor subsets in general
position with respect to all projections form a dense subset of `CantorSubsets E`. -/
theorem dense_cantorSubsets_isInGeneralPositionAllProjections [PerfectSpace E] :
    Dense {C : CantorSubsets E | IsInGeneralPositionAllProjections (C : Set E)} :=
  CantorSubsets.dense_setOf_of_dense_isGδ
    dense_nonemptyCompacts_isInGeneralPositionAllProjections
    isGδ_nonemptyCompacts_isInGeneralPositionAllProjections

/-- Over any finite-dimensional perfect real inner product space `E`, Cantor subsets in general
position with respect to all projections form a residual subset of `CantorSubsets E`. -/
theorem mem_residual_cantorSubsets_isInGeneralPositionAllProjections [PerfectSpace E] :
    {C : CantorSubsets E | IsInGeneralPositionAllProjections (C : Set E)} ∈
      residual (CantorSubsets E) :=
  CantorSubsets.mem_residual_setOf_of_mem_residual
    mem_residual_nonemptyCompacts_isInGeneralPositionAllProjections

end FiniteDimensionalGenericity

section EuclideanAndLp

/-- Cantor subsets of `EuclideanSpace ℝ (Fin N)` in general position with respect to all
projections form a $G_\delta$ subset. -/
theorem isGδ_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace {N : ℕ} :
    IsGδ {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (C : Set (EuclideanSpace ℝ (Fin N)))} :=
  isGδ_cantorSubsets_isInGeneralPositionAllProjections

/-- For `N ≥ 1`, Cantor subsets of `EuclideanSpace ℝ (Fin N)` in general position with respect to
all projections form a dense subset. -/
theorem dense_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Dense {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (C : Set (EuclideanSpace ℝ (Fin N)))} := by
  have := perfectSpace_euclideanSpace_of_one_le hN
  exact dense_cantorSubsets_isInGeneralPositionAllProjections

/-- For `N ≥ 2`, Cantor subsets of `EuclideanSpace ℝ (Fin N)` in general position with respect to
all projections form a residual subset. -/
theorem mem_residual_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (C : Set (EuclideanSpace ℝ (Fin N)))} ∈
      residual (CantorSubsets (EuclideanSpace ℝ (Fin N))) := by
  have := perfectSpace_euclideanSpace_of_one_le (Nat.one_le_of_lt hN)
  exact mem_residual_cantorSubsets_isInGeneralPositionAllProjections

/-- For each integer `N ≥ 2`, Cantor subsets of `EuclideanSpace ℝ (Fin N)` in general position with
respect to all projections form a dense $G_\delta$ subset. -/
theorem dense_and_isGδ_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    Dense {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (C : Set (EuclideanSpace ℝ (Fin N)))} ∧
    IsGδ {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      IsInGeneralPositionAllProjections (C : Set (EuclideanSpace ℝ (Fin N)))} :=
  ⟨dense_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace (Nat.one_le_of_lt hN),
    isGδ_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace⟩

/-- Cantor subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in general position with respect to finite-dimensional
projections form a $G_\delta$ subset. -/
theorem isGδ_cantorSubsets_isInGeneralPositionFinDimProjections_lp :
    IsGδ {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (C : Set (lp (fun _ : ℕ ↦ ℝ) 2))} :=
  isGδ_cantorSubsets_isInGeneralPositionFinDimProjections

/-- Cantor subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in general position with respect to finite-dimensional
projections form a dense subset. -/
theorem dense_cantorSubsets_isInGeneralPositionFinDimProjections_lp :
    Dense {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (C : Set (lp (fun _ : ℕ ↦ ℝ) 2))} := by
  have := perfectSpace_lp_real
  exact dense_cantorSubsets_isInGeneralPositionFinDimProjections

/-- Cantor subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in general position with respect to finite-dimensional
projections form a residual subset. -/
theorem mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections_lp :
    {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (C : Set (lp (fun _ : ℕ ↦ ℝ) 2))} ∈
      residual (CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have := perfectSpace_lp_real
  exact mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections

/-- Cantor subsets of `lp (fun _ : ℕ ↦ ℝ) 2` in general position with respect to all projections
with finite-dimensional kernels form a dense $G_\delta$ subset. -/
theorem dense_and_isGδ_cantorSubsets_isInGeneralPositionFinDimProjections_lp :
    Dense {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (C : Set (lp (fun _ : ℕ ↦ ℝ) 2))} ∧
    IsGδ {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      IsInGeneralPositionFinDimProjections (C : Set (lp (fun _ : ℕ ↦ ℝ) 2))} :=
  ⟨dense_cantorSubsets_isInGeneralPositionFinDimProjections_lp,
    isGδ_cantorSubsets_isInGeneralPositionFinDimProjections_lp⟩

end EuclideanAndLp

/-! ### 2. Cobb's Existence Theorems -/

section CobbExistence

/-- In any complete perfect real inner product space `E`, every nonempty open set `U : Set E`
contains a Cantor subset `C ⊆ U` in general position with respect to finite-dimensional
projections. -/
theorem exists_isCantorSet_subset_and_isInGeneralPositionFinDimProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [PerfectSpace E]
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C ⊆ U, Descriptive.IsCantorSet C ∧ IsInGeneralPositionFinDimProjections C := by
  obtain ⟨C, hCU, hCantor, hInd⟩ :=
    hU.exists_isCantorSet_subset_and_isIndependentFor (R := AdmissibleArray.relationSet)
      (fun _ ↦ inferInstance) (fun arr ↦ arr.isNowhereDense_relationSet.isMeagre) hne
  exact ⟨C, hCU, hCantor,
    (isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections C).mp hInd⟩

/-- Every complete perfect real inner product space `E` contains a Cantor subset in general
position with respect to finite-dimensional projections. -/
theorem exists_isCantorSet_and_isInGeneralPositionFinDimProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [PerfectSpace E] :
    ∃ C : Set E, Descriptive.IsCantorSet C ∧ IsInGeneralPositionFinDimProjections C := by
  obtain ⟨C, -, hC, hGP⟩ :=
    exists_isCantorSet_subset_and_isInGeneralPositionFinDimProjections
      isOpen_univ (Set.univ_nonempty (α := E))
  exact ⟨C, hC, hGP⟩

/-- **Cobb's theorem**: for every integer `N ≥ 2`, `EuclideanSpace ℝ (Fin N)` contains a Cantor set
in general position with respect to all projections. -/
theorem exists_isCantorSet_and_isInGeneralPositionAllProjections_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : Set (EuclideanSpace ℝ (Fin N)),
      Descriptive.IsCantorSet C ∧ IsInGeneralPositionAllProjections C := by
  have : PerfectSpace (EuclideanSpace ℝ (Fin N)) :=
    perfectSpace_euclideanSpace_of_one_le (Nat.one_le_of_lt hN)
  obtain ⟨C, hC, hGP⟩ :=
    exists_isCantorSet_and_isInGeneralPositionFinDimProjections (E := EuclideanSpace ℝ (Fin N))
  exact ⟨C, hC, (isInGeneralPositionFinDimProjections_iff_all C).mp hGP⟩

/-- The Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` contains a Cantor set in general position with respect
to all projections with finite-dimensional kernels. -/
theorem exists_isCantorSet_and_isInGeneralPositionFinDimProjections_lp :
    ∃ C : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      Descriptive.IsCantorSet C ∧ IsInGeneralPositionFinDimProjections C := by
  have : PerfectSpace (lp (fun _ : ℕ ↦ ℝ) 2) := perfectSpace_lp_real
  exact exists_isCantorSet_and_isInGeneralPositionFinDimProjections

end CobbExistence

/-! ### 3. Deterministic Projection Preservation and Generic Cantor Projections -/

section ContinuousImageCantor

private lemma exists_isClopen_point_disjoint_finite {K : Type*} [TopologicalSpace K]
    [TotallySeparatedSpace K] {x : K} {D : Set K} (hD : D.Finite) (hx : x ∉ D) :
    ∃ V : Set K, IsClopen V ∧ x ∈ V ∧ Disjoint V D := by
  refine Set.Finite.induction_on D hD (fun _ ↦ ⟨Set.univ, isClopen_univ, trivial, disjoint_empty _⟩)
    (fun {d s} _ _ ih hx_ins ↦ ?_) hx
  have hxd : x ≠ d := fun h ↦ hx_ins (Set.mem_insert_iff.mpr (Or.inl h))
  have hxs : x ∉ s := fun h ↦ hx_ins (Set.mem_insert_of_mem d h)
  obtain ⟨V₁, hV₁_cl, hxV₁, hV₁s⟩ := ih hxs
  obtain ⟨V₂, hV₂_cl, hxV₂, hdV₂c⟩ := exists_isClopen_of_totally_separated hxd
  refine ⟨V₁ ∩ V₂, hV₁_cl.inter hV₂_cl, ⟨hxV₁, hxV₂⟩, Set.disjoint_left.mpr fun z hz hds ↦ ?_⟩
  exact (Set.mem_insert_iff.mp hds).elim (fun h ↦ hdV₂c (h ▸ hz.2))
    (fun hzs ↦ Set.disjoint_left.mp hV₁s hz.1 hzs)

private lemma exists_isClopen_of_finite_disjoint {K : Type*} [TopologicalSpace K]
    [TotallySeparatedSpace K] {A D : Set K} (hA : A.Finite) (hD : D.Finite)
    (hAD : Disjoint A D) :
    ∃ V : Set K, IsClopen V ∧ A ⊆ V ∧ Disjoint V D := by
  refine Set.Finite.induction_on A hA
    (fun _ ↦ ⟨∅, isClopen_empty, Set.empty_subset _, empty_disjoint _⟩)
    (fun {a s} _ _ ih hdisj ↦ ?_) hAD
  obtain ⟨V₁, hV₁_cl, haV₁, hV₁D⟩ :=
    exists_isClopen_point_disjoint_finite hD (Set.disjoint_left.mp hdisj (Set.mem_insert a s))
  obtain ⟨V₂, hV₂_cl, hsV₂, hV₂D⟩ := ih (hdisj.mono_left (Set.subset_insert a s))
  exact ⟨V₁ ∪ V₂, hV₁_cl.union hV₂_cl,
    Set.insert_subset (Or.inl haV₁) (hsV₂.trans Set.subset_union_right), hV₁D.union_left hV₂D⟩

/-- If `C` is a Cantor subset of a Hausdorff space `X` and `f : X → Y` into a Hausdorff space `Y` is
continuous on `C`, has finite fibers on `C`, and has only finitely many nontrivial fibers on `C`,
then `f '' C` is a Cantor set in `Y`. -/
theorem isCantorSet_image_of_finite_nontrivial_fibers
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {C : Set X} {f : X → Y} (hC : Descriptive.IsCantorSet C) (hf : ContinuousOn f C)
    (hfin : ∀ y ∈ f '' C, (C ∩ f ⁻¹' {y}).Finite)
    (hnt : {y ∈ f '' C | (C ∩ f ⁻¹' {y}).Nontrivial}.Finite) :
    Descriptive.IsCantorSet (f '' C) := by
  have hK_img : IsCompact (f '' C) := hC.isCompact.image_of_continuousOn hf
  have hpre : Preperfect (f '' C) := by
    rw [preperfect_iff_nhds]
    rintro _ ⟨x₀, hx₀, rfl⟩ U hU
    obtain ⟨W, hW_nhds, hWC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hf x₀ hx₀ hU)
    have hF_fin : (C ∩ f ⁻¹' {f x₀}).Finite := hfin (f x₀) (Set.mem_image_of_mem f hx₀)
    have hFc_nhds : ((C ∩ f ⁻¹' {f x₀}) \ {x₀})ᶜ ∈ 𝓝 x₀ :=
      hF_fin.sdiff.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
    obtain ⟨x₁, ⟨⟨hx₁W, hx₁Fc⟩, hx₁C⟩, hx₁_ne⟩ :=
      preperfect_iff_nhds.mp hC.preperfect x₀ hx₀ (W ∩ ((C ∩ f ⁻¹' {f x₀}) \ {x₀})ᶜ)
        (Filter.inter_mem hW_nhds hFc_nhds)
    exact ⟨f x₁, ⟨hWC ⟨hx₁W, hx₁C⟩, Set.mem_image_of_mem f hx₁C⟩,
      fun hfeq ↦ hx₁Fc ⟨⟨hx₁C, hfeq⟩, hx₁_ne⟩⟩
  have htd : IsTotallyDisconnected (f '' C) := by
    rw [← totallyDisconnectedSpace_subtype_iff]
    let K := ↥C
    let L := ↥(f '' C)
    have : CompactSpace K := isCompact_iff_compactSpace.mp hC.isCompact
    have : TotallyDisconnectedSpace K :=
      totallyDisconnectedSpace_subtype_iff.mpr hC.isTotallyDisconnected
    have : TotallySeparatedSpace K :=
      (totallyDisconnectedSpace_iff_totallySeparatedSpace (X := K)).mp inferInstance
    let g : K → L := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (hf.comp_continuous continuous_subtype_val fun x ↦ x.2) _
    have hg_surj : Surjective g := fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
    have hg_fib_eq : ∀ z : L, g ⁻¹' {z} = ((↑) : K → X) ⁻¹' (C ∩ f ⁻¹' {z.1}) := fun z ↦
      Set.ext fun x ↦ ⟨fun hx ↦ ⟨x.2, congrArg Subtype.val hx⟩, fun hx ↦ Subtype.ext hx.2⟩
    have hg_fib_fin : ∀ z : L, (g ⁻¹' {z}).Finite := fun z ↦
      hg_fib_eq z ▸ (hfin z.1 z.2).preimage Subtype.val_injective.injOn
    let Q : Set L := ((↑) : L → Y) ⁻¹' {y ∈ f '' C | (C ∩ f ⁻¹' {y}).Nontrivial}
    have hQ_fin : Q.Finite := hnt.preimage Subtype.val_injective.injOn
    have : TotallySeparatedSpace L := by
      rw [totallySeparatedSpace_iff_exists_isClopen]
      intro y₁ y₂ hy
      let A : Set K := g ⁻¹' {y₁}
      let D : Set K := g ⁻¹' {y₂} ∪ ⋃ z ∈ Q \ {y₁, y₂}, g ⁻¹' {z}
      have hD_fin : D.Finite :=
        (hg_fib_fin y₂).union (hQ_fin.sdiff.biUnion fun z _ ↦ hg_fib_fin z)
      have hAD_disj : Disjoint A D := Set.disjoint_left.mpr fun x hxA hxD ↦ by
        have hgx : g x = y₁ := Set.mem_singleton_iff.mp hxA
        rcases hxD with hx₂ | hxQ
        · exact hy (hgx.symm.trans (Set.mem_singleton_iff.mp hx₂))
        · obtain ⟨z, hzQ, hxz⟩ := Set.mem_iUnion₂.mp hxQ
          exact hzQ.2 (Or.inl ((Set.mem_singleton_iff.mp hxz).symm.trans hgx))
      obtain ⟨V, hV_cl, hAV, hVD⟩ :=
        exists_isClopen_of_finite_disjoint (hg_fib_fin y₁) hD_fin hAD_disj
      have hsat : ∀ x₁ x₂ : K, g x₁ = g x₂ → x₁ ∈ V → x₂ ∈ V := fun x₁ x₂ hgx hx₁V ↦ by
        by_cases h1 : g x₁ = y₁
        · exact hAV (Set.mem_singleton_iff.mpr (hgx.symm.trans h1))
        · by_cases h2 : g x₁ = y₂
          · exact False.elim (Set.disjoint_left.mp hVD hx₁V (Or.inl h2))
          · by_cases hQ : g x₁ ∈ Q
            · exact False.elim (Set.disjoint_left.mp hVD hx₁V
                (Or.inr (Set.mem_iUnion₂.mpr ⟨g x₁, ⟨hQ, fun h ↦ h.elim h1 h2⟩, rfl⟩)))
            · have hsub : (C ∩ f ⁻¹' {(g x₁).1}).Subsingleton :=
                Set.not_nontrivial_iff.mp fun h ↦ hQ ⟨(g x₁).2, h⟩
              have heq : x₁ = x₂ :=
                Subtype.ext (hsub ⟨x₁.2, rfl⟩ ⟨x₂.2, congrArg Subtype.val hgx.symm⟩)
              exact heq ▸ hx₁V
      have hcompl_eq : (g '' V)ᶜ = g '' Vᶜ := Set.ext fun w ↦
        ⟨fun hw ↦ let ⟨x, hx⟩ := hg_surj w; ⟨x, fun hxV ↦ hw (hx ▸ Set.mem_image_of_mem g hxV), hx⟩,
          fun ⟨x₂, hx₂Vc, hx₂⟩ ⟨x₁, hx₁V, hx₁⟩ ↦ hx₂Vc (hsat x₁ x₂ (hx₁.trans hx₂.symm) hx₁V)⟩
      have hclosed_img : IsClosed (g '' V) := (hV_cl.isClosed.isCompact.image hg_cont).isClosed
      have hopen_img : IsOpen (g '' V) := isClosed_compl_iff.mp <|
        hcompl_eq ▸ (hV_cl.compl.isClosed.isCompact.image hg_cont).isClosed
      obtain ⟨x₁, hx₁⟩ := hg_surj y₁
      obtain ⟨x₂, hx₂⟩ := hg_surj y₂
      exact ⟨g '' V, ⟨hclosed_img, hopen_img⟩, hx₁ ▸ Set.mem_image_of_mem g (hAV hx₁),
        hcompl_eq.symm ▸ hx₂ ▸ Set.mem_image_of_mem g
          fun hx₂V ↦ Set.disjoint_left.mp hVD hx₂V (Or.inl hx₂)⟩
    exact inferInstance
  exact ⟨hC.nonempty.image f, hK_img, ⟨hK_img.isClosed, hpre⟩, htd⟩

end ContinuousImageCantor

section ProjectionPreservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subspace orthogonal projection `W.orthogonalProjectionOnto '' S` is a Cantor set in `W` if
and only if the ambient orthogonal projection `W.starProjection '' S` is a Cantor set in `E`. -/
theorem isCantorSet_orthogonalProjectionOnto_image_iff (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (S : Set E) :
    Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' S) ↔
      Descriptive.IsCantorSet (W.starProjection '' S) := by
  let T : Set W := W.orthogonalProjectionOnto '' S
  have himg : W.starProjection '' S = ((↑) : W → E) '' T := Set.ext fun x ↦ by
    simp only [T, Set.mem_image, exists_exists_and_eq_and, coe_orthogonalProjectionOnto_apply]
  have hyW : ∀ y : ↥(((↑) : W → E) '' T), y.1 ∈ W := fun y ↦ by
    obtain ⟨w, -, hw_eq⟩ := y.2
    exact hw_eq ▸ w.2
  have hyT : ∀ y : ↥(((↑) : W → E) '' T), (⟨y.1, hyW y⟩ : W) ∈ T := fun y ↦ by
    obtain ⟨w, hw, hw_eq⟩ := y.2
    rwa [show (⟨y.1, hyW y⟩ : W) = w from Subtype.ext hw_eq.symm]
  let e : ↥T ≃ₜ ↥(((↑) : W → E) '' T) :=
    { toFun := fun x ↦ ⟨x.1.1, Set.mem_image_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hyW y⟩, hyT y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_subtype_val.subtype_mk hyW).subtype_mk hyT }
  rw [himg, Descriptive.isCantorSet_iff_nonempty_homeomorph_cantorSpace,
    Descriptive.isCantorSet_iff_nonempty_homeomorph_cantorSpace]
  exact ⟨fun ⟨h⟩ ↦ ⟨e.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨e.trans h⟩⟩

/-- If `C : Set E` is a Cantor set in general position with respect to `H`, then its orthogonal
projection `Hᗮ.orthogonalProjectionOnto '' C` onto `Hᗮ` is a Cantor set. -/
theorem IsInGeneralPositionWrt.isCantorSet_orthogonalProjectionOnto_image
    {H : Submodule ℝ E} [H.HasOrthogonalProjection] {C : Set E}
    (hGP : IsInGeneralPositionWrt H C) (hC : Descriptive.IsCantorSet C) :
    Descriptive.IsCantorSet (Hᗮ.orthogonalProjectionOnto '' C) := by
  refine isCantorSet_image_of_finite_nontrivial_fibers hC
    Hᗮ.orthogonalProjectionOnto.continuous.continuousOn (fun y hy ↦ ?_) ?_
  · obtain ⟨A, -, rfl⟩ := hy
    rw [← projectionFiber_eq_inter_preimage H C A]
    exact hGP.finite_projectionFiber A
  · have : Finite ↥(nondegenerateProjectionFibers H C) := hGP.finite_nondegenerateProjectionFibers
    have : Finite ↥{y ∈ Hᗮ.orthogonalProjectionOnto '' C |
        (C ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {y}).Nontrivial} :=
      Finite.of_equiv _ (nondegenerateProjectionFibersEquiv H C)
    exact Set.toFinite _

/-- If `C : Set E` is a Cantor set in general position with respect to `H`, then its ambient
orthogonal projection `Hᗮ.starProjection '' C` is a Cantor set. -/
theorem IsInGeneralPositionWrt.isCantorSet_starProjection_image
    {H : Submodule ℝ E} [H.HasOrthogonalProjection] {C : Set E}
    (hGP : IsInGeneralPositionWrt H C) (hC : Descriptive.IsCantorSet C) :
    Descriptive.IsCantorSet (Hᗮ.starProjection '' C) :=
  (isCantorSet_orthogonalProjectionOnto_image_iff Hᗮ C).mp
    (hGP.isCantorSet_orthogonalProjectionOnto_image hC)

end ProjectionPreservation

section GlobalProjectionPreservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma starProjection_eq_id_of_orthogonal_eq_bot (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (hbot : Wᗮ = ⊥) (x : E) :
    W.starProjection x = x := by
  have hmem : x - W.starProjection x ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem.symm

/-- If a Cantor set `C : Set E` is in general position with respect to all finite-dimensional
projections, then for every proper finite-dimensional subspace `H : Submodule ℝ E` (`H ≠ ⊤`),
`Hᗮ.starProjection '' C` is a Cantor set. -/
theorem IsInGeneralPositionFinDimProjections.isCantorSet_starProjection_image_of_ker
    {C : Set E} (hGP : IsInGeneralPositionFinDimProjections C) (hC : Descriptive.IsCantorSet C)
    {H : Submodule ℝ E} [FiniteDimensional ℝ H] (htop : H ≠ ⊤) :
    Descriptive.IsCantorSet (Hᗮ.starProjection '' C) := by
  by_cases hbot : H = ⊥
  · have hid : (Hᗮ.starProjection : E → E) = id := funext fun x ↦
      starProjection_eq_id_of_orthogonal_eq_bot Hᗮ (H.orthogonal_orthogonal.trans hbot) x
    rw [hid, Set.image_id]
    exact hC
  · exact (hGP H hbot htop).isCantorSet_starProjection_image hC

/-- If a Cantor set `C : Set E` is in general position with respect to all finite-dimensional
projections, then for every proper finite-dimensional subspace `H : Submodule ℝ E` (`H ≠ ⊤`),
`Hᗮ.orthogonalProjectionOnto '' C` is a Cantor set. -/
theorem IsInGeneralPositionFinDimProjections.isCantorSet_orthogonalProjectionOnto_image_of_ker
    {C : Set E} (hGP : IsInGeneralPositionFinDimProjections C) (hC : Descriptive.IsCantorSet C)
    {H : Submodule ℝ E} [FiniteDimensional ℝ H] (htop : H ≠ ⊤) :
    Descriptive.IsCantorSet (Hᗮ.orthogonalProjectionOnto '' C) :=
  (isCantorSet_orthogonalProjectionOnto_image_iff Hᗮ C).mpr
    (hGP.isCantorSet_starProjection_image_of_ker hC htop)

/-- If a Cantor set `C : Set E` is in general position with respect to all finite-dimensional
projections, then for every nonzero orthogonally complemented subspace `W : Submodule ℝ E` whose
projection kernel `LinearMap.ker W.starProjection.toLinearMap` is finite-dimensional,
`W.starProjection '' C` is a Cantor set. -/
theorem IsInGeneralPositionFinDimProjections.isCantorSet_starProjection_image
    {C : Set E} (hGP : IsInGeneralPositionFinDimProjections C) (hC : Descriptive.IsCantorSet C)
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] (hW : W ≠ ⊥)
    (hker : FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap)) :
    Descriptive.IsCantorSet (W.starProjection '' C) := by
  have : FiniteDimensional ℝ Wᗮ := by rwa [W.ker_starProjection] at hker
  have htop : Wᗮ ≠ ⊤ := fun h ↦ hW <| by
    have horth_top : (⊤ : Submodule ℝ E)ᗮ = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ inner_self_eq_zero.mp (hx x trivial)
    rw [← W.orthogonal_orthogonal, h, horth_top]
  have hstar_eq : (Wᗮᗮ.starProjection : E → E) = W.starProjection := funext fun x ↦ by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
      sub_sub_cancel]
  simpa only [hstar_eq] using hGP.isCantorSet_starProjection_image_of_ker hC htop

/-- If a Cantor set `C : Set E` is in general position with respect to all finite-dimensional
projections, then for every nonzero orthogonally complemented subspace `W : Submodule ℝ E` whose
projection kernel `LinearMap.ker W.starProjection.toLinearMap` is finite-dimensional,
`W.orthogonalProjectionOnto '' C` is a Cantor set. -/
theorem IsInGeneralPositionFinDimProjections.isCantorSet_orthogonalProjectionOnto_image
    {C : Set E} (hGP : IsInGeneralPositionFinDimProjections C) (hC : Descriptive.IsCantorSet C)
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] (hW : W ≠ ⊥)
    (hker : FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap)) :
    Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' C) :=
  (isCantorSet_orthogonalProjectionOnto_image_iff W C).mpr
    (hGP.isCantorSet_starProjection_image hC hW hker)

end GlobalProjectionPreservation

section FinDimGlobalProjectionPreservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Over a finite-dimensional real inner product space `E`, if a Cantor set `C : Set E` is in
general position with respect to all projections, then for every proper subspace `H ≠ ⊤`,
`Hᗮ.orthogonalProjectionOnto '' C` is a Cantor set. -/
theorem IsInGeneralPositionAllProjections.isCantorSet_orthogonalProjectionOnto_image_of_ker
    {C : Set E} (hGP : IsInGeneralPositionAllProjections C) (hC : Descriptive.IsCantorSet C)
    {H : Submodule ℝ E} (htop : H ≠ ⊤) :
    Descriptive.IsCantorSet (Hᗮ.orthogonalProjectionOnto '' C) :=
  IsInGeneralPositionFinDimProjections.isCantorSet_orthogonalProjectionOnto_image_of_ker
    ((isInGeneralPositionFinDimProjections_iff_all C).mpr hGP) hC htop

/-- Over a finite-dimensional real inner product space `E`, if a Cantor set `C : Set E` is in
general position with respect to all projections, then for every proper subspace `H ≠ ⊤`,
`Hᗮ.starProjection '' C` is a Cantor set. -/
theorem IsInGeneralPositionAllProjections.isCantorSet_starProjection_image_of_ker
    {C : Set E} (hGP : IsInGeneralPositionAllProjections C) (hC : Descriptive.IsCantorSet C)
    {H : Submodule ℝ E} (htop : H ≠ ⊤) :
    Descriptive.IsCantorSet (Hᗮ.starProjection '' C) :=
  IsInGeneralPositionFinDimProjections.isCantorSet_starProjection_image_of_ker
    ((isInGeneralPositionFinDimProjections_iff_all C).mpr hGP) hC htop

/-- Over a finite-dimensional real inner product space `E`, if a Cantor set `C : Set E` is in
general position with respect to all projections, then for every nonzero subspace `W ≠ ⊥`,
`W.orthogonalProjectionOnto '' C` is a Cantor set. -/
theorem IsInGeneralPositionAllProjections.isCantorSet_orthogonalProjectionOnto_image
    {C : Set E} (hGP : IsInGeneralPositionAllProjections C) (hC : Descriptive.IsCantorSet C)
    {W : Submodule ℝ E} (hW : W ≠ ⊥) :
    Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' C) :=
  IsInGeneralPositionFinDimProjections.isCantorSet_orthogonalProjectionOnto_image
    ((isInGeneralPositionFinDimProjections_iff_all C).mpr hGP) hC hW inferInstance

/-- Over a finite-dimensional real inner product space `E`, if a Cantor set `C : Set E` is in
general position with respect to all projections, then for every nonzero subspace `W ≠ ⊥`,
`W.starProjection '' C` is a Cantor set. -/
theorem IsInGeneralPositionAllProjections.isCantorSet_starProjection_image
    {C : Set E} (hGP : IsInGeneralPositionAllProjections C) (hC : Descriptive.IsCantorSet C)
    {W : Submodule ℝ E} (hW : W ≠ ⊥) :
    Descriptive.IsCantorSet (W.starProjection '' C) :=
  IsInGeneralPositionFinDimProjections.isCantorSet_starProjection_image
    ((isInGeneralPositionFinDimProjections_iff_all C).mpr hGP) hC hW inferInstance

end FinDimGlobalProjectionPreservation

section GenericCantorProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [PerfectSpace E]

/-- Over any complete perfect real inner product space `E`, for a residual set of
`C : CantorSubsets E`, every orthogonal projection onto a nonzero orthogonally complemented
subspace with finite-dimensional kernel maps `C` onto a Cantor set. -/
theorem mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto :
    {C : CantorSubsets E | ∀ (W : Submodule ℝ E) [W.HasOrthogonalProjection],
      W ≠ ⊥ → FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap) →
      Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set E))} ∈
      residual (CantorSubsets E) :=
  Filter.mem_of_superset mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections
    fun C hGP _ _ hW hker ↦ hGP.isCantorSet_orthogonalProjectionOnto_image C.isCantorSet hW hker

/-- Over any complete perfect real inner product space `E`, for a residual set of
`C : CantorSubsets E`, every ambient orthogonal projection `W.starProjection` onto a nonzero
orthogonally complemented subspace with finite-dimensional kernel maps `C` onto a Cantor set. -/
theorem mem_residual_cantorSubsets_forall_isCantorSet_starProjection :
    {C : CantorSubsets E | ∀ (W : Submodule ℝ E) [W.HasOrthogonalProjection],
      W ≠ ⊥ → FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap) →
      Descriptive.IsCantorSet (W.starProjection '' (C : Set E))} ∈
      residual (CantorSubsets E) :=
  Filter.mem_of_superset mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections
    fun C hGP _ _ hW hker ↦ hGP.isCantorSet_starProjection_image C.isCantorSet hW hker

/-- Over any complete perfect real inner product space `E`, for a residual set of
`C : CantorSubsets E`, every projection `Hᗮ.orthogonalProjectionOnto` along a proper
finite-dimensional subspace `H ≠ ⊤` maps `C` onto a Cantor set. -/
theorem mem_residual_cantorSubsets_forall_ker_isCantorSet_orthogonalProjectionOnto :
    {C : CantorSubsets E | ∀ (H : Submodule ℝ E) [FiniteDimensional ℝ H], H ≠ ⊤ →
      Descriptive.IsCantorSet (Hᗮ.orthogonalProjectionOnto '' (C : Set E))} ∈
      residual (CantorSubsets E) :=
  Filter.mem_of_superset mem_residual_cantorSubsets_isInGeneralPositionFinDimProjections
    fun C hGP _ _ htop ↦ hGP.isCantorSet_orthogonalProjectionOnto_image_of_ker C.isCantorSet htop

end GenericCantorProjections

/-- For `N ≥ 2`, for a residual set of `C : CantorSubsets (EuclideanSpace ℝ (Fin N))`, every
orthogonal projection onto a nonzero subspace maps `C` onto a Cantor set. -/
theorem mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)), W ≠ ⊥ →
        Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set _))} ∈
      residual (CantorSubsets (EuclideanSpace ℝ (Fin N))) :=
  Filter.mem_of_superset
    (mem_residual_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace hN)
    fun C hGP _ hW ↦ hGP.isCantorSet_orthogonalProjectionOnto_image C.isCantorSet hW

/-- For `N ≥ 2`, for a residual set of `C : CantorSubsets (EuclideanSpace ℝ (Fin N))`, every
ambient orthogonal projection `W.starProjection` onto a nonzero subspace maps `C` onto a Cantor
set. -/
theorem mem_residual_cantorSubsets_forall_isCantorSet_starProjection_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)), W ≠ ⊥ →
        Descriptive.IsCantorSet (W.starProjection '' (C : Set _))} ∈
      residual (CantorSubsets (EuclideanSpace ℝ (Fin N))) :=
  Filter.mem_of_superset
    (mem_residual_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace hN)
    fun C hGP _ hW ↦ hGP.isCantorSet_starProjection_image C.isCantorSet hW

/-- For `N ≥ 2`, for a residual set of `C : CantorSubsets (EuclideanSpace ℝ (Fin N))`, every
projection `Hᗮ.orthogonalProjectionOnto` along a proper subspace `H ≠ ⊤` maps `C` onto a Cantor
set. -/
theorem mem_residual_cantorSubsets_forall_ker_isCantorSet_orthogonalProjectionOnto_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) :
    {C : CantorSubsets (EuclideanSpace ℝ (Fin N)) |
      ∀ H : Submodule ℝ (EuclideanSpace ℝ (Fin N)), H ≠ ⊤ →
        Descriptive.IsCantorSet (Hᗮ.orthogonalProjectionOnto '' (C : Set _))} ∈
      residual (CantorSubsets (EuclideanSpace ℝ (Fin N))) :=
  Filter.mem_of_superset
    (mem_residual_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace hN)
    fun C hGP _ htop ↦ hGP.isCantorSet_orthogonalProjectionOnto_image_of_ker C.isCantorSet htop

/-- For a residual set of `C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)`, every orthogonal projection
onto a nonzero complemented subspace with finite-dimensional kernel maps `C` onto a Cantor set. -/
theorem mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_lp :
    {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      ∀ (W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) [W.HasOrthogonalProjection],
        W ≠ ⊥ → FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap) →
        Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set _))} ∈
      residual (CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have := perfectSpace_lp_real
  exact mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto

/-- For a residual set of `C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)`, every ambient orthogonal
projection `W.starProjection` onto a nonzero complemented subspace with finite-dimensional kernel
maps `C` onto a Cantor set. -/
theorem mem_residual_cantorSubsets_forall_isCantorSet_starProjection_lp :
    {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      ∀ (W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) [W.HasOrthogonalProjection],
        W ≠ ⊥ → FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap) →
        Descriptive.IsCantorSet (W.starProjection '' (C : Set _))} ∈
      residual (CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have := perfectSpace_lp_real
  exact mem_residual_cantorSubsets_forall_isCantorSet_starProjection

/-- For a residual set of `C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)`, every projection
`Hᗮ.orthogonalProjectionOnto` along a proper finite-dimensional subspace `H ≠ ⊤` maps `C` onto a
Cantor set. -/
theorem mem_residual_cantorSubsets_forall_ker_isCantorSet_orthogonalProjectionOnto_lp :
    {C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2) |
      ∀ (H : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) [FiniteDimensional ℝ H], H ≠ ⊤ →
        Descriptive.IsCantorSet (Hᗮ.orthogonalProjectionOnto '' (C : Set _))} ∈
      residual (CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have := perfectSpace_lp_real
  exact mem_residual_cantorSubsets_forall_ker_isCantorSet_orthogonalProjectionOnto

/-! ### 4. Intended-Domain Joint Non-Vacuity and Zoretti Separation Witnesses -/

section ZorettiCantorGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Zoretti's planar Cantor graph** along two vectors `u, v : E`: the graph in `span ℝ {u, v}` of
the continuous surjection from the middle-thirds `cantorSet` onto `[0, 1]` given by composing
`cantorSetHomeomorphNatToBool` with `Descriptive.binaryUnitIntervalMap`. -/
@[expose] noncomputable def zorettiCantorSet (u v : E) : Set E :=
  Set.range fun x : cantorSet ↦
    (x.1 : ℝ) • u + (Descriptive.binaryUnitIntervalMap (cantorSetHomeomorphNatToBool x)).1 • v

/-- Definitional unfolding of `zorettiCantorSet`. -/
lemma zorettiCantorSet_def (u v : E) :
    zorettiCantorSet u v = Set.range fun x : cantorSet ↦ (x.1 : ℝ) • u +
      (Descriptive.binaryUnitIntervalMap (cantorSetHomeomorphNatToBool x)).1 • v := rfl

/-- Membership characterization for `zorettiCantorSet`. -/
@[simp, grind =]
theorem mem_zorettiCantorSet_iff {u v w : E} :
    w ∈ zorettiCantorSet u v ↔ ∃ x : cantorSet, (x.1 : ℝ) • u +
      (Descriptive.binaryUnitIntervalMap (cantorSetHomeomorphNatToBool x)).1 • v = w := Iff.rfl

/-- For unit vector `u : E` (`‖u‖ = 1`) and orthogonal vector `v : E` (`inner ℝ u v = 0`),
`zorettiCantorSet u v` is a Cantor set in `E`. -/
theorem isCantorSet_zorettiCantorSet {u v : E} (hu : ‖u‖ = 1) (huv : inner ℝ u v = 0) :
    Descriptive.IsCantorSet (zorettiCantorSet u v) := by
  let φ : cantorSet → E := fun x ↦
    (x.1 : ℝ) • u + (Descriptive.binaryUnitIntervalMap (cantorSetHomeomorphNatToBool x)).1 • v
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.smul continuous_const).add
      ((continuous_subtype_val.comp
        (Descriptive.continuous_binaryUnitIntervalMap.comp
          cantorSetHomeomorphNatToBool.continuous)).smul continuous_const)
  have hcoord : ∀ x : cantorSet, inner ℝ u (φ x) = (x.1 : ℝ) := fun x ↦ by
    simp [φ, inner_add_right, inner_smul_right, hu, huv]
  have hφ_inj : Injective φ := fun x₁ x₂ h ↦
    Subtype.ext ((hcoord x₁).symm.trans (by rw [h, hcoord x₂]))
  have : CompactSpace cantorSet := cantorSetHomeomorphNatToBool.symm.compactSpace
  have hφ_emb : Topology.IsEmbedding φ := (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding
  exact Descriptive.isCantorSet_of_homeomorph_cantorSpace
    ⟨hφ_emb.toHomeomorph.symm.trans cantorSetHomeomorphNatToBool⟩

/-- For a unit vector `v : E` (`‖v‖ = 1`) orthogonal to `u : E` (`inner ℝ u v = 0`), the ambient
orthogonal projection of `zorettiCantorSet u v` along `H := Submodule.span ℝ {u}` onto `Hᗮ` is the
segment `[0, 1] • v`, hence not a Cantor set. -/
theorem not_isCantorSet_starProjection_zorettiCantorSet {u v : E} (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    ¬ Descriptive.IsCantorSet
      ((Submodule.span ℝ {u})ᗮ.starProjection '' zorettiCantorSet u v) := by
  let H : Submodule ℝ E := Submodule.span ℝ {u}
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hv_orth : v ∈ Hᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [inner_smul_left, huv]
  have hu_proj : Hᗮ.starProjection u = 0 :=
    H.starProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self u)
  have hv_proj : Hᗮ.starProjection v = v := Hᗮ.starProjection_eq_self_iff.mpr hv_orth
  have himg_eq : Hᗮ.starProjection '' zorettiCantorSet u v =
      (fun t : ℝ ↦ t • v) '' Set.Icc (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨(Descriptive.binaryUnitIntervalMap (cantorSetHomeomorphNatToBool x)).1,
        (Descriptive.binaryUnitIntervalMap (cantorSetHomeomorphNatToBool x)).2, ?_⟩
      simp [map_add, map_smul, hu_proj, hv_proj]
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨α, hα⟩ := Descriptive.surjective_binaryUnitIntervalMap ⟨t, ht⟩
      refine ⟨_, ⟨cantorSetHomeomorphNatToBool.symm α, rfl⟩, ?_⟩
      simp [hα, map_add, map_smul, hu_proj, hv_proj]
  rw [himg_eq]
  intro hCantor
  have hpreconn : IsPreconnected ((fun t : ℝ ↦ t • v) '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
  have hsub := hCantor.isTotallyDisconnected _ Set.Subset.rfl hpreconn
  exact hv_ne (hsub ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ v⟩
    ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ v⟩)

/-- For a unit vector `v : E` (`‖v‖ = 1`) orthogonal to `u : E` (`inner ℝ u v = 0`), the orthogonal
projection onto `(Submodule.span ℝ {u})ᗮ` maps `zorettiCantorSet u v` to a non-Cantor set. -/
theorem not_isCantorSet_orthogonalProjectionOnto_zorettiCantorSet {u v : E}
    (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ¬ Descriptive.IsCantorSet
      ((Submodule.span ℝ {u})ᗮ.orthogonalProjectionOnto '' zorettiCantorSet u v) := by
  rw [isCantorSet_orthogonalProjectionOnto_image_iff]
  exact not_isCantorSet_starProjection_zorettiCantorSet hv huv

/-- Bundled Zoretti separation properties for orthonormal `u, v : E`: `H := Submodule.span ℝ {u}` is
nonzero, proper, and finite-dimensional with `Hᗮ ≠ ⊥`, while `zorettiCantorSet u v` is a Cantor set
whose orthogonal projection onto `Hᗮ` is not a Cantor set and which fails
`IsInGeneralPositionFinDimProjections`. -/
theorem zorettiCantorSet_projection_counterexample {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    let H : Submodule ℝ E := Submodule.span ℝ {u}
    Descriptive.IsCantorSet (zorettiCantorSet u v) ∧
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ FiniteDimensional ℝ H ∧ Hᗮ ≠ ⊥ ∧
      ¬ Descriptive.IsCantorSet (Hᗮ.starProjection '' zorettiCantorSet u v) ∧
      ¬ Descriptive.IsCantorSet (Hᗮ.orthogonalProjectionOnto '' zorettiCantorSet u v) ∧
      ¬ IsInGeneralPositionFinDimProjections (zorettiCantorSet u v) := by
  dsimp only
  let H : Submodule ℝ E := Submodule.span ℝ {u}
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hv_orth : v ∈ Hᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [inner_smul_left, huv]
  have hH_bot : H ≠ ⊥ := fun hbot ↦ hu_ne <| by
    have hmem : u ∈ H := Submodule.mem_span_singleton_self u
    rwa [hbot, Submodule.mem_bot] at hmem
  have hH_orth_bot : Hᗮ ≠ ⊥ := fun hbot ↦ hv_ne (by rwa [hbot, Submodule.mem_bot] at hv_orth)
  have hH_top : H ≠ ⊤ := fun htop ↦ hv_ne (inner_self_eq_zero.mp (hv_orth v (htop ▸ trivial)))
  have hCantor := isCantorSet_zorettiCantorSet hu huv
  have hnot_star := not_isCantorSet_starProjection_zorettiCantorSet hv huv
  have hnot_onto := not_isCantorSet_orthogonalProjectionOnto_zorettiCantorSet hv huv
  exact ⟨hCantor, hH_bot, hH_top, inferInstance, hH_orth_bot, hnot_star, hnot_onto, fun hGP ↦
    hnot_onto (hGP.isCantorSet_orthogonalProjectionOnto_image_of_ker hCantor hH_top)⟩

/-- For orthonormal vectors `u, v : E`, `zorettiCantorSet u v` is not in general position with
respect to finite-dimensional projections. -/
theorem not_isInGeneralPositionFinDimProjections_zorettiCantorSet {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ¬ IsInGeneralPositionFinDimProjections (zorettiCantorSet u v) :=
  (zorettiCantorSet_projection_counterexample hu hv huv).2.2.2.2.2.2.2

end ZorettiCantorGraph

/-- Joint positive intended-domain witness on `EuclideanSpace ℝ (Fin N)` (`N ≥ 2`): there exists an
uncountable Cantor set `C : CantorSubsets (EuclideanSpace ℝ (Fin N))` in general position with
respect to all projections, in affine general position, and projecting to a Cantor set onto every
nonzero subspace. -/
theorem exists_cantorSubsets_joint_witness_euclideanSpace {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : CantorSubsets (EuclideanSpace ℝ (Fin N)),
      ¬ (C : Set (EuclideanSpace ℝ (Fin N))).Countable ∧
      IsInGeneralPositionAllProjections (C : Set (EuclideanSpace ℝ (Fin N))) ∧
      IsInAffineGeneralPosition (C : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)), W ≠ ⊥ →
        Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set _)) := by
  obtain ⟨S, hS_cantor, hS_GP⟩ :=
    exists_isCantorSet_and_isInGeneralPositionAllProjections_euclideanSpace hN
  exact ⟨⟨⟨⟨S, hS_cantor.isCompact⟩, hS_cantor.nonempty⟩, hS_cantor⟩,
    hS_cantor.not_countable, hS_GP, hS_GP.isInAffineGeneralPosition,
    fun _ hW ↦ hS_GP.isCantorSet_orthogonalProjectionOnto_image hS_cantor hW⟩

/-- Joint positive intended-domain witness on `lp (fun _ : ℕ ↦ ℝ) 2`: there exists an uncountable
Cantor set `C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)` in general position with respect to all
finite-dimensional projections, in affine general position, and projecting to a Cantor set onto
every nonzero complemented subspace with finite-dimensional kernel. -/
theorem exists_cantorSubsets_joint_witness_lp :
    ∃ C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)).Countable ∧
      IsInGeneralPositionFinDimProjections (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      IsInAffineGeneralPosition (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ∀ (W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) [W.HasOrthogonalProjection],
        W ≠ ⊥ → FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap) →
        Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set _)) := by
  obtain ⟨S, hS_cantor, hS_GP⟩ := exists_isCantorSet_and_isInGeneralPositionFinDimProjections_lp
  exact ⟨⟨⟨⟨S, hS_cantor.isCompact⟩, hS_cantor.nonempty⟩, hS_cantor⟩,
    hS_cantor.not_countable, hS_GP, hS_GP.isInAffineGeneralPosition,
    fun _ _ hW hker ↦ hS_GP.isCantorSet_orthogonalProjectionOnto_image hS_cantor hW hker⟩

/-- Negative separation witness on `EuclideanSpace ℝ (Fin N)` (`N ≥ 2`): Zoretti's Cantor graph
yields `C : CantorSubsets (EuclideanSpace ℝ (Fin N))` and `W ≠ ⊥` such that
`W.orthogonalProjectionOnto '' C` is not a Cantor set and `C` fails general position. -/
theorem exists_cantorSubsets_not_cantor_projection_euclideanSpace {N : ℕ} (hN : 2 ≤ N) :
    ∃ (C : CantorSubsets (EuclideanSpace ℝ (Fin N)))
      (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))),
      W ≠ ⊥ ∧ ¬ Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set _)) ∧
      ¬ IsInGeneralPositionAllProjections (C : Set (EuclideanSpace ℝ (Fin N))) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  let u : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ 1
  let v : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₁ 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)
  obtain ⟨hCantor, -, -, -, hW_bot, -, hnot_onto, hnot_GP⟩ :=
    zorettiCantorSet_projection_counterexample (u := u) (v := v) (horth.1 i₀) (horth.1 i₁)
      (horth.2 hi)
  exact ⟨⟨⟨⟨zorettiCantorSet u v, hCantor.isCompact⟩, hCantor.nonempty⟩, hCantor⟩,
    (Submodule.span ℝ {u})ᗮ, hW_bot, hnot_onto,
    fun hGP ↦ hnot_GP ((isInGeneralPositionFinDimProjections_iff_all _).mpr hGP)⟩

/-- Negative separation witness on `lp (fun _ : ℕ ↦ ℝ) 2`: Zoretti's Cantor graph yields
`C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2)` and a nonzero complemented subspace `W` with
finite-dimensional kernel such that `W.orthogonalProjectionOnto '' C` is not a Cantor set and `C`
fails `IsInGeneralPositionFinDimProjections`. -/
theorem exists_cantorSubsets_not_cantor_projection_lp :
    ∃ (C : CantorSubsets (lp (fun _ : ℕ ↦ ℝ) 2))
      (W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (_ : W.HasOrthogonalProjection),
      W ≠ ⊥ ∧ FiniteDimensional ℝ (LinearMap.ker W.starProjection.toLinearMap) ∧
      ¬ Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set _)) ∧
      ¬ IsInGeneralPositionFinDimProjections (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 1
  obtain ⟨hCantor, -, -, hH_fin, hW_bot, -, hnot_onto, hnot_GP⟩ :=
    zorettiCantorSet_projection_counterexample (u := u) (v := v) (by simp [u, lp.norm_single])
      (by simp [v, lp.norm_single]) (by simp [u, v, lp.inner_single_left])
  let H : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ {u}
  have hker : FiniteDimensional ℝ (LinearMap.ker Hᗮ.starProjection.toLinearMap) := by
    rw [Hᗮ.ker_starProjection, H.orthogonal_orthogonal]; exact hH_fin
  exact ⟨⟨⟨⟨zorettiCantorSet u v, hCantor.isCompact⟩, hCantor.nonempty⟩, hCantor⟩,
    Hᗮ, inferInstance, hW_bot, hker, hnot_onto, hnot_GP⟩

/-- Dimension-`1` sharpness witness: on `EuclideanSpace ℝ (Fin 1)`, every Cantor subset projects to
a Cantor set onto every nonzero subspace `W ≠ ⊥`, showing `2 ≤ N` is sharp for Zoretti's
phenomenon. -/
theorem forall_isCantorSet_orthogonalProjectionOnto_euclideanSpace_one
    (C : CantorSubsets (EuclideanSpace ℝ (Fin 1)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) (hW : W ≠ ⊥) :
    Descriptive.IsCantorSet (W.orthogonalProjectionOnto '' (C : Set _)) := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  have hpos : 1 ≤ Module.finrank ℝ W := Module.finrank_pos
  have hle : Module.finrank ℝ W ≤ 1 := W.finrank_le.trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
  have hbot : Wᗮ = ⊥ := htop ▸ eq_bot_iff.mpr fun y hy ↦ inner_self_eq_zero.mp (hy y trivial)
  rw [isCantorSet_orthogonalProjectionOnto_image_iff]
  have hid : (W.starProjection : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = id :=
    funext fun x ↦ by
      have hmem : x - W.starProjection x ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem; exact hmem.symm
  rw [hid, Set.image_id]
  exact C.isCantorSet

end Papers.arxiv_2104_10495
