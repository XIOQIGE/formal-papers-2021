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

public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.Dimension

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# General Position with Respect to Orthogonal Projections

This module formalizes Section 3 (Definition 3.1, Remark 3.2, and Definition 3.6,
`main.tex:274–428`) of Olga Frolkina, *Most Cantor sets in $\mathbb{R}^N$ are in general position
with respect to all projections* (`arXiv:2104.10495v2`, `main.tex`):

1. **Orthogonal projection fibers** (`Papers.arxiv_2104_10495.projectionFiber`,
   `Papers.arxiv_2104_10495.nondegenerateProjectionFibers`,
   `Papers.arxiv_2104_10495.nondegenerateProjectionFibersEquiv`):
   projection fibers, partition laws, nontrivial fibers, and bijection with projected points.
2. **General position with respect to projections**
   (`Papers.arxiv_2104_10495.IsInGeneralPositionWrt`,
   `Papers.arxiv_2104_10495.IsInGeneralPositionAllProjections`,
   `Papers.arxiv_2104_10495.IsInGeneralPositionFinDimProjections`):
   fiber finiteness, simplex bounds and characterizations, fiber-indexed sum bound, and global
   predicates on `ℝ^N` and `ℓ₂`.
3. **Machine-checked verification of Remark 3.2 (Cobb 1994, p. 127)**
   (`Papers.arxiv_2104_10495.HasLiteralPointFiberSumBound`,
   `Papers.arxiv_2104_10495.not_forall_hasLiteralPointFiberSumBound_of_nontrivial`):
   disproof of the unweighted point-indexed sum
   `∑ᶠ A ∈ M, ((projectionFiber H M A).ncard - 1) ≤ Module.finrank ℝ H` (`main.tex:308–334`) on
   every nontrivial `M` when `2 ≤ Module.rank ℝ E`.
4. **Affine general position and implication from projection general position**
   (`Papers.arxiv_2104_10495.IsInAffineGeneralPosition`,
   `Papers.arxiv_2104_10495.IsInGeneralPositionFinDimProjections.isInAffineGeneralPosition`):
   specializations on `ℝ^N` and `ℓ₂`, equivalence with `EuclideanSpace.InGeneralPosition`, proof of
   `main.tex:427–428`, and nontrivial witnesses.

## Main declarations (all in `namespace Papers.arxiv_2104_10495`)

- `projectionFiber`, `projectionFiber_def`, `mem_projectionFiber_iff`,
  `mem_projectionFiber_iff_starProjection`, `mem_projectionFiber_iff_sub_mem`,
  `projectionFiber_eq_inter_preimage`, `projectionFiber_subset`, `self_mem_projectionFiber`,
  `projectionFiber_eq_of_mem`, `disjoint_or_eq_projectionFiber`, `nondegenerateProjectionFibers`,
  `nondegenerateProjectionFibers_def`, `mem_nondegenerateProjectionFibers_iff`,
  `pairwiseDisjoint_nondegenerateProjectionFibers`, `nondegenerateProjectionFibersEquiv`,
  `nondegenerateProjectionFibersEquiv_apply_of_mem`,
  `nondegenerateProjectionFibersEquiv_projectionFiber`,
  `nondegenerateProjectionFibersEquiv_symm_apply_coe`.
- `IsInGeneralPositionWrt`, `isInGeneralPositionWrt_def`, `isInGeneralPositionWrt_iff`,
  `IsInGeneralPositionWrt.finiteDimensional`,
  `IsInGeneralPositionWrt.finite_nondegenerateProjectionFibers`,
  `IsInGeneralPositionWrt.finite_of_mem_nondegenerateProjectionFibers`,
  `IsInGeneralPositionWrt.ncard_le_finrank_add_one`,
  `IsInGeneralPositionWrt.affineIndependent`, `IsInGeneralPositionWrt.finsum_ncard_sub_one_le`,
  `IsInGeneralPositionWrt.finite_projectionFiber`,
  `IsInGeneralPositionWrt.ncard_projectionFiber_le`,
  `IsInGeneralPositionWrt.affineIndependent_projectionFiber`,
  `affineIndependent_iff_finrank_vectorSpan_add_one_eq_ncard`,
  `affineIndependent_iff_finDim_affineSpan_eq_ncard_sub_one`, `IsInGeneralPositionAllProjections`,
  `isInGeneralPositionAllProjections_def`, `isInGeneralPositionAllProjections_iff`,
  `IsInGeneralPositionFinDimProjections`, `isInGeneralPositionFinDimProjections_def`,
  `isInGeneralPositionFinDimProjections_iff`, `isInGeneralPositionFinDimProjections_iff_all`.
- `HasLiteralPointFiberSumBound`, `hasLiteralPointFiberSumBound_def`,
  `hasLiteralPointFiberSumBound_iff`, `rank_euclideanSpace_fin`, `aleph0_le_rank_lp_real`,
  `not_finiteDimensional_lp_real`, `perfectSpace_euclideanSpace_of_one_le`, `perfectSpace_lp_real`,
  `not_forall_hasLiteralPointFiberSumBound_of_nontrivial`,
  `not_forall_hasLiteralPointFiberSumBound_of_isCantorSet`,
  `not_forall_hasLiteralPointFiberSumBound_euclideanSpace`,
  `not_forall_hasLiteralPointFiberSumBound_euclideanSpace_of_isCantorSet`,
  `not_forall_hasLiteralPointFiberSumBound_lp`,
  `not_forall_hasLiteralPointFiberSumBound_lp_of_isCantorSet`.
- `IsInAffineGeneralPosition`, `isInAffineGeneralPosition_def`, `isInAffineGeneralPosition_iff`,
  `isInAffineGeneralPosition_euclideanSpace_iff`,
  `isInAffineGeneralPosition_euclideanSpace_iff_inGeneralPosition`,
  `isInAffineGeneralPosition_lp_iff`,
  `IsInGeneralPositionFinDimProjections.isInAffineGeneralPosition`,
  `IsInGeneralPositionAllProjections.isInAffineGeneralPosition`,
  `IsInGeneralPositionAllProjections.inGeneralPosition_euclideanSpace`,
  `isInGeneralPositionAllProjections_pair_fin_two`, `isInGeneralPositionFinDimProjections_pair_lp`,
  `not_isInGeneralPositionAllProjections_collinear_fin_two`.

## Source correspondence

- `main.tex`:
  - Definition 3.1 (`main.tex:274–306`):
    `projectionFiber`, `nondegenerateProjectionFibers`, `IsInGeneralPositionWrt`,
    `IsInGeneralPositionAllProjections`, `IsInGeneralPositionFinDimProjections`,
    `affineIndependent_iff_finrank_vectorSpan_add_one_eq_ncard`,
    `affineIndependent_iff_finDim_affineSpan_eq_ncard_sub_one`.
  - Remark 3.2 (`main.tex:308–334`):
    `HasLiteralPointFiberSumBound`, `not_forall_hasLiteralPointFiberSumBound_of_nontrivial`,
    `not_forall_hasLiteralPointFiberSumBound_euclideanSpace`,
    `not_forall_hasLiteralPointFiberSumBound_lp`.
  - Definition 3.6 (`main.tex:415–425`):
    `IsInAffineGeneralPosition`, `isInAffineGeneralPosition_euclideanSpace_iff`,
    `isInAffineGeneralPosition_euclideanSpace_iff_inGeneralPosition`,
    `isInAffineGeneralPosition_lp_iff`.
  - Section 3 (`main.tex:427–428`):
    `IsInGeneralPositionFinDimProjections.isInAffineGeneralPosition`,
    `IsInGeneralPositionAllProjections.isInAffineGeneralPosition`.

## Formalization Notes

- Remark 3.2 (`main.tex:308–334`): `HasLiteralPointFiberSumBound` formalizes the unweighted
  point-indexed sum $\sum_{A \in M} (|F(A)| - 1) \le k$ from Cobb (1994, p. 127), and
  `not_forall_hasLiteralPointFiberSumBound_of_nontrivial` verifies that it fails on every nontrivial
  set whenever `2 ≤ Module.rank ℝ E`, confirming the necessity of the fiber-weighted sum in
  Definition 3.1 (`main.tex:301–302`).
-/

public section

namespace Papers.arxiv_2104_10495

open AffineSubspace Filter Function Set Submodule

/-! ### Orthogonal Projection Fibers and Non-Degenerate Fibers -/

section ProjectionFibers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal projection fiber of `M : Set E` through `A : E` along `H : Submodule ℝ E`,
consisting of all `B ∈ M` sharing the same orthogonal projection onto `Hᗮ` as `A`. -/
@[expose] def projectionFiber (H : Submodule ℝ E) [H.HasOrthogonalProjection] (M : Set E) (A : E) :
    Set E :=
  {B ∈ M | Hᗮ.orthogonalProjectionOnto B = Hᗮ.orthogonalProjectionOnto A}

/-- Definitional unfolding of `projectionFiber`. -/
lemma projectionFiber_def (H : Submodule ℝ E) [H.HasOrthogonalProjection] (M : Set E) (A : E) :
    projectionFiber H M A =
      {B ∈ M | Hᗮ.orthogonalProjectionOnto B = Hᗮ.orthogonalProjectionOnto A} := rfl

/-- Membership characterization for `projectionFiber`. -/
@[simp, grind =]
theorem mem_projectionFiber_iff (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    {M : Set E} {A B : E} :
    B ∈ projectionFiber H M A ↔
      B ∈ M ∧ Hᗮ.orthogonalProjectionOnto B = Hᗮ.orthogonalProjectionOnto A := Iff.rfl

/-- Characterization of `projectionFiber` via `Hᗮ.starProjection`. -/
theorem mem_projectionFiber_iff_starProjection (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    {M : Set E} {A B : E} :
    B ∈ projectionFiber H M A ↔ B ∈ M ∧ Hᗮ.starProjection B = Hᗮ.starProjection A := by
  rw [mem_projectionFiber_iff, ← Subtype.coe_inj, coe_orthogonalProjectionOnto_apply,
    coe_orthogonalProjectionOnto_apply]

/-- A point `B` lies in `projectionFiber H M A` if and only if `B ∈ M` and `B - A ∈ H`. -/
theorem mem_projectionFiber_iff_sub_mem (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    {M : Set E} {A B : E} : B ∈ projectionFiber H M A ↔ B ∈ M ∧ B - A ∈ H := by
  rw [mem_projectionFiber_iff, and_congr_right_iff]
  intro _
  rw [← sub_eq_zero, ← map_sub, orthogonalProjectionOnto_eq_zero_iff, H.orthogonal_orthogonal]

/-- Expression of `projectionFiber H M A` as an intersection with a point preimage. -/
theorem projectionFiber_eq_inter_preimage (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) (A : E) :
    projectionFiber H M A =
      M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {Hᗮ.orthogonalProjectionOnto A} := by ext B; simp

/-- Every projection fiber of `M` is a subset of `M`. -/
theorem projectionFiber_subset (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    {M : Set E} {A : E} : projectionFiber H M A ⊆ M := fun _ hB ↦ hB.1

/-- Any point `A ∈ M` belongs to its own projection fiber `projectionFiber H M A`. -/
theorem self_mem_projectionFiber (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    {M : Set E} {A : E} (hA : A ∈ M) : A ∈ projectionFiber H M A := ⟨hA, rfl⟩

/-- Any point `B` in `projectionFiber H M A` determines the same fiber. -/
theorem projectionFiber_eq_of_mem (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    {M : Set E} {A B : E} (hB : B ∈ projectionFiber H M A) :
    projectionFiber H M B = projectionFiber H M A := by ext C; simp [hB.2]

/-- Any two projection fibers of `M` along `H` are either disjoint or equal. -/
theorem disjoint_or_eq_projectionFiber (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) (A B : E) :
    Disjoint (projectionFiber H M A) (projectionFiber H M B) ∨
      projectionFiber H M A = projectionFiber H M B := by
  by_cases h : Hᗮ.orthogonalProjectionOnto A = Hᗮ.orthogonalProjectionOnto B
  · right; ext C; simp [h]
  · left; rw [Set.disjoint_left]; exact fun C hCA hCB ↦ h (hCA.2.symm.trans hCB.2)

/-- The set of all non-degenerate (at least two-point) projection fibers of `M` along `H`. -/
@[expose] def nondegenerateProjectionFibers (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) : Set (Set E) :=
  {F : Set E | (∃ A ∈ M, F = projectionFiber H M A) ∧ F.Nontrivial}

/-- Definitional unfolding of `nondegenerateProjectionFibers`. -/
lemma nondegenerateProjectionFibers_def (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) :
    nondegenerateProjectionFibers H M =
      {F : Set E | (∃ A ∈ M, F = projectionFiber H M A) ∧ F.Nontrivial} := rfl

/-- Membership characterization for `nondegenerateProjectionFibers`. -/
@[simp, grind =]
theorem mem_nondegenerateProjectionFibers_iff (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    {M : Set E} {F : Set E} :
    F ∈ nondegenerateProjectionFibers H M ↔
      (∃ A ∈ M, F = projectionFiber H M A) ∧ F.Nontrivial := Iff.rfl

/-- Distinct non-degenerate projection fibers of `M` along `H` are pairwise disjoint. -/
theorem pairwiseDisjoint_nondegenerateProjectionFibers (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] (M : Set E) :
    (nondegenerateProjectionFibers H M).PairwiseDisjoint id := by
  rintro F₁ ⟨⟨A₁, -, rfl⟩, -⟩ F₂ ⟨⟨A₂, -, rfl⟩, -⟩ hne
  exact (disjoint_or_eq_projectionFiber H M A₁ A₂).resolve_right hne

/-- Canonical bijection between `nondegenerateProjectionFibers H M` and non-degenerate projected
points in `Hᗮ.orthogonalProjectionOnto '' M`. -/
noncomputable def nondegenerateProjectionFibersEquiv (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] (M : Set E) :
    nondegenerateProjectionFibers H M ≃
      {y ∈ Hᗮ.orthogonalProjectionOnto '' M |
        (M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {y}).Nontrivial} where
  toFun F :=
    ⟨Hᗮ.orthogonalProjectionOnto F.2.2.nonempty.some,
      by
        obtain ⟨A₀, -, hF_eq⟩ := F.2.1
        have hmem : ∀ z : E, z ∈ F.1 → z ∈ projectionFiber H M A₀ := fun z hz ↦ by
          rw [← hF_eq]; exact hz
        exact ⟨F.2.2.nonempty.some, (hmem _ F.2.2.nonempty.some_mem).1, rfl⟩,
      by
        obtain ⟨A₀, -, hF_eq⟩ := F.2.1
        have hiff : ∀ z : E, z ∈ F.1 ↔ z ∈ projectionFiber H M A₀ := fun z ↦ by rw [← hF_eq]
        have hAF := (hiff _).mp F.2.2.nonempty.some_mem
        rw [show M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹'
            {Hᗮ.orthogonalProjectionOnto F.2.2.nonempty.some} = F.1 from by
          ext x
          rw [hiff, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_projectionFiber_iff, hAF.2]]
        exact F.2.2⟩
  invFun y :=
    ⟨M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {y.1},
      by
        obtain ⟨A, hAM, hAy⟩ := y.2.1
        exact ⟨A, hAM, by rw [projectionFiber_eq_inter_preimage, hAy]⟩,
      y.2.2⟩
  left_inv F := by
    apply Subtype.ext; dsimp only; obtain ⟨A₀, -, hF_eq⟩ := F.2.1
    have hiff : ∀ z : E, z ∈ F.1 ↔ z ∈ projectionFiber H M A₀ := fun z ↦ by rw [← hF_eq]
    have hAF := (hiff _).mp F.2.2.nonempty.some_mem
    ext x; rw [hiff, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_projectionFiber_iff, hAF.2]
  right_inv y := by apply Subtype.ext; dsimp only; exact y.2.2.nonempty.some_mem.2

/-- Any point `A ∈ F` evaluates `nondegenerateProjectionFibersEquiv H M F` to
`Hᗮ.orthogonalProjectionOnto A`. -/
theorem nondegenerateProjectionFibersEquiv_apply_of_mem (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] {M : Set E} {F : nondegenerateProjectionFibers H M} {A : E}
    (hA : A ∈ (F : Set E)) :
    ((nondegenerateProjectionFibersEquiv H M F :
      {y ∈ Hᗮ.orthogonalProjectionOnto '' M |
        (M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {y}).Nontrivial}) : Hᗮ) =
      Hᗮ.orthogonalProjectionOnto A := by
  dsimp only [nondegenerateProjectionFibersEquiv]; obtain ⟨A₀, -, hF_eq⟩ := F.2.1
  have hmem : ∀ z : E, z ∈ F.1 → z ∈ projectionFiber H M A₀ := fun z hz ↦ by
    rw [← hF_eq]; exact hz
  exact (hmem _ F.2.2.nonempty.some_mem).2.trans (hmem _ hA).2.symm

/-- Evaluation of `nondegenerateProjectionFibersEquiv H M` on a concrete non-degenerate fiber. -/
@[simp]
theorem nondegenerateProjectionFibersEquiv_projectionFiber (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] {M : Set E} {A : E} (hA : A ∈ M)
    (hnt : (projectionFiber H M A).Nontrivial) :
    ((nondegenerateProjectionFibersEquiv H M ⟨projectionFiber H M A, ⟨A, hA, rfl⟩, hnt⟩ :
      {y ∈ Hᗮ.orthogonalProjectionOnto '' M |
        (M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {y}).Nontrivial}) : Hᗮ) =
      Hᗮ.orthogonalProjectionOnto A :=
  nondegenerateProjectionFibersEquiv_apply_of_mem H (self_mem_projectionFiber H hA)

/-- Underlying set of `(nondegenerateProjectionFibersEquiv H M).symm y`. -/
@[simp, grind =]
theorem nondegenerateProjectionFibersEquiv_symm_apply_coe (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] (M : Set E)
    (y : {y ∈ Hᗮ.orthogonalProjectionOnto '' M |
      (M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {y}).Nontrivial}) :
    (((nondegenerateProjectionFibersEquiv H M).symm y :
      nondegenerateProjectionFibers H M) : Set E) =
      M ∩ Hᗮ.orthogonalProjectionOnto ⁻¹' {y.1} := by
  ext x; exact Iff.rfl

end ProjectionFibers

/-! ### General Position with Respect to Projections -/

section GeneralPositionWrt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `M : Set E` is in general position with respect to the projection along
`H : Submodule ℝ E` (`IsInGeneralPositionWrt H M`) if `H` is finite-dimensional,
`nondegenerateProjectionFibers H M` is finite, every non-degenerate fiber `F` is finite with
`F.ncard ≤ Module.finrank ℝ H + 1` and `AffineIndependent ℝ ((↑) : F → E)`, and
`∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) ≤ Module.finrank ℝ H`. -/
@[expose] def IsInGeneralPositionWrt (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) : Prop :=
  FiniteDimensional ℝ H ∧ (nondegenerateProjectionFibers H M).Finite ∧
  (∀ F ∈ nondegenerateProjectionFibers H M,
    F.Finite ∧ F.ncard ≤ Module.finrank ℝ H + 1 ∧ AffineIndependent ℝ ((↑) : F → E)) ∧
  ∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) ≤ Module.finrank ℝ H

/-- Definitional unfolding of `IsInGeneralPositionWrt`. -/
lemma isInGeneralPositionWrt_def (H : Submodule ℝ E) [H.HasOrthogonalProjection] (M : Set E) :
    IsInGeneralPositionWrt H M =
      (FiniteDimensional ℝ H ∧ (nondegenerateProjectionFibers H M).Finite ∧
      (∀ F ∈ nondegenerateProjectionFibers H M,
        F.Finite ∧ F.ncard ≤ Module.finrank ℝ H + 1 ∧ AffineIndependent ℝ ((↑) : F → E)) ∧
      ∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) ≤ Module.finrank ℝ H) := rfl

/-- Characterization of `IsInGeneralPositionWrt`. -/
@[simp, grind =]
theorem isInGeneralPositionWrt_iff (H : Submodule ℝ E) [H.HasOrthogonalProjection] (M : Set E) :
    IsInGeneralPositionWrt H M ↔
      FiniteDimensional ℝ H ∧ (nondegenerateProjectionFibers H M).Finite ∧
      (∀ F ∈ nondegenerateProjectionFibers H M,
        F.Finite ∧ F.ncard ≤ Module.finrank ℝ H + 1 ∧ AffineIndependent ℝ ((↑) : F → E)) ∧
      ∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) ≤ Module.finrank ℝ H := Iff.rfl

/-- Extract finite-dimensionality of `H` from `IsInGeneralPositionWrt H M`. -/
theorem IsInGeneralPositionWrt.finiteDimensional {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M) :
    FiniteDimensional ℝ H := hM.1

/-- Extract finiteness of `nondegenerateProjectionFibers H M` from
`IsInGeneralPositionWrt H M`. -/
theorem IsInGeneralPositionWrt.finite_nondegenerateProjectionFibers {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M) :
    (nondegenerateProjectionFibers H M).Finite := hM.2.1

/-- Every non-degenerate fiber of `M` along `H` is finite under
`IsInGeneralPositionWrt H M`. -/
theorem IsInGeneralPositionWrt.finite_of_mem_nondegenerateProjectionFibers {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M)
    {F : Set E} (hF : F ∈ nondegenerateProjectionFibers H M) : F.Finite := (hM.2.2.1 F hF).1

/-- Every non-degenerate fiber of `M` along `H` has cardinality at most
`Module.finrank ℝ H + 1`. -/
theorem IsInGeneralPositionWrt.ncard_le_finrank_add_one {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M)
    {F : Set E} (hF : F ∈ nondegenerateProjectionFibers H M) :
    F.ncard ≤ Module.finrank ℝ H + 1 := (hM.2.2.1 F hF).2.1

/-- Every non-degenerate fiber of `M` along `H` is affinely independent. -/
theorem IsInGeneralPositionWrt.affineIndependent {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M)
    {F : Set E} (hF : F ∈ nondegenerateProjectionFibers H M) :
    AffineIndependent ℝ ((↑) : F → E) := (hM.2.2.1 F hF).2.2

/-- Extract the fiber-indexed sum bound from `IsInGeneralPositionWrt H M`. -/
theorem IsInGeneralPositionWrt.finsum_ncard_sub_one_le {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M) :
    ∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) ≤ Module.finrank ℝ H := hM.2.2.2

private theorem mem_nondegenerateProjectionFibers_of_nontrivial {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} {A : E} (hnt : (projectionFiber H M A).Nontrivial) :
    projectionFiber H M A ∈ nondegenerateProjectionFibers H M := by
  obtain ⟨B, hB⟩ := hnt.nonempty
  exact ⟨⟨B, hB.1, (projectionFiber_eq_of_mem H hB).symm⟩, hnt⟩

/-- Under `IsInGeneralPositionWrt H M`, every fiber `projectionFiber H M A` is finite. -/
theorem IsInGeneralPositionWrt.finite_projectionFiber {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M) (A : E) :
    (projectionFiber H M A).Finite :=
  (projectionFiber H M A).subsingleton_or_nontrivial.elim (·.finite)
    (fun hnt ↦ hM.finite_of_mem_nondegenerateProjectionFibers
      (mem_nondegenerateProjectionFibers_of_nontrivial hnt))

/-- Under `IsInGeneralPositionWrt H M`, every fiber has cardinality
`≤ Module.finrank ℝ H + 1`. -/
theorem IsInGeneralPositionWrt.ncard_projectionFiber_le {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M) (A : E) :
    (projectionFiber H M A).ncard ≤ Module.finrank ℝ H + 1 :=
  (projectionFiber H M A).subsingleton_or_nontrivial.elim
    (fun hsub ↦ by
      have : Finite (projectionFiber H M A) := hsub.finite
      exact (Set.ncard_le_one_iff_subsingleton.mpr hsub).trans (Nat.le_add_left 1 _))
    (fun hnt ↦ hM.ncard_le_finrank_add_one (mem_nondegenerateProjectionFibers_of_nontrivial hnt))

/-- Under `IsInGeneralPositionWrt H M`, every fiber is affinely independent. -/
theorem IsInGeneralPositionWrt.affineIndependent_projectionFiber {H : Submodule ℝ E}
    [H.HasOrthogonalProjection] {M : Set E} (hM : IsInGeneralPositionWrt H M) (A : E) :
    AffineIndependent ℝ ((↑) : projectionFiber H M A → E) :=
  (projectionFiber H M A).subsingleton_or_nontrivial.elim
    (fun hsub ↦ by
      have : Subsingleton (projectionFiber H M A) := ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
      exact affineIndependent_of_subsingleton ℝ _)
    (fun hnt ↦ hM.affineIndependent (mem_nondegenerateProjectionFibers_of_nontrivial hnt))

end GeneralPositionWrt

section SimplexVertices

/-- A finite nonempty set `F : Set E` is affinely independent over `ℝ` if and only if
`Module.finrank ℝ (vectorSpan ℝ F) + 1 = F.ncard`. -/
theorem affineIndependent_iff_finrank_vectorSpan_add_one_eq_ncard
    {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) :
    AffineIndependent ℝ ((↑) : F → E) ↔ Module.finrank ℝ (vectorSpan ℝ F) + 1 = F.ncard := by
  have hft := hF_fin.fintype
  have hpos : 0 < F.ncard := hF_ne.ncard_pos hF_fin
  have hcard : Fintype.card F = (F.ncard - 1) + 1 := by rw [Set.fintypeCard_eq_ncard]; omega
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ ((↑) : F → E) hcard, Subtype.range_coe]; omega

/-- A finite nonempty set `F : Set E` is affinely independent over `ℝ` if and only if the affine
span of `F` has finite dimension `F.ncard - 1`. -/
theorem affineIndependent_iff_finDim_affineSpan_eq_ncard_sub_one
    {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) :
    AffineIndependent ℝ ((↑) : F → E) ↔
      (affineSpan ℝ F).finDim = ((F.ncard - 1 : ℕ) : WithBot ℕ) := by
  have hne : affineSpan ℝ F ≠ ⊥ := by
    rw [← AffineSubspace.nonempty_iff_ne_bot, affineSpan_nonempty]; exact hF_ne
  rw [affineIndependent_iff_finrank_vectorSpan_add_one_eq_ncard hF_fin hF_ne,
    AffineSubspace.finDim_eq_finrank hne, direction_affineSpan]
  have hpos : 0 < F.ncard := hF_ne.ncard_pos hF_fin
  refine ⟨fun h ↦ by rw [show Module.finrank ℝ (vectorSpan ℝ F) = F.ncard - 1 by omega],
    fun h ↦ ?_⟩
  have heq : Module.finrank ℝ (vectorSpan ℝ F) = F.ncard - 1 := by
    exact_mod_cast WithBot.coe_injective h
  omega

end SimplexVertices

section GlobalProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `M : Set E` of a finite-dimensional real inner product space `E` is in general
position with respect to all projections if it is in general position with respect to every nonzero
proper subspace `H : Submodule ℝ E`. -/
@[expose] def IsInGeneralPositionAllProjections [FiniteDimensional ℝ E] (M : Set E) : Prop :=
  ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → IsInGeneralPositionWrt H M

/-- Definitional unfolding of `IsInGeneralPositionAllProjections`. -/
lemma isInGeneralPositionAllProjections_def [FiniteDimensional ℝ E] (M : Set E) :
    IsInGeneralPositionAllProjections M =
      ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → IsInGeneralPositionWrt H M := rfl

/-- Characterization of `IsInGeneralPositionAllProjections`. -/
@[simp, grind =]
theorem isInGeneralPositionAllProjections_iff [FiniteDimensional ℝ E] (M : Set E) :
    IsInGeneralPositionAllProjections M ↔
      ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → IsInGeneralPositionWrt H M := Iff.rfl

/-- A subset `M : Set E` of a real inner product space `E` is in general position with respect to
finite-dimensional projections if it is in general position with respect to every nonzero proper
finite-dimensional subspace `H : Submodule ℝ E`. -/
@[expose] def IsInGeneralPositionFinDimProjections (M : Set E) : Prop :=
  ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → ∀ [FiniteDimensional ℝ H], IsInGeneralPositionWrt H M

/-- Definitional unfolding of `IsInGeneralPositionFinDimProjections`. -/
lemma isInGeneralPositionFinDimProjections_def (M : Set E) :
    IsInGeneralPositionFinDimProjections M =
      ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → ∀ [FiniteDimensional ℝ H],
        IsInGeneralPositionWrt H M := rfl

/-- Characterization of `IsInGeneralPositionFinDimProjections`. -/
@[simp, grind =]
theorem isInGeneralPositionFinDimProjections_iff (M : Set E) :
    IsInGeneralPositionFinDimProjections M ↔
      ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → ∀ [FiniteDimensional ℝ H],
        IsInGeneralPositionWrt H M := Iff.rfl

/-- Over a finite-dimensional real inner product space, `IsInGeneralPositionFinDimProjections`
is equivalent to `IsInGeneralPositionAllProjections`. -/
theorem isInGeneralPositionFinDimProjections_iff_all [FiniteDimensional ℝ E] (M : Set E) :
    IsInGeneralPositionFinDimProjections M ↔ IsInGeneralPositionAllProjections M :=
  ⟨fun h H hbot htop ↦ h H hbot htop, fun h H hbot htop _ ↦ h H hbot htop⟩

end GlobalProjections

/-! ### Literal Point-Indexed Fiber Sum Counterexample -/

section LiteralPointSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Literal point-indexed fiber sum bound `∑ᶠ A ∈ M, ((projectionFiber H M A).ncard - 1) ≤`
`Module.finrank ℝ H`, guarded by finite-dimensionality of `H`, finiteness of fibers, and
finiteness of the set of points in `M` with non-degenerate fibers. -/
@[expose] def HasLiteralPointFiberSumBound (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) : Prop :=
  FiniteDimensional ℝ H ∧ {A ∈ M | (projectionFiber H M A).Nontrivial}.Finite ∧
  (∀ A ∈ M, (projectionFiber H M A).Finite) ∧
  ∑ᶠ A ∈ M, ((projectionFiber H M A).ncard - 1) ≤ Module.finrank ℝ H

/-- Definitional unfolding of `HasLiteralPointFiberSumBound`. -/
lemma hasLiteralPointFiberSumBound_def (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) :
    HasLiteralPointFiberSumBound H M =
      (FiniteDimensional ℝ H ∧ {A ∈ M | (projectionFiber H M A).Nontrivial}.Finite ∧
      (∀ A ∈ M, (projectionFiber H M A).Finite) ∧
      ∑ᶠ A ∈ M, ((projectionFiber H M A).ncard - 1) ≤ Module.finrank ℝ H) := rfl

/-- Characterization of `HasLiteralPointFiberSumBound`. -/
@[simp, grind =]
theorem hasLiteralPointFiberSumBound_iff (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (M : Set E) :
    HasLiteralPointFiberSumBound H M ↔
      FiniteDimensional ℝ H ∧ {A ∈ M | (projectionFiber H M A).Nontrivial}.Finite ∧
      (∀ A ∈ M, (projectionFiber H M A).Finite) ∧
      ∑ᶠ A ∈ M, ((projectionFiber H M A).ncard - 1) ≤ Module.finrank ℝ H := Iff.rfl

end LiteralPointSum

/-! ### Rank and Perfection Helpers for `EuclideanSpace` and `ℓ₂` -/

section AmbientSpaces

/-- The vector-space rank of `EuclideanSpace ℝ (Fin N)` over `ℝ` equals `N`. -/
theorem rank_euclideanSpace_fin (N : ℕ) : Module.rank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]

/-- The vector-space rank of `lp (fun _ : ℕ ↦ ℝ) 2` over `ℝ` is at least `ℵ₀`. -/
theorem aleph0_le_rank_lp_real :
    Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hcoord := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i) hsum
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, lp.coeFn_single] at hcoord
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj.symm, mul_zero])
      (fun hni ↦ (hni hi).elim), Pi.single_eq_same, mul_one] at hcoord
    exact hcoord
  simpa only [Cardinal.mk_nat] using he.cardinal_le_rank

/-- `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_real : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  fun _ ↦ (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).not_ge aleph0_le_rank_lp_real

/-- `EuclideanSpace ℝ (Fin N)` is a perfect topological space whenever `1 ≤ N`. -/
theorem perfectSpace_euclideanSpace_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    PerfectSpace (EuclideanSpace ℝ (Fin N)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h⟩⟩
  infer_instance

/-- `lp (fun _ : ℕ ↦ ℝ) 2` is a perfect topological space. -/
theorem perfectSpace_lp_real : PerfectSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ by
    simpa using congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h⟩⟩
  infer_instance

end AmbientSpaces

section LiteralPointSumDisproof

private lemma nontrivial_of_isCantorSet {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : Descriptive.IsCantorSet M) : M.Nontrivial := by
  obtain ⟨x, hx⟩ := hM.nonempty
  obtain ⟨y, ⟨-, hy⟩, hyx⟩ := preperfect_iff_nhds.mp hM.preperfect x hx Set.univ Filter.univ_mem
  exact ⟨x, hx, y, hy, hyx.symm⟩

/-- Whenever `2 ≤ Module.rank ℝ E`, no set `M : Set E` with at least two points satisfies
`HasLiteralPointFiberSumBound H M` for every nonzero proper finite-dimensional subspace `H`. -/
theorem not_forall_hasLiteralPointFiberSumBound_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : (2 : Cardinal) ≤ Module.rank ℝ E) {M : Set E} (hM : M.Nontrivial) :
    ¬ ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → ∀ [FiniteDimensional ℝ H],
      HasLiteralPointFiberSumBound H M := by
  intro hall
  obtain ⟨x, hx, y, hy, hxy⟩ := hM
  let H : Submodule ℝ E := ℝ ∙ (y - x)
  have hv : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hH_bot : H ≠ ⊥ := fun hbot ↦ hv <| by
    have hmem : y - x ∈ H := Submodule.mem_span_singleton_self _
    rwa [hbot, Submodule.mem_bot] at hmem
  have hfin_H : Module.finrank ℝ H = 1 := finrank_span_singleton hv
  have hH_top : H ≠ ⊤ := fun htop ↦ by
    have hrank : Module.rank ℝ E = (1 : Cardinal) := by
      calc Module.rank ℝ E = Module.rank ℝ (⊤ : Submodule ℝ E) := (rank_top ℝ E).symm
        _ = Module.rank ℝ H := by rw [htop]
        _ = (Module.finrank ℝ H : Cardinal) := (Module.finrank_eq_rank ℝ H).symm
        _ = 1 := by rw [hfin_H, Nat.cast_one]
    rw [hrank] at hE; norm_num at hE
  obtain ⟨_, hsupp_fin, hfib_fin, hsum_le⟩ := hall H hH_bot hH_top
  have hx_mem : x ∈ projectionFiber H M x := self_mem_projectionFiber H hx
  have hy_mem : y ∈ projectionFiber H M x :=
    (mem_projectionFiber_iff_sub_mem H).mpr ⟨hy, Submodule.mem_span_singleton_self _⟩
  have hcard_x : 2 ≤ (projectionFiber H M x).ncard := by
    rw [← Set.ncard_pair hxy]
    exact Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> assumption) (hfib_fin x hx)
  have hcard_y : 2 ≤ (projectionFiber H M y).ncard := by
    rwa [projectionFiber_eq_of_mem H hy_mem]
  let f : E → ℕ := fun A ↦ (projectionFiber H M A).ncard - 1
  have hsupp_sub : M ∩ Function.support f ⊆ {A ∈ M | (projectionFiber H M A).Nontrivial} := by
    rintro A ⟨hAM, hne⟩; refine ⟨hAM, (Set.one_lt_ncard_iff_nontrivial_and_finite.mp ?_).1⟩
    change (projectionFiber H M A).ncard - 1 ≠ 0 at hne; omega
  have hsum_eq := finsum_mem_add_sdiff'
    (by rintro z (rfl | rfl) <;> assumption : ({x, y} : Set E) ⊆ M)
    (hsupp_fin.subset hsupp_sub)
  have hpair_ge : 2 ≤ ∑ᶠ A ∈ ({x, y} : Set E), f A := by
    rw [finsum_mem_pair hxy]; dsimp [f]; omega
  have hle1 : ∑ᶠ A ∈ M, f A ≤ 1 := hfin_H ▸ hsum_le
  omega

/-- No Cantor set (`Descriptive.IsCantorSet M`) in a real inner product space of rank at least `2`
satisfies `HasLiteralPointFiberSumBound H M` for all nonzero proper finite-dimensional `H`. -/
theorem not_forall_hasLiteralPointFiberSumBound_of_isCantorSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : (2 : Cardinal) ≤ Module.rank ℝ E) {M : Set E} (hM : Descriptive.IsCantorSet M) :
    ¬ ∀ H : Submodule ℝ E, H ≠ ⊥ → H ≠ ⊤ → ∀ [FiniteDimensional ℝ H],
      HasLiteralPointFiberSumBound H M :=
  not_forall_hasLiteralPointFiberSumBound_of_nontrivial hE (nontrivial_of_isCantorSet hM)

/-- On `EuclideanSpace ℝ (Fin N)` with `2 ≤ N`, no nontrivial set `M` satisfies
`HasLiteralPointFiberSumBound H M` for all nonzero proper subspaces `H`. -/
theorem not_forall_hasLiteralPointFiberSumBound_euclideanSpace
    {N : ℕ} (hN : 2 ≤ N) {M : Set (EuclideanSpace ℝ (Fin N))} (hM : M.Nontrivial) :
    ¬ ∀ H : Submodule ℝ (EuclideanSpace ℝ (Fin N)), H ≠ ⊥ → H ≠ ⊤ →
      HasLiteralPointFiberSumBound H M := fun hall ↦
  not_forall_hasLiteralPointFiberSumBound_of_nontrivial
    (by rw [rank_euclideanSpace_fin]; exact_mod_cast hN) hM (fun H hb ht _ ↦ hall H hb ht)

/-- On `EuclideanSpace ℝ (Fin N)` with `2 ≤ N`, no Cantor set `M` satisfies
`HasLiteralPointFiberSumBound H M` for all nonzero proper subspaces `H`. -/
theorem not_forall_hasLiteralPointFiberSumBound_euclideanSpace_of_isCantorSet
    {N : ℕ} (hN : 2 ≤ N) {M : Set (EuclideanSpace ℝ (Fin N))} (hM : Descriptive.IsCantorSet M) :
    ¬ ∀ H : Submodule ℝ (EuclideanSpace ℝ (Fin N)), H ≠ ⊥ → H ≠ ⊤ →
      HasLiteralPointFiberSumBound H M :=
  not_forall_hasLiteralPointFiberSumBound_euclideanSpace hN (nontrivial_of_isCantorSet hM)

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, no nontrivial set `M` satisfies
`HasLiteralPointFiberSumBound H M` for all nonzero proper finite-dimensional subspaces `H`. -/
theorem not_forall_hasLiteralPointFiberSumBound_lp {M : Set (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hM : M.Nontrivial) :
    ¬ ∀ H : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2), H ≠ ⊥ → H ≠ ⊤ → ∀ [FiniteDimensional ℝ H],
      HasLiteralPointFiberSumBound H M :=
  not_forall_hasLiteralPointFiberSumBound_of_nontrivial
    ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans aleph0_le_rank_lp_real) hM

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, no Cantor set `M` satisfies
`HasLiteralPointFiberSumBound H M` for all nonzero proper finite-dimensional subspaces `H`. -/
theorem not_forall_hasLiteralPointFiberSumBound_lp_of_isCantorSet
    {M : Set (lp (fun _ : ℕ ↦ ℝ) 2)} (hM : Descriptive.IsCantorSet M) :
    ¬ ∀ H : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2), H ≠ ⊥ → H ≠ ⊤ → ∀ [FiniteDimensional ℝ H],
      HasLiteralPointFiberSumBound H M :=
  not_forall_hasLiteralPointFiberSumBound_of_isCantorSet
    ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans aleph0_le_rank_lp_real) hM

end LiteralPointSumDisproof

/-! ### Affine General Position and Implication from Projection General Position -/

section AffineGeneralPosition

/-- A subset `M : Set E` is in affine general position (`IsInAffineGeneralPosition M`) if for
every `d : ℕ` with `(d : Cardinal) ≤ Module.rank ℝ E`, every injective `(d + 1)`-tuple of points in
`M` is affinely independent over `ℝ`. -/
@[expose] def IsInAffineGeneralPosition {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Set E) : Prop :=
  ∀ d : ℕ, (d : Cardinal) ≤ Module.rank ℝ E →
    ∀ A : Fin (d + 1) → E, (∀ i, A i ∈ M) → Function.Injective A → AffineIndependent ℝ A

/-- Definitional unfolding of `IsInAffineGeneralPosition`. -/
lemma isInAffineGeneralPosition_def {E : Type*} [AddCommGroup E] [Module ℝ E] (M : Set E) :
    IsInAffineGeneralPosition M =
      ∀ d : ℕ, (d : Cardinal) ≤ Module.rank ℝ E →
        ∀ A : Fin (d + 1) → E, (∀ i, A i ∈ M) → Function.Injective A → AffineIndependent ℝ A := rfl

/-- Characterization of `IsInAffineGeneralPosition`. -/
@[simp, grind =]
theorem isInAffineGeneralPosition_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (M : Set E) :
    IsInAffineGeneralPosition M ↔
      ∀ d : ℕ, (d : Cardinal) ≤ Module.rank ℝ E →
        ∀ A : Fin (d + 1) → E, (∀ i, A i ∈ M) → Function.Injective A → AffineIndependent ℝ A :=
  Iff.rfl

/-- Characterization of `IsInAffineGeneralPosition` on `EuclideanSpace ℝ (Fin N)`. -/
theorem isInAffineGeneralPosition_euclideanSpace_iff {N : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin N))) :
    IsInAffineGeneralPosition M ↔
      ∀ d ≤ N, ∀ A : Fin (d + 1) → EuclideanSpace ℝ (Fin N),
        (∀ i, A i ∈ M) → Function.Injective A → AffineIndependent ℝ A := by
  simp [isInAffineGeneralPosition_iff, rank_euclideanSpace_fin]

/-- Equivalence between `IsInAffineGeneralPosition M` on `EuclideanSpace ℝ (Fin N)` and
`EuclideanSpace.InGeneralPosition ((↑) : M → EuclideanSpace ℝ (Fin N))`. -/
theorem isInAffineGeneralPosition_euclideanSpace_iff_inGeneralPosition {N : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin N))) :
    IsInAffineGeneralPosition M ↔
      EuclideanSpace.InGeneralPosition ((↑) : M → EuclideanSpace ℝ (Fin N)) := by
  rw [isInAffineGeneralPosition_euclideanSpace_iff, EuclideanSpace.inGeneralPosition_iff]
  refine ⟨fun hM s hs ↦ ?_, fun hGP d hd A hAM hAinj ↦ ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have : Subsingleton (∅ : Finset M) := ⟨fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
      exact affineIndependent_of_subsingleton ℝ _
    · have hpos : 0 < s.card := Finset.card_pos.mpr hs_ne
      let e : s ≃ Fin (s.card - 1 + 1) :=
        (Fintype.equivFin s).trans (finCongr (by rw [Fintype.card_coe]; omega))
      let A : Fin (s.card - 1 + 1) → EuclideanSpace ℝ (Fin N) := fun k ↦ (e.symm k).1.1
      have hA_aff : AffineIndependent ℝ A :=
        hM (s.card - 1) (by omega) A (fun k ↦ (e.symm k).1.2)
          (Subtype.coe_injective.comp (Subtype.coe_injective.comp e.symm.injective))
      have hcomp : (fun i : s ↦ (i.1 : EuclideanSpace ℝ (Fin N))) = A ∘ e := by ext i; simp [A]
      rw [hcomp]; exact (affineIndependent_equiv e).mpr hA_aff
  · let f : Fin (d + 1) → M := fun i ↦ ⟨A i, hAM i⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ hAinj (congr_arg Subtype.val hij)
    let s : Finset M := Finset.univ.image f
    have hs_card : s.card ≤ N + 1 :=
      (Finset.card_image_le.trans (by simp)).trans (Nat.add_le_add_right hd 1)
    let emb : Fin (d + 1) ↪ s :=
      ⟨fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩,
        fun i j hij ↦ hf_inj (Subtype.ext_iff.mp hij)⟩
    exact (hGP s hs_card).comp_embedding emb

/-- Characterization of `IsInAffineGeneralPosition` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isInAffineGeneralPosition_lp_iff (M : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :
    IsInAffineGeneralPosition M ↔
      ∀ (d : ℕ) (A : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2),
        (∀ i, A i ∈ M) → Function.Injective A → AffineIndependent ℝ A :=
  ⟨fun h d A hAM hAinj ↦
    (isInAffineGeneralPosition_iff M).mp h d
      ((Cardinal.natCast_lt_aleph0 (n := d)).le.trans aleph0_le_rank_lp_real) A hAM hAinj,
    fun h d _ A hAM hAinj ↦ h d A hAM hAinj⟩

/-- If `M : Set E` is in general position with respect to all finite-dimensional projections, then
`M` is in affine general position. -/
theorem IsInGeneralPositionFinDimProjections.isInAffineGeneralPosition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Set E}
    (hM : IsInGeneralPositionFinDimProjections M) : IsInAffineGeneralPosition M := by
  intro d hd_rank A hAM hAinj
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := by omega
    subst hd_eq
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact affineIndependent_of_subsingleton ℝ A
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ A 0]
    have : Unique {i : Fin 2 // i ≠ 0} :=
      ⟨⟨⟨1, by decide⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (by
        fin_cases i
        · exact absurd rfl hi
        · rfl)⟩
    rw [linearIndependent_unique_iff]
    exact sub_ne_zero.mpr (hAinj.ne (default : {i : Fin 2 // i ≠ 0}).2)
  · by_contra hnot
    let W : Submodule ℝ E := vectorSpan ℝ (Set.range A)
    have hW_fin : Module.finrank ℝ W ≤ d - 1 :=
      (finrank_vectorSpan_le_iff_not_affineIndependent ℝ A
        (by rw [Fintype.card_fin]; omega)).mpr hnot
    have hW_bot : W ≠ ⊥ := fun hbot ↦ by
      let i₁ : Fin (d + 1) := ⟨1, by omega⟩; let i₀ : Fin (d + 1) := ⟨0, by omega⟩
      have h01 : i₁ ≠ i₀ := fun h ↦ by
        have hv := congr_arg Fin.val h; dsimp [i₁, i₀] at hv; omega
      have hmem : A i₁ - A i₀ ∈ W :=
        vsub_mem_vectorSpan ℝ (Set.mem_range_self i₁) (Set.mem_range_self i₀)
      rw [hbot, Submodule.mem_bot] at hmem; exact sub_ne_zero.mpr (hAinj.ne h01) hmem
    have hW_top : W ≠ ⊤ := fun htop ↦ not_lt_of_ge hd_rank <| by
      calc Module.rank ℝ E = Module.rank ℝ (⊤ : Submodule ℝ E) := (rank_top ℝ E).symm
        _ = Module.rank ℝ W := by rw [htop]
        _ = (Module.finrank ℝ W : Cardinal) := (Module.finrank_eq_rank ℝ W).symm
        _ < (d : Cardinal) := Nat.cast_lt.mpr (by omega)
    have hrange_sub : Set.range A ⊆ projectionFiber W M (A 0) := by
      rintro _ ⟨i, rfl⟩
      exact (mem_projectionFiber_iff_sub_mem W).mpr
        ⟨hAM i, vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)⟩
    have hncard_le : (Set.range A).ncard ≤ Module.finrank ℝ W + 1 :=
      (Set.ncard_le_ncard hrange_sub ((hM W hW_bot hW_top).finite_projectionFiber (A 0))).trans
        ((hM W hW_bot hW_top).ncard_projectionFiber_le (A 0))
    rw [Set.ncard_range_of_injective hAinj, Nat.card_fin] at hncard_le
    omega

/-- In a finite-dimensional real inner product space, general position with respect to all
projections implies affine general position. -/
theorem IsInGeneralPositionAllProjections.isInAffineGeneralPosition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Set E} (hM : IsInGeneralPositionAllProjections M) : IsInAffineGeneralPosition M :=
  ((isInGeneralPositionFinDimProjections_iff_all M).mpr hM).isInAffineGeneralPosition

/-- On `EuclideanSpace ℝ (Fin N)`, `IsInGeneralPositionAllProjections M` implies
`EuclideanSpace.InGeneralPosition ((↑) : M → EuclideanSpace ℝ (Fin N))`. -/
theorem IsInGeneralPositionAllProjections.inGeneralPosition_euclideanSpace
    {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))} (hM : IsInGeneralPositionAllProjections M) :
    EuclideanSpace.InGeneralPosition ((↑) : M → EuclideanSpace ℝ (Fin N)) :=
  (isInAffineGeneralPosition_euclideanSpace_iff_inGeneralPosition M).mp
    hM.isInAffineGeneralPosition

end AffineGeneralPosition

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private theorem isInGeneralPositionFinDimProjections_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E} (hxy : x ≠ y) :
    IsInGeneralPositionFinDimProjections ({x, y} : Set E) := by
  intro H hbot _ _
  have : Nontrivial H := Submodule.nontrivial_iff_ne_bot.mpr hbot
  have hfin_pos : 1 ≤ Module.finrank ℝ H := Module.finrank_pos
  have hfib_sub : ∀ F ∈ nondegenerateProjectionFibers H ({x, y} : Set E), F = ({x, y} : Set E) := by
    rintro F ⟨⟨A, -, rfl⟩, ⟨a, ha, b, hb, hab⟩⟩
    refine Set.Subset.antisymm (projectionFiber_subset H) ?_
    have hxy_mem : x ∈ projectionFiber H ({x, y} : Set E) A ∧
        y ∈ projectionFiber H ({x, y} : Set E) A := by
      rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨ha, hb⟩
      · exact ⟨hb, ha⟩
      · exact absurd rfl hab
    rintro z (rfl | rfl) <;> [exact hxy_mem.1; exact hxy_mem.2]
  refine ⟨inferInstance, (Set.finite_singleton ({x, y} : Set E)).subset hfib_sub, ?_, ?_⟩
  · intro F hF
    have hFeq : F = ({x, y} : Set E) := hfib_sub F hF; subst hFeq
    refine ⟨(Set.finite_singleton y).insert x, by rw [Set.ncard_pair hxy]; omega, ?_⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : ({x, y} : Set E) → E)
      ⟨x, Set.mem_insert x {y}⟩]
    have : Unique {i : ({x, y} : Set E) // i ≠ ⟨x, Set.mem_insert x {y}⟩} :=
      ⟨⟨⟨⟨y, Set.mem_insert_of_mem x rfl⟩, fun h ↦ hxy (congr_arg Subtype.val h).symm⟩⟩,
        fun ⟨⟨z, hz⟩, hzx⟩ ↦ Subtype.ext <| Subtype.ext <| by
          rcases hz with rfl | rfl <;> [exact (hzx rfl).elim; rfl]⟩
    rw [linearIndependent_unique_iff]
    exact sub_ne_zero.mpr (fun h ↦
      (default : {i : ({x, y} : Set E) // i ≠ ⟨x, Set.mem_insert x {y}⟩}).2 (Subtype.ext h))
  · by_cases hmem : ({x, y} : Set E) ∈ nondegenerateProjectionFibers H ({x, y} : Set E)
    · rw [Set.Subset.antisymm (fun F hF ↦ hfib_sub F hF) (Set.singleton_subset_iff.mpr hmem),
        finsum_mem_singleton, Set.ncard_pair hxy]; omega
    · have hcol_eq : nondegenerateProjectionFibers H ({x, y} : Set E) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; exact fun F hF ↦ hmem (hfib_sub F hF ▸ hF)
      rw [hcol_eq, finsum_mem_empty]; omega

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `{0, !₂[1, 0]}` is in general position with
respect to all projections (while violating `HasLiteralPointFiberSumBound`). -/
theorem isInGeneralPositionAllProjections_pair_fin_two :
    IsInGeneralPositionAllProjections ({0, !₂[(1 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (isInGeneralPositionFinDimProjections_iff_all _).mp
    (isInGeneralPositionFinDimProjections_pair fun h ↦ ?_)
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h

/-- Positive witness on `lp (fun _ : ℕ ↦ ℝ) 2`: `{0, lp.single 2 0 (1 : ℝ)}` is in general
position with respect to all finite-dimensional projections. -/
theorem isInGeneralPositionFinDimProjections_pair_lp :
    IsInGeneralPositionFinDimProjections
      ({0, lp.single 2 0 (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  refine isInGeneralPositionFinDimProjections_pair fun h ↦ ?_
  simpa using congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: three collinear points fail
`IsInGeneralPositionAllProjections`. -/
theorem not_isInGeneralPositionAllProjections_collinear_fin_two :
    ¬ IsInGeneralPositionAllProjections
        ({0, !₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hall
  let A : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, !₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]]
  have hAinj : Function.Injective A := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [A] at hij ⊢
    all_goals exact absurd (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij) (by norm_num)
  have haff := hall.isInAffineGeneralPosition 2 (by rw [rank_euclideanSpace_fin]) A
    (fun i ↦ by fin_cases i <;> simp [A]) hAinj
  have h012 : A 2 - A 0 = (2 : ℝ) • (A 1 - A 0) := by ext k; fin_cases k <;> simp [A]
  have hzero : (1 : ℝ) • (A 2 -ᵥ A 0) + (-2 : ℝ) • (A 1 -ᵥ A 0) = 0 := by
    simp only [vsub_eq_sub, h012, smul_smul]; module
  have hsum_zero : ∑ i : {i : Fin 3 // i ≠ 0},
      (if i.1 = 2 then (1 : ℝ) else (-2 : ℝ)) • (A i.1 -ᵥ A 0) = 0 := by
    have huniv :
        (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨i, hi⟩
      fin_cases i
      · exact absurd rfl hi
      · simp
      · simp
    rw [huniv, Finset.sum_pair (by decide)]; simpa [add_comm] using hzero
  have h1 := Fintype.linearIndependent_iff.mp
    ((affineIndependent_iff_linearIndependent_vsub ℝ A 0).mp haff)
    (fun i : {i : Fin 3 // i ≠ 0} ↦ if i.1 = 2 then (1 : ℝ) else (-2 : ℝ)) hsum_zero ⟨2, by decide⟩
  norm_num at h1

end Witnesses

end Papers.arxiv_2104_10495
