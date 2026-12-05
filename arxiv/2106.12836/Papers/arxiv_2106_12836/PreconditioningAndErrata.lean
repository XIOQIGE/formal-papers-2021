module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjie Lu, "A sparse approximate inverse
   for triangular matrices based on Jacobi iteration", arXiv:2106.12836v2,
   https://arxiv.org/abs/2106.12836. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12836.TriangularJacobi
public import Papers.arxiv_2106_12836.DirichletLaplacian3D
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

import Mathlib.Data.Nat.Choose.Sum

/-!
# ILU–SAIT Preconditioning, Runtime Trade-Off, and Source Discrepancy Analysis

Formalization of Section 3.1 (Equation (7), "Balance between the accuracy and iteration
counts"), the Section 4 /
Section 4.3 split-preconditioned Conjugate Gradient bridge (re-exporting
`Papers.arxiv_2106_12836.TriangularJacobi` and `Papers.arxiv_2106_12836.DirichletLaplacian3D`
for Sections 1–2 and the 3D Dirichlet Laplacian system), and verified source discrepancies of
Zhongjie Lu, *A sparse approximate inverse for triangular matrices based on Jacobi iteration*
(`arXiv:2106.12836v2`, updated `2021-11-18`; initial `v1` submitted `2021-06-24`), under standard
Lean axioms.

## Main declarations

* **Sparsity ratio & runtime model (Section 3.1)**: `nnzRatio`, `nnzRatio_def`,
  `nnzRatio_zero_left`, `nnzRatio_nonneg`, `nnzRatio_le_one_of_supportPattern_subset`,
  `nnzRatio_diagPart_inv_le_one`, `nnzRatio_eq_zero_iff`, `nnzRatio_self`, `saitRuntime`,
  `saitRuntime_def`, `saitRuntime_mono_iter`, `saitRuntime_mono_comp`,
  `saitRuntime_strictMono_comp`, `exists_saitRuntime_tradeoff`.
* **ILU + SAIT preconditioning & operator-norm bounds (Section 3.1)**:
  `isUnit_left_of_isNoFillILU`, `isUnit_right_of_isNoFillILU`, `isUnit_mul_of_isNoFillILU`,
  `mul_inv_of_isNoFillILU`, `isUnit_saitILU`, `saitILU_leftPrecond_mulVec_eq_iff`,
  `saitILU_twoStep_leftPrecond_iff`, `saitILU_rightPrecond_mulVec_eq_iff`,
  `saitILU_precond_equiv`, `saitBasic_mul_saitBasic_eq_mul_inv_of_isNoFillILU`,
  `isUnit_saitBasic_mul_saitBasic_of_isNoFillILU`, `l2_opNorm_mul_sub_inv_mul_inv_le`,
  `inv_mul_sub_inv_eq`, `l2_opNorm_sait_ilu_sub_inv_le`,
  `l2_opNorm_sait_ilu_sub_inv_mul_inv_le`, `l2_opNorm_precond_ilu_sub_one_le`,
  `l2_opNorm_saitBasic_id_sub_inv_le`, `posDef_splitPrecond`,
  `splitPrecond_toEuclideanLin_eq_iff`, `energyNorm_cgIterate_splitPrecond_sub_le_l2CondNumber`,
  `witness_sait_ilu_fin_three`.
* **Verified source discrepancies & sharp repairs (see `Papers/arxiv_2106_12836/README.md`,
  `## Formalization Notes`)**: `erratum_binomial_counterexample`,
  `triangular_pow_eq_binomial_of_commute`, `witness_binomial_commute_fin_two`,
  `supportPattern_jacobiIterMatrix_eq`, `erratum_support_counterexample_left`,
  `erratum_support_counterexample_right`, `erratum_index_shift_zero`.
-/

public section

namespace Papers.arxiv_2106_12836

open Finset
open scoped Matrix

/-! ### 1. Sparsity ratio and solver runtime trade-off model -/

section SparsityAndRuntime

/-- The nonzero-entry ratio `nnz(M) / nnz(T)` comparing a SAIT matrix `M` against the original
triangular matrix `T`. -/
@[expose] noncomputable def nnzRatio {m n R : Type*} [Zero R] (M T : Matrix m n R) : ℝ :=
  (M.nnz : ℝ) / (T.nnz : ℝ)

/-- Definitional expansion of `nnzRatio`. -/
theorem nnzRatio_def {m n R : Type*} [Zero R] (M T : Matrix m n R) :
    nnzRatio M T = (M.nnz : ℝ) / (T.nnz : ℝ) :=
  rfl

/-- The nonzero-entry ratio of the zero matrix is `0`. -/
@[simp, grind =]
theorem nnzRatio_zero_left {m n R : Type*} [Zero R] (T : Matrix m n R) :
    nnzRatio (0 : Matrix m n R) T = 0 := by
  simp [nnzRatio_def]

/-- The nonzero-entry ratio `nnzRatio M T` is always nonnegative. -/
theorem nnzRatio_nonneg {m n R : Type*} [Zero R] (M T : Matrix m n R) :
    0 ≤ nnzRatio M T :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- If the support pattern of `M` is contained in that of `T`, then `nnzRatio M T ≤ 1`. -/
theorem nnzRatio_le_one_of_supportPattern_subset {m n R : Type*} [Zero R]
    [Finite m] [Finite n] {M T : Matrix m n R}
    (hsub : M.supportPattern ⊆ T.supportPattern) :
    nnzRatio M T ≤ 1 := by
  rw [nnzRatio_def]
  have hle : (M.nnz : ℝ) ≤ (T.nnz : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

private lemma supportPattern_diagPart_inv_subset {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (T : Matrix ι ι K) :
    (T.diagPart⁻¹).supportPattern ⊆ T.supportPattern := by
  rintro ⟨i, j⟩ hij
  rw [Matrix.mem_supportPattern_iff] at hij ⊢
  by_cases hdiag : ∀ k : ι, T k k ≠ 0
  · rw [diagPart_inv_eq_diagonal hdiag] at hij
    by_cases heq : i = j
    · subst heq
      exact hdiag i
    · simp [heq] at hij
  · have hdet : ¬ IsUnit T.diagPart.det := by
      rw [← T.diagPart.isUnit_iff_isUnit_det, Matrix.isUnit_diagPart_iff]
      exact hdiag
    rw [Matrix.nonsing_inv_apply_not_isUnit T.diagPart hdet, Matrix.zero_apply] at hij
    exact (hij rfl).elim

/-- The diagonal Jacobi inverse preconditioner `T.diagPart⁻¹` never has more nonzero entries than
`T`, so `nnzRatio T.diagPart⁻¹ T ≤ 1`. -/
theorem nnzRatio_diagPart_inv_le_one {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (T : Matrix ι ι K) :
    nnzRatio T.diagPart⁻¹ T ≤ 1 :=
  nnzRatio_le_one_of_supportPattern_subset (supportPattern_diagPart_inv_subset T)

/-- When `T ≠ 0` on finite index types, `nnzRatio M T = 0` if and only if `M = 0`. -/
theorem nnzRatio_eq_zero_iff {m n R : Type*} [Zero R] [Finite m] [Finite n]
    {M T : Matrix m n R} (hT : T ≠ 0) :
    nnzRatio M T = 0 ↔ M = 0 := by
  have hTnnz : (T.nnz : ℝ) ≠ 0 := by
    exact_mod_cast mt Matrix.nnz_eq_zero_iff.mp hT
  rw [nnzRatio_def, div_eq_zero_iff, or_iff_left hTnnz, Nat.cast_eq_zero,
    Matrix.nnz_eq_zero_iff]

/-- Every nonzero finite matrix has self-ratio `nnzRatio T T = 1`. -/
theorem nnzRatio_self {m n R : Type*} [Zero R] [Finite m] [Finite n]
    {T : Matrix m n R} (hT : T ≠ 0) :
    nnzRatio T T = 1 := by
  have hTnnz : (T.nnz : ℝ) ≠ 0 := by
    exact_mod_cast mt Matrix.nnz_eq_zero_iff.mp hT
  rw [nnzRatio_def, div_self hTnnz]

/-- Rough iterative-solver runtime model `iter * (comp + othercomp)`. -/
@[expose] def saitRuntime (iter comp othercomp : ℝ) : ℝ :=
  iter * (comp + othercomp)

/-- Definitional expansion of `saitRuntime`. -/
theorem saitRuntime_def (iter comp othercomp : ℝ) :
    saitRuntime iter comp othercomp = iter * (comp + othercomp) :=
  rfl

/-- `saitRuntime` is monotone in the iteration count `iter` when `0 ≤ comp + othercomp`. -/
theorem saitRuntime_mono_iter {iter₁ iter₂ comp othercomp : ℝ}
    (hiter : iter₁ ≤ iter₂) (hcomp : 0 ≤ comp + othercomp) :
    saitRuntime iter₁ comp othercomp ≤ saitRuntime iter₂ comp othercomp :=
  mul_le_mul_of_nonneg_right hiter hcomp

/-- `saitRuntime` is monotone in the preconditioning matvec cost `comp` when `0 ≤ iter`. -/
theorem saitRuntime_mono_comp {iter comp₁ comp₂ othercomp : ℝ}
    (hiter : 0 ≤ iter) (hcomp : comp₁ ≤ comp₂) :
    saitRuntime iter comp₁ othercomp ≤ saitRuntime iter comp₂ othercomp :=
  mul_le_mul_of_nonneg_left (add_le_add hcomp le_rfl) hiter

/-- `saitRuntime` is strictly monotone in the preconditioning matvec cost `comp` when
`0 < iter`. -/
theorem saitRuntime_strictMono_comp {iter comp₁ comp₂ othercomp : ℝ}
    (hiter : 0 < iter) (hcomp : comp₁ < comp₂) :
    saitRuntime iter comp₁ othercomp < saitRuntime iter comp₂ othercomp :=
  mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hcomp le_rfl) hiter

/-- Concrete accuracy-vs-cost runtime trade-off: reducing the iteration count (`iter₂ < iter₁`)
while increasing the per-iteration preconditioning matvec cost (`comp₁ < comp₂`) can yield a
strictly longer total runtime (`saitRuntime iter₁ comp₁ othercomp < saitRuntime iter₂ comp₂
othercomp`). -/
theorem exists_saitRuntime_tradeoff :
    ∃ iter₁ iter₂ comp₁ comp₂ othercomp : ℝ,
      0 < iter₂ ∧ iter₂ < iter₁ ∧ 0 < comp₁ ∧ comp₁ < comp₂ ∧ 0 < othercomp ∧
        saitRuntime iter₁ comp₁ othercomp < saitRuntime iter₂ comp₂ othercomp := by
  refine ⟨189, 154, 1, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [saitRuntime_def]

end SparsityAndRuntime

/-! ### 2. ILU + SAIT preconditioning and operator-norm error bounds -/

section ILUAndSAITPreconditioning

private lemma isUnit_inv_mul_eq_mul_inv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A B : Matrix ι ι R} (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hdetB : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  calc
    (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * A⁻¹ := by rw [Matrix.mul_nonsing_inv B hdetB, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv A hdetA

private lemma isUnit_factors_of_isUnit_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A B : Matrix ι ι R} (hAB : IsUnit (A * B)) :
    IsUnit A ∧ IsUnit B := by
  have hdet : IsUnit (A * B).det := (A * B).isUnit_iff_isUnit_det.mp hAB
  rw [Matrix.det_mul, IsUnit.mul_iff] at hdet
  exact ⟨A.isUnit_iff_isUnit_det.mpr hdet.1, B.isUnit_iff_isUnit_det.mpr hdet.2⟩

/-- The unit lower-triangular factor `L` of a zero-fill-in ILU factorization is invertible. -/
theorem isUnit_left_of_isNoFillILU {ι R : Type*} [LinearOrder ι] [Fintype ι] [CommRing R]
    {A L U : Matrix ι ι R} (h : A.IsNoFillILU L U) :
    IsUnit L := by
  obtain ⟨hLtri, -, hLdiag, -, -, -⟩ := Matrix.isNoFillILU_iff.mp h
  exact isUnit_of_isUnitLowerTriangular ⟨hLtri, hLdiag⟩

/-- Over a field, the upper-triangular factor `U` of a zero-fill-in ILU factorization with
nonzero diagonal entries is invertible. -/
theorem isUnit_right_of_isNoFillILU {ι K : Type*} [LinearOrder ι] [Fintype ι] [Field K]
    {A L U : Matrix ι ι K} (h : A.IsNoFillILU L U) (hUdiag : ∀ i : ι, U i i ≠ 0) :
    IsUnit U := by
  obtain ⟨-, hUtri, -, -, -, -⟩ := Matrix.isNoFillILU_iff.mp h
  exact isUnit_of_isTriangular (IsUpperTriangular.isTriangular hUtri) hUdiag

/-- Over a field, the ILU preconditioner `L * U` is invertible whenever all pivots `U i i` are
nonzero. -/
theorem isUnit_mul_of_isNoFillILU {ι K : Type*} [LinearOrder ι] [Fintype ι] [Field K]
    {A L U : Matrix ι ι K} (h : A.IsNoFillILU L U) (hUdiag : ∀ i : ι, U i i ≠ 0) :
    IsUnit (L * U) :=
  (isUnit_left_of_isNoFillILU h).mul (isUnit_right_of_isNoFillILU h hUdiag)

/-- Over a field, `(L * U)⁻¹ = U⁻¹ * L⁻¹` for any zero-fill-in ILU factorization with nonzero
pivots. -/
theorem mul_inv_of_isNoFillILU {ι K : Type*} [LinearOrder ι] [Fintype ι] [Field K]
    {A L U : Matrix ι ι K} (h : A.IsNoFillILU L U) (hUdiag : ∀ i : ι, U i i ≠ 0) :
    (L * U)⁻¹ = U⁻¹ * L⁻¹ :=
  isUnit_inv_mul_eq_mul_inv (isUnit_left_of_isNoFillILU h)
    (isUnit_right_of_isNoFillILU h hUdiag)

/-- If both SAIT approximate-inverse factors `M_L` and `M_U` are invertible, so is their
composition `M_U * M_L`. -/
theorem isUnit_saitILU {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M_L M_U : Matrix ι ι R} (hML : IsUnit M_L) (hMU : IsUnit M_U) :
    IsUnit (M_U * M_L) :=
  hMU.mul hML

/-- Left-preconditioned solution equivalence for `M_P = M_U * M_L`: when `IsUnit M_L` and
`IsUnit M_U`, `(M_U * M_L) *ᵥ (A *ᵥ x) = (M_U * M_L) *ᵥ b ↔ A *ᵥ x = b`. -/
theorem saitILU_leftPrecond_mulVec_eq_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {M_L M_U : Matrix ι ι R} (hML : IsUnit M_L) (hMU : IsUnit M_U)
    (b x : ι → R) :
    (M_U * M_L) *ᵥ (A *ᵥ x) = (M_U * M_L) *ᵥ b ↔ A *ᵥ x = b := by
  let M_P := M_U * M_L
  have hMP : IsUnit M_P := hMU.mul hML
  have hMinv : IsUnit M_P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hMP
  have hinv_inv : (M_P⁻¹)⁻¹ = M_P :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M_P (M_P.isUnit_iff_isUnit_det.mp hMP))
  have hiff := Matrix.leftPrecond_mulVec_eq_iff (A := A) (M := M_P⁻¹) hMinv b x
  rwa [hinv_inv, ← Matrix.mulVec_mulVec] at hiff

/-- Two-step left-preconditioned solution equivalence for sequential application of `M_L` and
`M_U`: when `IsUnit M_L` and `IsUnit M_U`,
`M_U *ᵥ (M_L *ᵥ (A *ᵥ x)) = M_U *ᵥ (M_L *ᵥ b) ↔ A *ᵥ x = b`. -/
theorem saitILU_twoStep_leftPrecond_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {M_L M_U : Matrix ι ι R} (hML : IsUnit M_L) (hMU : IsUnit M_U)
    (b x : ι → R) :
    M_U *ᵥ (M_L *ᵥ (A *ᵥ x)) = M_U *ᵥ (M_L *ᵥ b) ↔ A *ᵥ x = b := by
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using
    saitILU_leftPrecond_mulVec_eq_iff A hML hMU b x

/-- Right-preconditioned operator identity for `M_P = M_U * M_L`:
`A *ᵥ ((M_U * M_L) *ᵥ y) = b ↔ (A * (M_U * M_L)) *ᵥ y = b`. -/
theorem saitILU_rightPrecond_mulVec_eq_iff {ι R : Type*} [Fintype ι] [CommRing R]
    (A M_L M_U : Matrix ι ι R) (b y : ι → R) :
    A *ᵥ ((M_U * M_L) *ᵥ y) = b ↔ (A * (M_U * M_L)) *ᵥ y = b := by
  rw [Matrix.mulVec_mulVec]

/-- Combined left and right SAIT–ILU preconditioning equivalences in terms of
`Matrix.leftPrecond_mulVec_eq_iff`, `Matrix.rightPrecond_mulVec_eq_iff`, and
`Matrix.rightPrecond_mulVec_mul_eq_iff`. -/
theorem saitILU_precond_equiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {M_L M_U : Matrix ι ι R} (hML : IsUnit M_L) (hMU : IsUnit M_U)
    (b x y : ι → R) :
    IsUnit (M_U * M_L) ∧
      ((M_U * M_L) *ᵥ (A *ᵥ x) = (M_U * M_L) *ᵥ b ↔ A *ᵥ x = b) ∧
      (A *ᵥ ((M_U * M_L) *ᵥ y) = b ↔ (A * (M_U * M_L)) *ᵥ y = b) ∧
      ((A * (M_U * M_L)) *ᵥ ((M_U * M_L)⁻¹ *ᵥ x) = b ↔ A *ᵥ x = b) := by
  let M_P := M_U * M_L
  have hMP : IsUnit M_P := hMU.mul hML
  have hMinv : IsUnit M_P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hMP
  have hinv_inv : (M_P⁻¹)⁻¹ = M_P :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M_P (M_P.isUnit_iff_isUnit_det.mp hMP))
  refine ⟨hMP, saitILU_leftPrecond_mulVec_eq_iff A hML hMU b x, ?_, ?_⟩
  · simpa only [hinv_inv] using (Matrix.rightPrecond_mulVec_eq_iff A M_P⁻¹ b y).symm
  · simpa only [hinv_inv] using
      Matrix.rightPrecond_mulVec_mul_eq_iff (A := A) (M := M_P⁻¹) hMinv b x

/-- Without entry dropping (`drop = id`), composing `saitBasic U id m` and `saitBasic L id m` for
`Fintype.card ι ≤ m + 1` recovers `(L * U)⁻¹` exactly. -/
theorem saitBasic_mul_saitBasic_eq_mul_inv_of_isNoFillILU {ι K : Type*} [LinearOrder ι]
    [Fintype ι] [Field K] {A L U : Matrix ι ι K} (h : A.IsNoFillILU L U)
    (hUdiag : ∀ i : ι, U i i ≠ 0) {m : ℕ} (hm : Fintype.card ι ≤ m + 1) :
    saitBasic U id m * saitBasic L id m = (L * U)⁻¹ := by
  obtain ⟨hLtri, hUtri, hLdiag1, -, -, -⟩ := Matrix.isNoFillILU_iff.mp h
  have hLdiag : ∀ i : ι, L i i ≠ 0 := fun i ↦ by rw [hLdiag1 i]; exact one_ne_zero
  rw [saitBasic_id_eq_inv (IsUpperTriangular.isTriangular hUtri) hUdiag hm,
    saitBasic_id_eq_inv (IsLowerTriangular.isTriangular hLtri) hLdiag hm,
    mul_inv_of_isNoFillILU h hUdiag]

/-- For any dropping rule `drop` preserving unit triangularity, the SAIT approximate inverses
`saitBasic U drop m` and `saitBasic L drop m` of a zero-fill-in ILU factorization with nonzero
pivots are units, as is their product. -/
theorem isUnit_saitBasic_mul_saitBasic_of_isNoFillILU {ι K : Type*} [LinearOrder ι]
    [Fintype ι] [Field K] {A L U : Matrix ι ι K} (h : A.IsNoFillILU L U)
    (hUdiag : ∀ i : ι, U i i ≠ 0) {drop : Matrix ι ι K → Matrix ι ι K}
    (hdropU : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (hdropL : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) :
    IsUnit (saitBasic L drop m) ∧ IsUnit (saitBasic U drop m) ∧
      IsUnit (saitBasic U drop m * saitBasic L drop m) := by
  obtain ⟨hLtri, hUtri, hLdiag1, -, -, -⟩ := Matrix.isNoFillILU_iff.mp h
  have hLdiag : ∀ i : ι, L i i ≠ 0 := fun i ↦ by rw [hLdiag1 i]; exact one_ne_zero
  have hML : IsUnit (saitBasic L drop m) :=
    Matrix.isUnit_saitBasic_of_isLowerTriangular hLtri hLdiag hdropL m
  have hMU : IsUnit (saitBasic U drop m) :=
    Matrix.isUnit_saitBasic_of_isUpperTriangular hUtri hUdiag hdropU m
  exact ⟨hML, hMU, hMU.mul hML⟩

section OperatorNormBounds

open scoped Matrix.Norms.L2Operator

/-- Operator-norm error bound for approximating `U⁻¹ * L⁻¹` by `M_U * M_L`:
`‖M_U * M_L - U⁻¹ * L⁻¹‖ ≤ ‖M_U‖ * ‖M_L - L⁻¹‖ + ‖M_U - U⁻¹‖ * ‖L⁻¹‖`. -/
theorem l2_opNorm_mul_sub_inv_mul_inv_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (L U M_L M_U : Matrix ι ι 𝕜) :
    ‖M_U * M_L - U⁻¹ * L⁻¹‖ ≤ ‖M_U‖ * ‖M_L - L⁻¹‖ + ‖M_U - U⁻¹‖ * ‖L⁻¹‖ := by
  have hsplit : M_U * M_L - U⁻¹ * L⁻¹ = M_U * (M_L - L⁻¹) + (M_U - U⁻¹) * L⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- Resolvent-type factorization of the ILU inverse defect `(L * U)⁻¹ - A⁻¹`. -/
theorem inv_mul_sub_inv_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A L U : Matrix ι ι R} (hA : IsUnit A) (hLU : IsUnit (L * U)) :
    (L * U)⁻¹ - A⁻¹ = (L * U)⁻¹ * (A - L * U) * A⁻¹ := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hdetLU : IsUnit (L * U).det := (L * U).isUnit_iff_isUnit_det.mp hLU
  calc
    (L * U)⁻¹ - A⁻¹
      = (L * U)⁻¹ * (A * A⁻¹) - ((L * U)⁻¹ * (L * U)) * A⁻¹ := by
        rw [Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one,
          Matrix.nonsing_inv_mul (L * U) hdetLU, Matrix.one_mul]
    _ = (L * U)⁻¹ * A * A⁻¹ - (L * U)⁻¹ * (L * U) * A⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (L * U)⁻¹ * (A - L * U) * A⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]

/-- Total operator-norm inverse approximation bound combining SAIT truncation/dropping errors and
the ILU factorization defect `A - L * U`. -/
theorem l2_opNorm_sait_ilu_sub_inv_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A L U : Matrix ι ι 𝕜} (M_L M_U : Matrix ι ι 𝕜)
    (hA : IsUnit A) (hLU : IsUnit (L * U)) :
    (L * U)⁻¹ - A⁻¹ = (L * U)⁻¹ * (A - L * U) * A⁻¹ ∧
      ‖M_U * M_L - A⁻¹‖ ≤
        ‖M_U‖ * ‖M_L - L⁻¹‖ + ‖M_U - U⁻¹‖ * ‖L⁻¹‖ +
          ‖(L * U)⁻¹‖ * ‖A - L * U‖ * ‖A⁻¹‖ := by
  have hid := inv_mul_sub_inv_eq hA hLU
  refine ⟨hid, ?_⟩
  obtain ⟨hL, hU⟩ := isUnit_factors_of_isUnit_mul hLU
  have hinv : (L * U)⁻¹ = U⁻¹ * L⁻¹ := isUnit_inv_mul_eq_mul_inv hL hU
  have htri : ‖M_U * M_L - A⁻¹‖ ≤ ‖M_U * M_L - (L * U)⁻¹‖ + ‖(L * U)⁻¹ - A⁻¹‖ := by
    simpa [sub_eq_add_neg, add_assoc] using norm_add_le (M_U * M_L - (L * U)⁻¹) ((L * U)⁻¹ - A⁻¹)
  have h1 : ‖M_U * M_L - (L * U)⁻¹‖ ≤ ‖M_U‖ * ‖M_L - L⁻¹‖ + ‖M_U - U⁻¹‖ * ‖L⁻¹‖ := by
    rw [hinv]
    exact l2_opNorm_mul_sub_inv_mul_inv_le L U M_L M_U
  have h2 : ‖(L * U)⁻¹ - A⁻¹‖ ≤ ‖(L * U)⁻¹‖ * ‖A - L * U‖ * ‖A⁻¹‖ := by
    rw [hid]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  linarith

/-- Factored-inverse form of `l2_opNorm_sait_ilu_sub_inv_le` using `(L * U)⁻¹ = U⁻¹ * L⁻¹`. -/
theorem l2_opNorm_sait_ilu_sub_inv_mul_inv_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A L U : Matrix ι ι 𝕜} (M_L M_U : Matrix ι ι 𝕜)
    (hA : IsUnit A) (hLU : IsUnit (L * U)) :
    ‖M_U * M_L - A⁻¹‖ ≤
      ‖M_U‖ * ‖M_L - L⁻¹‖ + ‖M_U - U⁻¹‖ * ‖L⁻¹‖ +
        ‖U⁻¹ * L⁻¹‖ * ‖A - L * U‖ * ‖A⁻¹‖ := by
  obtain ⟨hL, hU⟩ := isUnit_factors_of_isUnit_mul hLU
  have hinv : (L * U)⁻¹ = U⁻¹ * L⁻¹ := isUnit_inv_mul_eq_mul_inv hL hU
  simpa only [hinv] using (l2_opNorm_sait_ilu_sub_inv_le M_L M_U hA hLU).2

/-- Preconditioned ILU identity-defect bound:
`‖M_U * M_L * (L * U) - 1‖ ≤ ‖M_U‖ * ‖M_L * L - 1‖ * ‖U‖ + ‖M_U * U - 1‖`. -/
theorem l2_opNorm_precond_ilu_sub_one_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (L U M_L M_U : Matrix ι ι 𝕜) :
    ‖M_U * M_L * (L * U) - 1‖ ≤ ‖M_U‖ * ‖M_L * L - 1‖ * ‖U‖ + ‖M_U * U - 1‖ := by
  have hsplit : M_U * M_L * (L * U) - 1 = M_U * (M_L * L - 1) * U + (M_U * U - 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- Operator-norm truncation error bound for un-dropped SAIT: for any triangular matrix `T` with
nonzero diagonal entries,
`‖saitBasic T id m - T⁻¹‖ ≤ ‖jacobiIterMatrix T‖ ^ (m + 1) * ‖T⁻¹‖`. -/
theorem l2_opNorm_saitBasic_id_sub_inv_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [RCLike 𝕜] {T : Matrix ι ι 𝕜} (hT : IsTriangular T)
    (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    ‖saitBasic T id m - T⁻¹‖ ≤ ‖jacobiIterMatrix T‖ ^ (m + 1) * ‖T⁻¹‖ := by
  rw [norm_sub_rev, saitBasic_id_eq_jacobiApproxInv,
    inv_sub_jacobiApproxInv hT hdiag (m + 1)]
  have hpow : ‖(jacobiIterMatrix T) ^ (m + 1)‖ ≤ ‖jacobiIterMatrix T‖ ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

end OperatorNormBounds

section PCGBridge

/-- Split preconditioning preserves real positive definiteness: if `A.PosDef` and `IsUnit P`, then
`P⁻¹ * A * (P⁻¹)ᵀ` is positive definite. -/
theorem posDef_splitPrecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : IsUnit P) :
    (P⁻¹ * A * (P⁻¹)ᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posDef_symmPrecond hA hP

/-- Euclidean linear-system equivalence for real split preconditioning:
`(P⁻¹ * A * (P⁻¹)ᵀ).toEuclideanLin (Pᵀ.toEuclideanLin x) = P⁻¹.toEuclideanLin b ↔
A.toEuclideanLin x = b`. -/
theorem splitPrecond_toEuclideanLin_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hP : IsUnit P) (b x : EuclideanSpace ℝ ι) :
    (P⁻¹ * A * (P⁻¹)ᵀ).toEuclideanLin (Pᵀ.toEuclideanLin x) = P⁻¹.toEuclideanLin b ↔
      A.toEuclideanLin x = b := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.symmPrecond_toEuclideanLin_eq_iff (A := A) hP b x

open scoped Matrix.Norms.L2Operator in
/-- Split-preconditioned Conjugate Gradient Chebyshev convergence rate in terms of the
preconditioned condition number `l2CondNumber (P⁻¹ * A * (P⁻¹)ᵀ)`. -/
theorem energyNorm_cgIterate_splitPrecond_sub_le_l2CondNumber {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : IsUnit P)
    (b' x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    let A_P := P⁻¹ * A * (P⁻¹)ᵀ
    let x_star := A_P⁻¹.toEuclideanLin b'
    A_P.energyNorm (A_P.cgIterate b' x₀ k - x_star) ≤
      2 * ((Real.sqrt A_P.l2CondNumber - 1) / (Real.sqrt A_P.l2CondNumber + 1)) ^ k *
        A_P.energyNorm (x₀ - x_star) :=
  Matrix.energyNorm_cgIterate_sub_le_l2CondNumber (posDef_splitPrecond hA hP) b' x₀ k

end PCGBridge

/-- Concrete `Fin 3` witness over `ℝ` for SAIT–ILU preconditioning: an invertible `3 × 3` matrix
`A` admits an invertible `ILU(0)` factorization `(L, U)` with genuine fill-in defect
`A - L * U ≠ 0`, exact SAIT–ILU inverse `saitBasic U id 2 * saitBasic L id 2 = (L * U)⁻¹`, and
preconditioned inverse `saitBasic U id 2 * saitBasic L id 2 ≠ A⁻¹`. -/
theorem witness_sait_ilu_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then 1 else 3) else if i = 0 ∨ j = 0 then 1 else 0
    let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then 1 else if j = 0 then 1 else 0
    let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then 1 else 2) else if i = 0 then 1 else 0
    A.IsNoFillILU L U ∧ IsUnit A ∧ IsUnit (L * U) ∧ A - L * U ≠ 0 ∧
      saitBasic U id 2 * saitBasic L id 2 = (L * U)⁻¹ ∧
      saitBasic U id 2 * saitBasic L id 2 ≠ A⁻¹ := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 else 3) else if i = 0 ∨ j = 0 then 1 else 0
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if j = 0 then 1 else 0
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 else 2) else if i = 0 then 1 else 0
  have hILU : A.IsNoFillILU L U := by
    rw [Matrix.isNoFillILU_iff]
    refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> simp [L], ?_, ?_, ?_⟩
    · intro i j hij; change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all [L]
    · intro i j hji; change j < i at hji; fin_cases i <;> fin_cases j <;> simp_all [U]
    · intro i j hji h0; fin_cases i <;> fin_cases j <;> simp_all [A, L]
    · intro i j hij h0; fin_cases i <;> fin_cases j <;> simp_all [A, U]
    · intro i j hne
      fin_cases i <;> fin_cases j <;>
        simp_all [A, L, U, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hUdiag : ∀ i : Fin 3, U i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [U]
  have hLU_unit : IsUnit (L * U) := isUnit_mul_of_isNoFillILU hILU hUdiag
  have hA_unit : IsUnit A := by
    refine A.isUnit_iff_isUnit_det.mpr ?_
    have hdet : A.det = 3 := by
      simp [A, Matrix.det_fin_three]
      norm_num
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  have hdefect : A - L * U ≠ 0 := fun h0 ↦ by
    have h12 := congrFun (congrFun h0 1) 2
    simp [A, L, U, Matrix.mul_apply, Fin.sum_univ_three] at h12
  have hsait : saitBasic U id 2 * saitBasic L id 2 = (L * U)⁻¹ :=
    saitBasic_mul_saitBasic_eq_mul_inv_of_isNoFillILU hILU hUdiag (by simp)
  have hne_inv : saitBasic U id 2 * saitBasic L id 2 ≠ A⁻¹ := fun heq ↦ by
    rw [hsait] at heq
    have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA_unit
    have hdetLU : IsUnit (L * U).det := (L * U).isUnit_iff_isUnit_det.mp hLU_unit
    have hmul : A = L * U := by
      calc
        A = A * ((L * U)⁻¹ * (L * U)) := by
              rw [Matrix.nonsing_inv_mul (L * U) hdetLU, Matrix.mul_one]
        _ = (A * A⁻¹) * (L * U) := by rw [heq, Matrix.mul_assoc]
        _ = L * U := by rw [Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul]
    exact hdefect (sub_eq_zero.mpr hmul)
  exact ⟨hILU, hA_unit, hLU_unit, hdefect, hsait, hne_inv⟩

end ILUAndSAITPreconditioning

/-! ### 3. Verified source discrepancy counterexamples and sharp repairs -/

section SourceErrata

/-- Counterexample to the non-commuting binomial formula for triangular matrices: `T = [[1, 1],
[0, 2]]` is upper triangular with nonzero diagonal entries, yet `T ^ 2` differs from
`∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℚ) • (T.diagPart ^ (2 - i) * (T - T.diagPart) ^ i)`
because `T.diagPart` and `T - T.diagPart` do not commute. -/
theorem erratum_binomial_counterexample :
    let T : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else if i < j then 1 else 0
    T.IsUpperTriangular ∧ (∀ i : Fin 2, T i i ≠ 0) ∧
      T ^ 2 ≠ ∑ i ∈ Finset.range 3,
        (Nat.choose 2 i : ℚ) • (T.diagPart ^ (2 - i) * (T - T.diagPart) ^ i) := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else if i < j then 1 else 0
  have hupper : T.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    fin_cases i <;> fin_cases j <;> simp [T] at hji ⊢
  have hdiag : ∀ i : Fin 2, T i i ≠ 0 := fun i ↦ by fin_cases i <;> simp [T]
  refine ⟨hupper, hdiag, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.diagPart_def, Matrix.diagonal_pow, Matrix.diagonal_apply, smul_eq_mul,
    pow_zero, pow_one, Matrix.one_apply, Nat.choose] at h01
  norm_num [T] at h01

/-- Sharp repair of the triangular binomial identity: `T ^ p` equals the binomial sum in
`T.diagPart` and `T - T.diagPart` whenever those two matrices commute. -/
theorem triangular_pow_eq_binomial_of_commute {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (T : Matrix ι ι R) (hcomm : Commute T.diagPart (T - T.diagPart)) (p : ℕ) :
    T ^ p = ∑ i ∈ Finset.range (p + 1),
      (Nat.choose p i : R) • (T.diagPart ^ (p - i) * (T - T.diagPart) ^ i) := by
  have hsplit : T = (T - T.diagPart) + T.diagPart := (sub_add_cancel T T.diagPart).symm
  conv_lhs => rw [hsplit, hcomm.symm.add_pow p]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow_comm : (T - T.diagPart) ^ i * T.diagPart ^ (p - i) =
      T.diagPart ^ (p - i) * (T - T.diagPart) ^ i :=
    (hcomm.symm.pow_pow i (p - i)).eq
  rw [hpow_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul R]

/-- Concrete commuting upper-triangular witness on `Fin 2` over `ℚ`: `T = [[2, 1], [0, 2]]` is
non-diagonal and upper triangular with nonzero diagonal entries, satisfies
`Commute T.diagPart (T - T.diagPart)`, and realizes `triangular_pow_eq_binomial_of_commute` at
`p = 2`. -/
theorem witness_binomial_commute_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = j then 2 else if i < j then 1 else 0
    T ≠ T.diagPart ∧ T.IsUpperTriangular ∧ (∀ i : Fin 2, T i i ≠ 0) ∧
      Commute T.diagPart (T - T.diagPart) ∧
      T ^ 2 = ∑ i ∈ Finset.range 3,
        (Nat.choose 2 i : ℚ) • (T.diagPart ^ (2 - i) * (T - T.diagPart) ^ i) := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 2 else if i < j then 1 else 0
  have hne_diag : T ≠ T.diagPart := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [T] at h01
  have hupper : T.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    fin_cases i <;> fin_cases j <;> simp [T] at hji ⊢
  have hdiag : ∀ i : Fin 2, T i i ≠ 0 := fun i ↦ by fin_cases i <;> simp [T]
  have hcomm : Commute T.diagPart (T - T.diagPart) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagPart_def, T]
  exact ⟨hne_diag, hupper, hdiag, hcomm, triangular_pow_eq_binomial_of_commute T hcomm 2⟩

/-- When all diagonal entries of `T` are nonzero, `jacobiIterMatrix T` and `T - T.diagPart` share
the exact same entrywise support pattern. -/
theorem supportPattern_jacobiIterMatrix_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    (jacobiIterMatrix T).supportPattern = (T - T.diagPart).supportPattern := by
  ext ⟨i, j⟩
  simp only [Matrix.mem_supportPattern_iff, jacobiIterMatrix_apply hdiag, Matrix.sub_apply,
    Matrix.diagPart_def, Matrix.diagonal_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, inv_ne_zero (hdiag i)]

/-- Left separation counterexample to literal entrywise support equality between `T ^ 2` and
`jacobiApproxInv T 3`: on `Fin 3` over `ℚ`, the upper unitriangular matrix `T` with all upper
entries `1` satisfies `(T ^ 2) 0 2 = 3 ≠ 0` while `jacobiApproxInv T 3 0 2 = 0`. -/
theorem erratum_support_counterexample_left :
    let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ if i ≤ j then (1 : ℚ) else 0
    T.IsUpperUnitriangular ∧ (T ^ 2) 0 2 = 3 ∧ (T ^ 2) 0 2 ≠ 0 ∧
      jacobiApproxInv T 3 0 2 = 0 ∧
      (T ^ 2).supportPattern ≠ (jacobiApproxInv T 3).supportPattern := by
  dsimp only
  let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ if i ≤ j then (1 : ℚ) else 0
  have hU : T.IsUpperUnitriangular :=
    (Matrix.isUpperUnitriangular_def _).mpr
      ⟨fun i j hji ↦ by change j < i at hji; simp [T, not_le_of_gt hji], fun i ↦ by simp [T]⟩
  have hdiag : ∀ i : Fin 3, T i i ≠ 0 := fun i ↦ by simp [T]
  have hpow : (T ^ 2) 0 2 = 3 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [T]
  have hinv : jacobiApproxInv T 3 0 2 = 0 := by
    simp only [jacobiApproxInv_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, sq, diagPart_inv_eq_diagonal hdiag, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, jacobiIterMatrix_apply hdiag]
    norm_num [T]
  have hsupp : (T ^ 2).supportPattern ≠ (jacobiApproxInv T 3).supportPattern := fun h ↦ by
    have hmem : (0, 2) ∈ (T ^ 2).supportPattern := by
      rw [Matrix.mem_supportPattern_iff, hpow]
      norm_num
    rw [h, Matrix.mem_supportPattern_iff, hinv] at hmem
    exact hmem rfl
  exact ⟨hU, hpow, by rw [hpow]; norm_num, hinv, hsupp⟩

/-- Right separation counterexample to literal entrywise support equality between `T ^ 2` and
`jacobiApproxInv T 3`: on `Fin 3` over `ℚ`, the upper unitriangular matrix `T` with `T 0 1 =
T 1 2 = 1` and `T 0 2 = -1 / 2` satisfies `(T ^ 2) 0 2 = 0` while `jacobiApproxInv T 3 0 2 =
3 / 2 ≠ 0`. -/
theorem erratum_support_counterexample_right :
    let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦
      if i = j then 1
      else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 2 then 1
      else if i = 0 ∧ j = 2 then -1 / 2
      else 0
    T.IsUpperUnitriangular ∧ (T ^ 2) 0 2 = 0 ∧
      jacobiApproxInv T 3 0 2 = 3 / 2 ∧ jacobiApproxInv T 3 0 2 ≠ 0 ∧
      (T ^ 2).supportPattern ≠ (jacobiApproxInv T 3).supportPattern := by
  dsimp only
  let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦
    if i = j then 1
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then 1
    else if i = 0 ∧ j = 2 then -1 / 2
    else 0
  have hU : T.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hji ↦ by
    change j < i at hji; fin_cases i <;> fin_cases j <;> simp [T] at hji ⊢, fun i ↦ by simp [T]⟩
  have hdiag : ∀ i : Fin 3, T i i ≠ 0 := fun i ↦ by simp [T]
  have hpow : (T ^ 2) 0 2 = 0 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [T]
  have hinv : jacobiApproxInv T 3 0 2 = 3 / 2 := by
    simp only [jacobiApproxInv_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, sq, diagPart_inv_eq_diagonal hdiag, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, jacobiIterMatrix_apply hdiag]
    norm_num [T]
  have hsupp : (T ^ 2).supportPattern ≠ (jacobiApproxInv T 3).supportPattern := fun h ↦ by
    have hmem : (0, 2) ∈ (jacobiApproxInv T 3).supportPattern := by
      rw [Matrix.mem_supportPattern_iff, hinv]
      norm_num
    rw [← h, Matrix.mem_supportPattern_iff, hpow] at hmem
    exact hmem rfl
  exact ⟨hU, hpow, hinv, by rw [hinv]; norm_num, hsupp⟩

/-- Index-shift reconciliation at `m = 0` and general `m`: the 1-based series `jacobiApproxInv T 0`
gives `0 * D = 0 ≠ 1`, whereas the 0-based SAIT output `saitBasic T id 0` gives `saitBasic T id 0
* D = 1`, and `saitBasic T id m = jacobiApproxInv T (m + 1)`. -/
theorem erratum_index_shift_zero (m : ℕ) :
    let T : Matrix (Fin 2) (Fin 2) ℚ := 1
    jacobiApproxInv T 0 * T.diagPart = 0 ∧
      jacobiApproxInv T 0 * T.diagPart ≠ 1 ∧
      saitBasic T id 0 * T.diagPart = 1 ∧
      saitBasic T id m = jacobiApproxInv T (m + 1) := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 2) ℚ := 1
  have hdiag : ∀ i : Fin 2, T i i ≠ 0 := fun i ↦ by simp [T]
  refine ⟨by simp, fun h01 ↦ ?_, saitBasic_id_mul_diagPart_zero hdiag,
    saitBasic_id_eq_jacobiApproxInv T m⟩
  have h00 := congrFun (congrFun h01 0) 0
  simp at h00

end SourceErrata

end Papers.arxiv_2106_12836
