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

public import PaperLib.NumericalAnalysis.LinearAlgebra.TriangularJacobi

/-!
# Triangular Matrices, Jacobi Iteration, Finite-Series Inverse, and Basic SAIT

Paper-namespace recall (`arXiv:2106.12836v2`, updated `2021-11-18`; initial `v1` submitted
`2021-06-24`) of triangular matrix unification (`IsTriangular`, `IsStrictlyTriangular`,
`isStrictlyBlockTriangular_toDual_iff`), forward/backward substitution
(`mulVec_eq_iff_forwardSubst`, `mulVec_eq_iff_backwardSubst`, `SAIT.tex` lines 149–157),
diagonal inverse helpers (`diagPart_inv_eq_diagonal`, `diagPart_mul_diagPart_inv`,
`diagPart_inv_mul_diagPart`, `isUnit_of_isUnitLowerTriangular`), Jacobi splitting
(`jacobiIterMatrix`, `jacobiStep`), finite-series approximate inverse (`jacobiApproxInv`),
remainder identities (`one_sub_jacobiApproxInv_mul`, `one_sub_mul_jacobiApproxInv`,
`inv_sub_jacobiApproxInv`), exact inversion (`inv_eq_jacobiApproxInv`), Horner / Qin Jiushao
nested recurrence (`saitBasicCore_id_*`, `saitBasic_id_mul_diagPart_*`,
`saitBasic_id_eq_jacobiApproxInv`, `saitBasic_id_eq_inv`), and Algorithm 1 (`saitStep`,
`saitBasicCore`, `saitBasic`, `saitBasic_isTriangular`, `saitBasic_diag_of_isTriangular`,
`isUnit_saitBasic_of_isTriangular`, `SAIT.tex` lines 230–403) from
`PaperLib.NumericalAnalysis.LinearAlgebra.TriangularJacobi`.
-/

public section

namespace Papers.arxiv_2106_12836

open Finset OrderDual
open scoped Matrix

/-! ### Triangular and strictly triangular matrices -/

section TriangularUnification

section LT
variable {ι R : Type*} [LT ι] [Zero R] {T : Matrix ι ι R}

/-- A square matrix `T` is triangular if it is either upper triangular or lower triangular. -/
abbrev IsTriangular (T : Matrix ι ι R) : Prop := Matrix.IsTriangular T
/-- Definitional expansion of `IsTriangular`. -/
theorem isTriangular_def (T : Matrix ι ι R) :
    IsTriangular T = (T.IsUpperTriangular ∨ T.IsLowerTriangular) := Matrix.isTriangular_def T
/-- Characterization of `IsTriangular`: either upper triangular or lower triangular. -/
theorem isTriangular_iff : IsTriangular T ↔ T.IsUpperTriangular ∨ T.IsLowerTriangular :=
  Matrix.isTriangular_iff
/-- Every upper-triangular matrix is triangular. -/
theorem IsUpperTriangular.isTriangular (hT : T.IsUpperTriangular) : IsTriangular T :=
  Matrix.IsUpperTriangular.isTriangular hT
/-- Every lower-triangular matrix is triangular. -/
theorem IsLowerTriangular.isTriangular (hT : T.IsLowerTriangular) : IsTriangular T :=
  Matrix.IsLowerTriangular.isTriangular hT
/-- Transposing a triangular matrix yields a triangular matrix. -/
theorem IsTriangular.transpose (hT : IsTriangular T) : IsTriangular Tᵀ :=
  Matrix.IsTriangular.transpose hT
/-- A transposed matrix is triangular if and only if the original matrix is triangular. -/
theorem IsTriangular.transpose_iff : IsTriangular Tᵀ ↔ IsTriangular T :=
  Matrix.isTriangular_transpose_iff

end LT

section Preorder
variable {ι R : Type*} [Preorder ι] [Zero R] {T : Matrix ι ι R}

/-- The identity matrix is triangular. -/
theorem isTriangular_one [DecidableEq ι] [One R] : IsTriangular (1 : Matrix ι ι R) :=
  Matrix.isTriangular_one
/-- A square matrix `T` is strictly triangular if strictly upper or strictly lower triangular. -/
abbrev IsStrictlyTriangular (T : Matrix ι ι R) : Prop := Matrix.IsStrictlyTriangular T
/-- Definitional expansion of `IsStrictlyTriangular`. -/
theorem isStrictlyTriangular_def (T : Matrix ι ι R) : IsStrictlyTriangular T =
    (T.IsStrictlyUpperTriangular ∨ T.IsStrictlyBlockTriangular (OrderDual.toDual : ι → ιᵒᵈ)) :=
  Matrix.isStrictlyTriangular_def T
/-- Characterization of `IsStrictlyTriangular`. -/
theorem isStrictlyTriangular_iff : IsStrictlyTriangular T ↔
    T.IsStrictlyUpperTriangular ∨ T.IsStrictlyBlockTriangular (OrderDual.toDual : ι → ιᵒᵈ) :=
  Matrix.isStrictlyTriangular_iff
/-- Every strictly upper-triangular matrix is strictly triangular. -/
theorem IsStrictlyUpperTriangular.isStrictlyTriangular (hT : T.IsStrictlyUpperTriangular) :
    IsStrictlyTriangular T := Matrix.IsStrictlyUpperTriangular.isStrictlyTriangular hT
/-- Every strictly lower-triangular matrix is strictly triangular. -/
theorem IsStrictlyBlockTriangular.isStrictlyTriangular
    (hT : T.IsStrictlyBlockTriangular (OrderDual.toDual : ι → ιᵒᵈ)) : IsStrictlyTriangular T :=
  Matrix.IsStrictlyBlockTriangular.isStrictlyTriangular hT
/-- Every diagonal entry of a strictly triangular matrix vanishes. -/
theorem IsStrictlyTriangular.diag_eq_zero (hT : IsStrictlyTriangular T) (i : ι) : T i i = 0 :=
  Matrix.IsStrictlyTriangular.diag_eq_zero hT i
/-- Every strictly triangular matrix is triangular. -/
theorem IsStrictlyTriangular.isTriangular (hT : IsStrictlyTriangular T) : IsTriangular T :=
  Matrix.IsStrictlyTriangular.isTriangular hT
/-- Transposing a strictly triangular matrix yields a strictly triangular matrix. -/
theorem IsStrictlyTriangular.transpose (hT : IsStrictlyTriangular T) : IsStrictlyTriangular Tᵀ :=
  Matrix.IsStrictlyTriangular.transpose hT
/-- A transposed matrix is strictly triangular iff the original matrix is strictly triangular. -/
theorem IsStrictlyTriangular.transpose_iff : IsStrictlyTriangular Tᵀ ↔ IsStrictlyTriangular T :=
  Matrix.isStrictlyTriangular_transpose_iff

end Preorder

section MulSelf
variable {ι R : Type*} [Fintype ι] [Preorder ι] [NonUnitalNonAssocSemiring R] {T : Matrix ι ι R}

/-- Multiplying a strictly triangular matrix by itself preserves strict triangularity. -/
theorem IsStrictlyTriangular.mul_self (hT : IsStrictlyTriangular T) :
    IsStrictlyTriangular (T * T) := Matrix.IsStrictlyTriangular.mul_self hT

end MulSelf

section LinearOrder
variable {ι R : Type*} [LinearOrder ι] [Zero R] {T : Matrix ι ι R}

/-- Over a linear order, `T` is strictly lower triangular iff lower triangular with zero diag. -/
theorem isStrictlyBlockTriangular_toDual_iff :
    T.IsStrictlyBlockTriangular (OrderDual.toDual : ι → ιᵒᵈ) ↔
      T.IsLowerTriangular ∧ ∀ i : ι, T i i = 0 := Matrix.isStrictlyBlockTriangular_toDual_iff
/-- Over a linear order, `T` is strictly triangular iff triangular with zero diagonal. -/
theorem isStrictlyTriangular_iff_isTriangular_and_diag :
    IsStrictlyTriangular T ↔ IsTriangular T ∧ ∀ i : ι, T i i = 0 :=
  Matrix.isStrictlyTriangular_iff_isTriangular_and_diag

end LinearOrder

section Nilpotent
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι] [Semiring R] {T : Matrix ι ι R}

/-- Every positive power `1 ≤ k` of a strictly triangular matrix is strictly triangular. -/
theorem IsStrictlyTriangular.pow (hT : IsStrictlyTriangular T) {k : ℕ} (hk : 1 ≤ k) :
    IsStrictlyTriangular (T ^ k) := Matrix.IsStrictlyTriangular.pow hT hk
/-- Any strictly triangular matrix on `ι` vanishes at power `Fintype.card ι`. -/
theorem IsStrictlyTriangular.pow_card_eq_zero (hT : IsStrictlyTriangular T) :
    T ^ Fintype.card ι = 0 := Matrix.IsStrictlyTriangular.pow_card_eq_zero hT
/-- Any strictly triangular matrix on `ι` vanishes at every power `k ≥ Fintype.card ι`. -/
theorem IsStrictlyTriangular.pow_eq_zero_of_card_le (hT : IsStrictlyTriangular T)
    {k : ℕ} (hk : Fintype.card ι ≤ k) : T ^ k = 0 :=
  Matrix.IsStrictlyTriangular.pow_eq_zero_of_card_le hT hk
/-- Every strictly triangular matrix on a finite preordered index set is nilpotent. -/
theorem IsStrictlyTriangular.isNilpotent (hT : IsStrictlyTriangular T) : IsNilpotent T :=
  Matrix.IsStrictlyTriangular.isNilpotent hT
/-- The nilpotency class of a strictly triangular matrix on `ι` is at most `Fintype.card ι`. -/
theorem IsStrictlyTriangular.nilpotencyClass_le_card (hT : IsStrictlyTriangular T) :
    nilpotencyClass T ≤ Fintype.card ι := Matrix.IsStrictlyTriangular.nilpotencyClass_le_card hT

end Nilpotent

section TriangularSubstitution
variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

/-- Forward substitution identity (`SAIT.tex`, Section 1, lines 149–157). -/
theorem mulVec_eq_iff_forwardSubst {A : Matrix ι ι K} (hA : A.IsLowerTriangular)
    (hdiag : ∀ i : ι, A i i ≠ 0) (b x : ι → K) : A *ᵥ x = b ↔
      ∀ i : ι, x i = (A i i)⁻¹ * (b i - ∑ k ∈ Finset.univ.filter (· < i), A i k * x k) :=
  Matrix.mulVec_eq_iff_forwardSubst hA hdiag b x
/-- Backward substitution identity (`SAIT.tex`, Section 1, lines 149–157). -/
theorem mulVec_eq_iff_backwardSubst {A : Matrix ι ι K} (hA : A.IsUpperTriangular)
    (hdiag : ∀ i : ι, A i i ≠ 0) (b x : ι → K) : A *ᵥ x = b ↔
      ∀ i : ι, x i = (A i i)⁻¹ * (b i - ∑ k ∈ Finset.univ.filter (i < ·), A i k * x k) :=
  Matrix.mulVec_eq_iff_backwardSubst hA hdiag b x

end TriangularSubstitution

end TriangularUnification

/-! ### Jacobi splitting and iteration matrix `T₀ = I - D⁻¹ T` -/

section JacobiSplitting

/-- Entrywise reciprocal diagonal form of `T.diagPart⁻¹` when all diagonal entries are nonzero. -/
theorem diagPart_inv_eq_diagonal {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.diagPart⁻¹ = Matrix.diagonal fun i ↦ (T i i)⁻¹ := Matrix.diagPart_inv_eq_diagonal hdiag
/-- Product `T.diagPart * T.diagPart⁻¹ = 1` when every diagonal entry of `T` is nonzero. -/
theorem diagPart_mul_diagPart_inv {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.diagPart * T.diagPart⁻¹ = 1 := Matrix.diagPart_mul_diagPart_inv hdiag
/-- Product `T.diagPart⁻¹ * T.diagPart = 1` when every diagonal entry of `T` is nonzero. -/
theorem diagPart_inv_mul_diagPart {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.diagPart⁻¹ * T.diagPart = 1 := Matrix.diagPart_inv_mul_diagPart hdiag

section CommRing
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The Jacobi iteration matrix `T₀ = 1 - T.diagPart⁻¹ * T` of a square matrix `T`. -/
noncomputable abbrev jacobiIterMatrix (T : Matrix ι ι R) : Matrix ι ι R := Matrix.jacobiIterMatrix T
/-- Definitional expansion of `jacobiIterMatrix`. -/
theorem jacobiIterMatrix_def (T : Matrix ι ι R) :
    jacobiIterMatrix T = 1 - T.diagPart⁻¹ * T := Matrix.jacobiIterMatrix_def T
/-- `1 - jacobiIterMatrix T = T.diagPart⁻¹ * T`. -/
theorem one_sub_jacobiIterMatrix (T : Matrix ι ι R) :
    1 - jacobiIterMatrix T = T.diagPart⁻¹ * T := Matrix.one_sub_jacobiIterMatrix T
/-- The Jacobi iteration matrix of the zero matrix is `1`. -/
theorem jacobiIterMatrix_zero : jacobiIterMatrix (0 : Matrix ι ι R) = 1 :=
  Matrix.jacobiIterMatrix_zero
/-- The Jacobi iteration matrix of the identity matrix is `0`. -/
theorem jacobiIterMatrix_one : jacobiIterMatrix (1 : Matrix ι ι R) = 0 :=
  Matrix.jacobiIterMatrix_one
/-- One step `x ↦ T.diagPart⁻¹ *ᵥ ((T.diagPart - T) *ᵥ x + b)` of the Jacobi iteration. -/
noncomputable abbrev jacobiStep (T : Matrix ι ι R) (b x : ι → R) : ι → R := Matrix.jacobiStep T b x
/-- Definitional expansion of `jacobiStep`. -/
theorem jacobiStep_def (T : Matrix ι ι R) (b x : ι → R) :
    jacobiStep T b x = T.diagPart⁻¹ *ᵥ ((T.diagPart - T) *ᵥ x + b) := Matrix.jacobiStep_def T b x
/-- `jacobiStep T` agrees with `Matrix.splittingStep` for `(T.diagPart, T.diagPart - T)`. -/
theorem jacobiStep_eq_splittingStep (T : Matrix ι ι R) (b x : ι → R) :
    jacobiStep T b x = Matrix.splittingStep T.diagPart (T.diagPart - T) b x :=
  Matrix.jacobiStep_eq_splittingStep T b x

end CommRing

section Field
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Entrywise formula for `jacobiIterMatrix T` when every diagonal entry of `T` is nonzero. -/
theorem jacobiIterMatrix_apply {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (i j : ι) :
    jacobiIterMatrix T i j = if i = j then 0 else -(T i i)⁻¹ * T i j :=
  Matrix.jacobiIterMatrix_apply hdiag i j
/-- When every diagonal entry of `T` is nonzero, `jacobiIterMatrix T` equals `T.jacobiMatrix`. -/
theorem jacobiIterMatrix_eq_jacobiMatrix {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    jacobiIterMatrix T = T.jacobiMatrix := Matrix.jacobiIterMatrix_eq_jacobiMatrix hdiag
/-- Affine form `jacobiStep T b x = jacobiIterMatrix T *ᵥ x + T.diagPart⁻¹ *ᵥ b`. -/
theorem jacobiStep_eq_jacobiIterMatrix_mulVec_add {T : Matrix ι ι K}
    (hdiag : ∀ i : ι, T i i ≠ 0) (b x : ι → K) :
    jacobiStep T b x = jacobiIterMatrix T *ᵥ x + T.diagPart⁻¹ *ᵥ b :=
  Matrix.jacobiStep_eq_jacobiIterMatrix_mulVec_add hdiag b x
/-- If `T` is upper triangular with nonzero diagonal, `jacobiIterMatrix T` is strictly upper. -/
theorem isStrictlyUpperTriangular_jacobiIterMatrix [LinearOrder ι] {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (jacobiIterMatrix T).IsStrictlyUpperTriangular :=
  Matrix.isStrictlyUpperTriangular_jacobiIterMatrix hT hdiag
/-- If `T` is lower triangular with nonzero diagonal, `jacobiIterMatrix T` is strictly lower. -/
theorem isStrictlyBlockTriangular_jacobiIterMatrix_toDual [LinearOrder ι] {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (jacobiIterMatrix T).IsStrictlyBlockTriangular (OrderDual.toDual : ι → ιᵒᵈ) :=
  Matrix.isStrictlyBlockTriangular_jacobiIterMatrix_toDual hT hdiag
/-- If `T` is triangular with nonzero diagonal, `jacobiIterMatrix T` is strictly triangular. -/
theorem isStrictlyTriangular_jacobiIterMatrix [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    IsStrictlyTriangular (jacobiIterMatrix T) :=
  Matrix.isStrictlyTriangular_jacobiIterMatrix hT hdiag
/-- If `T` is triangular with nonzero diagonal, `(jacobiIterMatrix T) ^ Fintype.card ι = 0`. -/
theorem jacobiIterMatrix_pow_card_eq_zero [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (jacobiIterMatrix T) ^ Fintype.card ι = 0 :=
  Matrix.jacobiIterMatrix_pow_card_eq_zero hT hdiag
/-- Vanishing of `(jacobiIterMatrix T) ^ k` for all `Fintype.card ι ≤ k`. -/
theorem jacobiIterMatrix_pow_eq_zero_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ}
    (hk : Fintype.card ι ≤ k) : (jacobiIterMatrix T) ^ k = 0 :=
  Matrix.jacobiIterMatrix_pow_eq_zero_of_card_le hT hdiag hk

end Field

end JacobiSplitting

/-! ### Finite polynomial series and exact triangular inverse -/

section FiniteSeriesInverse

section CommRing
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Finite polynomial series `(∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i) * T.diagPart⁻¹`. -/
noncomputable abbrev jacobiApproxInv (T : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  Matrix.jacobiApproxInv T k
/-- Definitional expansion of `jacobiApproxInv`. -/
theorem jacobiApproxInv_def (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T k = (∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i) * T.diagPart⁻¹ :=
  Matrix.jacobiApproxInv_def T k
/-- With zero terms, `jacobiApproxInv T 0 = 0`. -/
theorem jacobiApproxInv_zero (T : Matrix ι ι R) : jacobiApproxInv T 0 = 0 :=
  Matrix.jacobiApproxInv_zero T
/-- Additive step formula for `jacobiApproxInv`: appending the `k`-th power term. -/
theorem jacobiApproxInv_succ (T : Matrix ι ι R) (k : ℕ) : jacobiApproxInv T (k + 1) =
    jacobiApproxInv T k + (jacobiIterMatrix T) ^ k * T.diagPart⁻¹ := Matrix.jacobiApproxInv_succ T k
/-- Explicit one-term Jacobi inverse series (`SAIT.tex`, Section 2, line 280). -/
theorem jacobiApproxInv_one (T : Matrix ι ι R) : jacobiApproxInv T 1 = T.diagPart⁻¹ :=
  Matrix.jacobiApproxInv_one T
/-- Explicit two-term Jacobi inverse series (`SAIT.tex`, Section 2, line 280). -/
theorem jacobiApproxInv_two (T : Matrix ι ι R) :
    jacobiApproxInv T 2 = (jacobiIterMatrix T + 1) * T.diagPart⁻¹ := Matrix.jacobiApproxInv_two T
/-- Explicit three-term Jacobi inverse series (`SAIT.tex`, Section 2, line 280). -/
theorem jacobiApproxInv_three (T : Matrix ι ι R) : jacobiApproxInv T 3 =
    (jacobiIterMatrix T ^ 2 + jacobiIterMatrix T + 1) * T.diagPart⁻¹ :=
      Matrix.jacobiApproxInv_three T
/-- Horner-style recurrence step for `jacobiApproxInv`. -/
theorem jacobiApproxInv_succ_horner (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T (k + 1) = jacobiIterMatrix T * jacobiApproxInv T k + T.diagPart⁻¹ :=
  Matrix.jacobiApproxInv_succ_horner T k
/-- Connection to `Matrix.neumannTruncated`. -/
theorem jacobiApproxInv_succ_eq_neumannTruncated (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T (k + 1) = (jacobiIterMatrix T).neumannTruncated k * T.diagPart⁻¹ :=
  Matrix.jacobiApproxInv_succ_eq_neumannTruncated T k

end CommRing

section Field
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Left-preconditioned remainder: `1 - jacobiApproxInv T k * T = (jacobiIterMatrix T) ^ k`. -/
theorem one_sub_jacobiApproxInv_mul (T : Matrix ι ι K) (k : ℕ) :
    1 - jacobiApproxInv T k * T = (jacobiIterMatrix T) ^ k :=
  Matrix.one_sub_jacobiApproxInv_mul T k
/-- Right-preconditioned truncation remainder identity when every diagonal entry is nonzero. -/
theorem one_sub_mul_jacobiApproxInv {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (k : ℕ) :
    1 - T * jacobiApproxInv T k = T.diagPart * (jacobiIterMatrix T) ^ k * T.diagPart⁻¹ :=
  Matrix.one_sub_mul_jacobiApproxInv hdiag k
/-- Exact inverse remainder: `T⁻¹ - jacobiApproxInv T k = (jacobiIterMatrix T) ^ k * T⁻¹`. -/
theorem inv_sub_jacobiApproxInv [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (k : ℕ) :
    T⁻¹ - jacobiApproxInv T k = (jacobiIterMatrix T) ^ k * T⁻¹ :=
  Matrix.inv_sub_jacobiApproxInv hT hdiag k
/-- Starting from `0`, `k` steps of `jacobiStep T b` equal `jacobiApproxInv T k *ᵥ b`. -/
theorem jacobiStep_iterate_zero (T : Matrix ι ι K) (b : ι → K) (k : ℕ) :
    (jacobiStep T b)^[k] 0 = jacobiApproxInv T k *ᵥ b := Matrix.jacobiStep_iterate_zero T b k
/-- First Jacobi iterate from `0` (`SAIT.tex`, Section 2, line 268). -/
theorem jacobiStep_iterate_zero_one (T : Matrix ι ι K) (b : ι → K) :
    (jacobiStep T b)^[1] 0 = T.diagPart⁻¹ *ᵥ b := by
      rw [jacobiStep_iterate_zero, jacobiApproxInv_one]
/-- Second Jacobi iterate from `0` (`SAIT.tex`, Section 2, line 269). -/
theorem jacobiStep_iterate_zero_two (T : Matrix ι ι K) (b : ι → K) :
    (jacobiStep T b)^[2] 0 = ((jacobiIterMatrix T + 1) * T.diagPart⁻¹) *ᵥ b := by
  rw [jacobiStep_iterate_zero, jacobiApproxInv_two]
/-- Third Jacobi iterate from `0` (`SAIT.tex`, Section 2, line 270). -/
theorem jacobiStep_iterate_zero_three (T : Matrix ι ι K) (b : ι → K) : (jacobiStep T b)^[3] 0 =
    ((jacobiIterMatrix T ^ 2 + jacobiIterMatrix T + 1) * T.diagPart⁻¹) *ᵥ b := by
  rw [jacobiStep_iterate_zero, jacobiApproxInv_three]
/-- General `k`-step Jacobi iterate formula from an arbitrary initial vector `x₀`. -/
theorem jacobiStep_iterate {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0)
    (b x₀ : ι → K) (k : ℕ) : (jacobiStep T b)^[k] x₀ =
      (jacobiIterMatrix T) ^ k *ᵥ x₀ + jacobiApproxInv T k *ᵥ b :=
  Matrix.jacobiStep_iterate hdiag b x₀ k
/-- Determinant formula for a triangular matrix: `T.det = ∏ i, T i i`. -/
theorem det_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K} (hT : IsTriangular T) :
    T.det = ∏ i : ι, T i i := Matrix.det_of_isTriangular hT
/-- Every triangular matrix with nonzero diagonal entries is invertible (`IsUnit T`). -/
theorem isUnit_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) : IsUnit T :=
  Matrix.isUnit_of_isTriangular hT hdiag
/-- A triangular matrix over a field is invertible iff every diagonal entry is nonzero. -/
theorem isUnit_iff_forall_diag_ne_zero_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) : IsUnit T ↔ ∀ i : ι, T i i ≠ 0 :=
  Matrix.isUnit_iff_forall_diag_ne_zero_of_isTriangular hT
/-- Unique solution characterization `T *ᵥ x = b ↔ x = T⁻¹ *ᵥ b` (`SAIT.tex`, line 236). -/
theorem mulVec_eq_iff_inv_mulVec_of_isTriangular [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (b x : ι → K) :
    T *ᵥ x = b ↔ x = T⁻¹ *ᵥ b := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp (isUnit_of_isTriangular hT hdiag)
  constructor
  · rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hdet, Matrix.one_mulVec]
  · rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hdet, Matrix.one_mulVec]
/-- Right-inverse identity: `T * jacobiApproxInv T k = 1` when `Fintype.card ι ≤ k`. -/
theorem mul_jacobiApproxInv_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    T * jacobiApproxInv T k = 1 := Matrix.mul_jacobiApproxInv_of_card_le hT hdiag hk
/-- Left-inverse identity: `jacobiApproxInv T k * T = 1` when `Fintype.card ι ≤ k`. -/
theorem jacobiApproxInv_mul_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    jacobiApproxInv T k * T = 1 := Matrix.jacobiApproxInv_mul_of_card_le hT hdiag hk
/-- Finite-series exact inverse formula: `T⁻¹ = jacobiApproxInv T k` when `Fintype.card ι ≤ k`. -/
theorem inv_eq_jacobiApproxInv_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    T⁻¹ = jacobiApproxInv T k := Matrix.inv_eq_jacobiApproxInv_of_card_le hT hdiag hk
/-- Exact inverse formula at `k = Fintype.card ι`: `T⁻¹ = jacobiApproxInv T (Fintype.card ι)`. -/
theorem inv_eq_jacobiApproxInv [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    T⁻¹ = jacobiApproxInv T (Fintype.card ι) := Matrix.inv_eq_jacobiApproxInv hT hdiag
/-- Connection via `Matrix.inv_one_sub_eq_neumannTruncated_of_pow_eq_zero` on nonempty `ι`. -/
theorem inv_one_sub_jacobiIterMatrix_eq_neumannTruncated [LinearOrder ι] [Nonempty ι]
    {T : Matrix ι ι K} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) :
    (1 - jacobiIterMatrix T)⁻¹ = (jacobiIterMatrix T).neumannTruncated (Fintype.card ι - 1) :=
  Matrix.inv_one_sub_jacobiIterMatrix_eq_neumannTruncated hT hdiag
/-- Finite-step exactness of Jacobi iteration: `(jacobiStep T b)^[k] x₀ = T⁻¹ *ᵥ b`. -/
theorem jacobiStep_iterate_eq_inv_mulVec [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (b x₀ : ι → K) {k : ℕ}
    (hk : Fintype.card ι ≤ k) : (jacobiStep T b)^[k] x₀ = T⁻¹ *ᵥ b :=
  Matrix.jacobiStep_iterate_eq_inv_mulVec hT hdiag b x₀ hk

end Field

end FiniteSeriesInverse

/-! ### Horner / Qin Jiushao recurrence and Algorithm 1 (`SAIT_basic`) -/

section SAITBasic

section NonAssocSemiring
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]

/-- Single iteration step `M ↦ drop (T₀ * M + 1)` of the basic SAIT loop. -/
abbrev saitStep (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (M : Matrix ι ι R) :
    Matrix ι ι R :=
  Matrix.saitStep T₀ drop M
/-- Definitional expansion of `saitStep`. -/
theorem saitStep_def (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R)
    (M : Matrix ι ι R) : saitStep T₀ drop M = drop (T₀ * M + 1) :=
  Matrix.saitStep_def T₀ drop M
/-- Core `m`-step Horner/SAIT loop `(saitStep T₀ drop)^[m] 1` before multiplying by `D⁻¹`. -/
abbrev saitBasicCore (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    Matrix ι ι R :=
  Matrix.saitBasicCore T₀ drop m
/-- Definitional expansion of `saitBasicCore`. -/
theorem saitBasicCore_def (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ drop m = (saitStep T₀ drop)^[m] 1 :=
  Matrix.saitBasicCore_def T₀ drop m
/-- Zero iterations of `saitBasicCore` return the identity matrix `1`. -/
theorem saitBasicCore_zero (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) :
    saitBasicCore T₀ drop 0 = 1 :=
  Matrix.saitBasicCore_zero T₀ drop
/-- Recurrence relation for `saitBasicCore`:
`saitBasicCore T₀ drop (m + 1) = drop (T₀ * saitBasicCore T₀ drop m + 1)`. -/
theorem saitBasicCore_succ (T₀ : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ drop (m + 1) = drop (T₀ * saitBasicCore T₀ drop m + 1) :=
  Matrix.saitBasicCore_succ T₀ drop m
/-- Recursive formula without dropping:
`saitBasicCore T₀ id (m + 1) = T₀ * saitBasicCore T₀ id m + 1`. -/
theorem saitBasicCore_id_succ (T₀ : Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ id (m + 1) = T₀ * saitBasicCore T₀ id m + 1 :=
  Matrix.saitBasicCore_id_succ T₀ m
/-- Explicit Horner expansion at `m = 0`: `saitBasicCore T₀ id 0 = 1`. -/
theorem saitBasicCore_id_zero (T₀ : Matrix ι ι R) : saitBasicCore T₀ id 0 = 1 :=
  Matrix.saitBasicCore_id_zero T₀
/-- Explicit Horner expansion at `m = 1`: `saitBasicCore T₀ id 1 = T₀ + 1`. -/
theorem saitBasicCore_id_one (T₀ : Matrix ι ι R) : saitBasicCore T₀ id 1 = T₀ + 1 :=
  Matrix.saitBasicCore_id_one T₀
/-- Explicit Horner expansion at `m = 2`: `saitBasicCore T₀ id 2 = T₀ * (T₀ + 1) + 1`. -/
theorem saitBasicCore_id_two (T₀ : Matrix ι ι R) :
    saitBasicCore T₀ id 2 = T₀ * (T₀ + 1) + 1 :=
  Matrix.saitBasicCore_id_two T₀
/-- Explicit Horner expansion at `m = 3`:
`saitBasicCore T₀ id 3 = T₀ * (T₀ * (T₀ + 1) + 1) + 1`. -/
theorem saitBasicCore_id_three (T₀ : Matrix ι ι R) :
    saitBasicCore T₀ id 3 = T₀ * (T₀ * (T₀ + 1) + 1) + 1 :=
  Matrix.saitBasicCore_id_three T₀

end NonAssocSemiring

section Semiring
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Without dropping (`drop = id`), `saitBasicCore T₀ id m` equals the degree-`m` truncated
Neumann series `T₀.neumannTruncated m`. -/
theorem saitBasicCore_id_eq_neumannTruncated (T₀ : Matrix ι ι R) (m : ℕ) :
    saitBasicCore T₀ id m = T₀.neumannTruncated m :=
  Matrix.saitBasicCore_id_eq_neumannTruncated T₀ m

end Semiring

section CommRing
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Output `saitBasicCore (jacobiIterMatrix T) drop m * T.diagPart⁻¹` of the basic SAIT
algorithm after `m` iterations with dropping operator `drop`. -/
noncomputable abbrev saitBasic (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    Matrix ι ι R :=
  Matrix.saitBasic T drop m
/-- Definitional expansion of `saitBasic`. -/
theorem saitBasic_def (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasic T drop m = saitBasicCore (jacobiIterMatrix T) drop m * T.diagPart⁻¹ :=
  Matrix.saitBasic_def T drop m
/-- With zero loop iterations, `saitBasic T drop 0 = T.diagPart⁻¹`. -/
theorem saitBasic_zero (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) :
    saitBasic T drop 0 = T.diagPart⁻¹ :=
  Matrix.saitBasic_zero T drop
/-- Recurrence formula for `saitBasic`. -/
theorem saitBasic_succ (T : Matrix ι ι R) (drop : Matrix ι ι R → Matrix ι ι R) (m : ℕ) :
    saitBasic T drop (m + 1) =
      drop (jacobiIterMatrix T * saitBasicCore (jacobiIterMatrix T) drop m + 1) * T.diagPart⁻¹ :=
  Matrix.saitBasic_succ T drop m
/-- Without dropping (`drop = id`), `saitBasic T id m` equals the `(m + 1)`-term Jacobi
polynomial inverse `jacobiApproxInv T (m + 1)`. -/
theorem saitBasic_id_eq_jacobiApproxInv (T : Matrix ι ι R) (m : ℕ) :
    saitBasic T id m = jacobiApproxInv T (m + 1) :=
  Matrix.saitBasic_id_eq_jacobiApproxInv T m
/-- Recursive step for `saitBasic` without dropping:
`saitBasic T id (m + 1) = jacobiIterMatrix T * saitBasic T id m + T.diagPart⁻¹`. -/
theorem saitBasic_id_succ (T : Matrix ι ι R) (m : ℕ) :
    saitBasic T id (m + 1) = jacobiIterMatrix T * saitBasic T id m + T.diagPart⁻¹ :=
  Matrix.saitBasic_id_succ T m

end CommRing

section Field
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Multiplying `saitBasic T drop m` on the right by `T.diagPart` recovers `saitBasicCore` when
all diagonal entries of `T` are nonzero. -/
theorem saitBasic_mul_diagPart {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0)
    (drop : Matrix ι ι K → Matrix ι ι K) (m : ℕ) :
    saitBasic T drop m * T.diagPart = saitBasicCore (jacobiIterMatrix T) drop m :=
  Matrix.saitBasic_mul_diagPart hdiag drop m
/-- Recursive formula for `saitBasic T id m * T.diagPart`. -/
theorem saitBasic_id_mul_diagPart_succ {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    saitBasic T id (m + 1) * T.diagPart =
      jacobiIterMatrix T * (saitBasic T id m * T.diagPart) + 1 :=
  Matrix.saitBasic_id_mul_diagPart_succ hdiag m
/-- Explicit Horner relation at `m = 0`: `saitBasic T id 0 * T.diagPart = 1`. -/
theorem saitBasic_id_mul_diagPart_zero {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 0 * T.diagPart = 1 :=
  Matrix.saitBasic_id_mul_diagPart_zero hdiag
/-- Explicit Horner relation at `m = 1`:
`saitBasic T id 1 * T.diagPart = jacobiIterMatrix T + 1`. -/
theorem saitBasic_id_mul_diagPart_one {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 1 * T.diagPart = jacobiIterMatrix T + 1 :=
  Matrix.saitBasic_id_mul_diagPart_one hdiag
/-- Explicit Horner relation at `m = 2`:
`saitBasic T id 2 * T.diagPart = jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1`. -/
theorem saitBasic_id_mul_diagPart_two {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 2 * T.diagPart =
      jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1 :=
  Matrix.saitBasic_id_mul_diagPart_two hdiag
/-- Explicit Horner relation at `m = 3`:
`saitBasic T id 3 * T.diagPart =
  jacobiIterMatrix T * (jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1) + 1`. -/
theorem saitBasic_id_mul_diagPart_three {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitBasic T id 3 * T.diagPart =
      jacobiIterMatrix T * (jacobiIterMatrix T * (jacobiIterMatrix T + 1) + 1) + 1 :=
  Matrix.saitBasic_id_mul_diagPart_three hdiag
/-- Exact inversion by `saitBasic` without dropping: if `T` is triangular with nonzero diagonal
and `Fintype.card ι ≤ m + 1`, then `saitBasic T id m = T⁻¹`. -/
theorem saitBasic_id_eq_inv [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {m : ℕ}
    (hm : Fintype.card ι ≤ m + 1) : saitBasic T id m = T⁻¹ :=
  Matrix.saitBasic_id_eq_inv hT hdiag hm
/-- Right-inverse property for `saitBasic` without dropping when `Fintype.card ι ≤ m + 1`. -/
theorem mul_saitBasic_id_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {m : ℕ}
    (hm : Fintype.card ι ≤ m + 1) : T * saitBasic T id m = 1 :=
  Matrix.mul_saitBasic_id_of_card_le hT hdiag hm
/-- Left-inverse property for `saitBasic` without dropping when `Fintype.card ι ≤ m + 1`. -/
theorem saitBasic_id_mul_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {m : ℕ}
    (hm : Fintype.card ι ≤ m + 1) : saitBasic T id m * T = 1 :=
  Matrix.saitBasic_id_mul_of_card_le hT hdiag hm

end Field

section DroppingPreservation

/-- Any unit lower-triangular matrix over a commutative ring is a unit in `Matrix ι ι R`. -/
theorem isUnit_of_isUnitLowerTriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CommRing R] {L : Matrix ι ι R} (hL : L.IsUnitLowerTriangular) :
    IsUnit L := Matrix.isUnit_of_isUnitLowerTriangular hL
/-- If `T₀` is strictly upper triangular and `drop` preserves `IsUpperUnitriangular`, then every
iterate `saitBasicCore T₀ drop m` is upper unitriangular. -/
theorem saitBasicCore_isUpperUnitriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Semiring R] {T₀ : Matrix ι ι R} {drop : Matrix ι ι R → Matrix ι ι R}
    (hT₀ : T₀.IsStrictlyUpperTriangular)
    (hdrop : ∀ M : Matrix ι ι R, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) : (saitBasicCore T₀ drop m).IsUpperUnitriangular :=
  Matrix.saitBasicCore_isUpperUnitriangular hT₀ hdrop m
/-- If `T₀` is strictly lower triangular and `drop` preserves `IsUnitLowerTriangular`, then every
iterate `saitBasicCore T₀ drop m` is unit lower triangular. -/
theorem saitBasicCore_isUnitLowerTriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Semiring R] {T₀ : Matrix ι ι R} {drop : Matrix ι ι R → Matrix ι ι R}
    (hT₀ : T₀.IsStrictlyBlockTriangular (OrderDual.toDual : ι → ιᵒᵈ))
    (hdrop : ∀ M : Matrix ι ι R, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) : (saitBasicCore T₀ drop m).IsUnitLowerTriangular :=
  Matrix.saitBasicCore_isUnitLowerTriangular hT₀ hdrop m

section FieldPreservation
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Field K]

/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
`saitBasicCore (jacobiIterMatrix T) drop m` is upper unitriangular. -/
theorem saitBasicCore_jacobiIterMatrix_isUpperUnitriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) : (saitBasicCore (jacobiIterMatrix T) drop m).IsUpperUnitriangular :=
  Matrix.saitBasicCore_jacobiIterMatrix_isUpperUnitriangular hT hdiag hdrop m
/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
`saitBasicCore (jacobiIterMatrix T) drop m` is unit lower triangular. -/
theorem saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) : (saitBasicCore (jacobiIterMatrix T) drop m).IsUnitLowerTriangular :=
  Matrix.saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular hT hdiag hdrop m
/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
`saitBasic T drop m` is upper triangular. -/
theorem saitBasic_isUpperTriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) : (saitBasic T drop m).IsUpperTriangular :=
  Matrix.saitBasic_isUpperTriangular hT hdiag hdrop m
/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
every diagonal entry of `saitBasic T drop m` equals `(T i i)⁻¹`. -/
theorem saitBasic_diag_of_isUpperTriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) (i : ι) : saitBasic T drop m i i = (T i i)⁻¹ :=
  Matrix.saitBasic_diag_of_isUpperTriangular hT hdiag hdrop m i
/-- For upper-triangular `T` with nonzero diagonal and `drop` preserving `IsUpperUnitriangular`,
`saitBasic T drop m` is invertible (`IsUnit`). -/
theorem isUnit_saitBasic_of_isUpperTriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (m : ℕ) : IsUnit (saitBasic T drop m) :=
  Matrix.isUnit_saitBasic_of_isUpperTriangular hT hdiag hdrop m
/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
`saitBasic T drop m` is lower triangular. -/
theorem saitBasic_isLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) : (saitBasic T drop m).IsLowerTriangular :=
  Matrix.saitBasic_isLowerTriangular hT hdiag hdrop m
/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
every diagonal entry of `saitBasic T drop m` equals `(T i i)⁻¹`. -/
theorem saitBasic_diag_of_isLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) (i : ι) : saitBasic T drop m i i = (T i i)⁻¹ :=
  Matrix.saitBasic_diag_of_isLowerTriangular hT hdiag hdrop m i
/-- For lower-triangular `T` with nonzero diagonal and `drop` preserving `IsUnitLowerTriangular`,
`saitBasic T drop m` is invertible (`IsUnit`). -/
theorem isUnit_saitBasic_of_isLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdrop : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) : IsUnit (saitBasic T drop m) :=
  Matrix.isUnit_saitBasic_of_isLowerTriangular hT hdiag hdrop m
/-- Unified triangularity preservation for `saitBasic`. -/
theorem saitBasic_isTriangular {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdropU : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (hdropL : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) : IsTriangular (saitBasic T drop m) :=
  Matrix.saitBasic_isTriangular hT hdiag hdropU hdropL m
/-- Unified diagonal preservation for `saitBasic`: `saitBasic T drop m i i = (T i i)⁻¹`. -/
theorem saitBasic_diag_of_isTriangular {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdropU : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (hdropL : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) (i : ι) : saitBasic T drop m i i = (T i i)⁻¹ :=
  Matrix.saitBasic_diag_of_isTriangular hT hdiag hdropU hdropL m i
/-- Unified invertibility preservation for `saitBasic` and `saitBasicCore`. -/
theorem isUnit_saitBasic_of_isTriangular {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    {drop : Matrix ι ι K → Matrix ι ι K}
    (hdropU : ∀ M : Matrix ι ι K, M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular)
    (hdropL : ∀ M : Matrix ι ι K, M.IsUnitLowerTriangular → (drop M).IsUnitLowerTriangular)
    (m : ℕ) : IsUnit (saitBasicCore (jacobiIterMatrix T) drop m) ∧ IsUnit (saitBasic T drop m) :=
  Matrix.isUnit_saitBasic_of_isTriangular hT hdiag hdropU hdropL m

end FieldPreservation

end DroppingPreservation

end SAITBasic

end Papers.arxiv_2106_12836
