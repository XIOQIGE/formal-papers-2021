module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Fabio Marcuzzi, "Deviation
   Maximization for Rank-Revealing QR Factorizations", arXiv:2106.03138 (v1),
   https://arxiv.org/abs/2106.03138, DOI: https://doi.org/10.1007/s11075-022-01291-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Singular Value Characterizations, Matrix Norm Sandwiches, and Interlacing Bounds

For finite real rectangular and square matrices, this module develops Euclidean column and row
vectors, the maximum Euclidean column norm, the entrywise maximum norm (with its explicit
non-submultiplicativity counterexample), the rectangular minimum singular value
$\sigma_{\min(m, n)}(A)$, orthogonal and zero-block singular-value invariances, two-sided spectral
operator norm sandwiches, Thompson submatrix singular-value interlacing, and the block
upper-triangular minimum singular value bound used in rank-revealing QR analysis under standard
Lean axioms inside `namespace Papers.arxiv_2106_03138`.

## Main declarations

- `colVec`, `rowVec`, `maxColNorm`, `maxEntryNorm`, `exists_maxEntryNorm_mul_gt`.
- `rectMinSingularValue`, `singularValues_toEuclideanLin_transpose`,
  `minSingularValue_pos_of_isUnit`, `l2_opNorm_inv_eq_inv_minSingularValue`,
  `minSingularValue_eq_inv_l2_opNorm_inv`.
- `exists_orthogonal_svd`, `sq_singularValues_eq_eigenvalues_transpose_mul_self`,
  `sq_singularValues_eq_eigenvalues_self_mul_transpose`,
  `singularValues_toEuclideanLin_orthogonal_mul`,
  `singularValues_toEuclideanLin_mul_of_isUnitaryCols`,
  `singularValues_toEuclideanLin_mul_orthogonal`, `singularValues_toEuclideanLin_submatrix_equiv`,
  `singularValues_toEuclideanLin_mul_permMatrix`, `singularValues_toEuclideanLin_fromRows_zero`,
  `singularValues_toEuclideanLin_zero_fromRows`, `singularValues_toEuclideanLin_fromCols_zero`,
  `singularValues_toEuclideanLin_zero_fromCols`.
- `maxColNorm_le_l2_opNorm`, `l2_opNorm_le_sqrt_card_mul_maxColNorm`,
  `maxColNorm_le_l2_opNorm_and_le_sqrt_card`, `maxEntryNorm_le_l2_opNorm`,
  `l2_opNorm_le_sqrt_card_mul_maxEntryNorm`, `maxEntryNorm_le_l2_opNorm_and_le_sqrt_card`,
  `rowVec_inv_ne_zero`, `minSingularValue_le_inf'_inv_norm_rowVec_inv`,
  `inf'_inv_norm_rowVec_inv_le_sqrt_card_mul_minSingularValue`,
  `minSingularValue_le_inf'_inv_norm_rowVec_inv_and_le_sqrt_card`.
- `singularValues_submatrix_le`, `singularValues_le_singularValues_submatrix`,
  `singularValues_submatrix_interlaces`, `l2_opNorm_submatrix_le`, `isUnit_fromBlocks_upper`,
  `fromBlocks_upper_inv`, `minSingularValue_fromBlocks_upper_ge`,
  `minSingularValue_fromBlocks_upper_ge_max`.

## Source correspondence

- Monica Dessole and Fabio Marcuzzi, *Deviation Maximization for Rank-Revealing QR Factorizations*
  (`arXiv:2106.03138v1`):
  - Section 1.1 (*Notation*): `colVec`, `colVec_def`, `colVec_apply`, `norm_colVec_sq`,
    `inner_colVec_eq_dotProduct`, `rowVec`, `rowVec_def`, `rowVec_apply`, `norm_rowVec_sq`,
    `colVec_transpose`, `rowVec_transpose`, `maxColNorm`, `maxColNorm_def`, `maxColNorm_nonneg`,
    `norm_colVec_le_maxColNorm`, `maxColNorm_le_iff`, `maxColNorm_eq_zero_iff`,
    `exists_norm_colVec_eq_maxColNorm`, `maxColNorm_eq_sup'`, `maxEntryNorm`, `maxEntryNorm_def`,
    `maxEntryNorm_nonneg`, `abs_apply_le_maxEntryNorm`, `maxEntryNorm_le_iff`,
    `maxEntryNorm_eq_zero_iff`, `maxEntryNorm_eq_sup'`, `exists_maxEntryNorm_mul_gt`,
    `rectMinSingularValue`, `rectMinSingularValue_def`, `rectMinSingularValue_nonneg`,
    `rectMinSingularValue_eq_minSingularValue_of_card_le`, `rectMinSingularValue_square`,
    `singularValues_toEuclideanLin_transpose`, `rectMinSingularValue_transpose`,
    `rectMinSingularValue_le_l2_opNorm`, `minSingularValue_pos_of_isUnit`,
    `l2_opNorm_inv_eq_inv_minSingularValue`, `minSingularValue_eq_inv_l2_opNorm_inv`.
  - Section 3:
    `singularValues_submatrix_le`, `singularValues_le_singularValues_submatrix`,
    `singularValues_submatrix_interlaces`, `l2_opNorm_submatrix_le`.
  - Section 3.3 (*Worst-case bound on the smallest singular value*):
    `isUnit_fromBlocks_upper`, `fromBlocks_upper_inv`, `minSingularValue_fromBlocks_upper_ge`,
    `minSingularValue_fromBlocks_upper_ge_max`.
  - Appendix A.1 (*About Singular Values*):
    - SVD and Gram eigenvalue characterizations: `exists_orthogonal_svd`,
      `isHermitian_transpose_mul_self`, `isHermitian_self_mul_transpose`,
      `sq_singularValues_eq_eigenvalues_transpose_mul_self`,
      `sq_singularValues_eq_eigenvalues_self_mul_transpose`,
      `eigenvalues_transpose_mul_self_eq_self_mul_transpose`.
    - `\label{eq:sv_invariance_leftmult}`: `transpose_mul_self_orthogonal_mul`,
      `singularValues_toEuclideanLin_mul_of_isUnitaryCols`,
      `singularValues_toEuclideanLin_orthogonal_mul`.
    - `\label{eq:sv_invariance_rightmult}`: `mul_transpose_self_mul_orthogonal`,
      `singularValues_toEuclideanLin_mul_orthogonal`,
      `singularValues_toEuclideanLin_submatrix_equiv`, `permMatrix_mem_orthogonalGroup`,
      `singularValues_toEuclideanLin_mul_permMatrix`.
    - `\label{eq:sv_invariance_zeroblock}`: `transpose_fromRows_zero_mul_self`,
      `transpose_zero_fromRows_mul_self`, `singularValues_toEuclideanLin_fromRows_zero`,
      `singularValues_toEuclideanLin_zero_fromRows`, `singularValues_toEuclideanLin_fromCols_zero`,
      `singularValues_toEuclideanLin_zero_fromCols`.
    - `\label{eq:bound_largest_sv}`: `l2_opNorm_transpose`, `maxColNorm_le_l2_opNorm`,
      `l2_opNorm_le_sqrt_card_mul_maxColNorm`, `maxColNorm_le_l2_opNorm_and_le_sqrt_card`.
    - `\label{eq:bound_max_norm}`: `maxEntryNorm_le_l2_opNorm`,
      `l2_opNorm_le_sqrt_card_mul_maxEntryNorm`, `maxEntryNorm_le_l2_opNorm_and_le_sqrt_card`.
    - `\label{eq:bound_smallest_sv}`: `rowVec_inv_ne_zero`,
      `minSingularValue_le_inf'_inv_norm_rowVec_inv`,
      `inf'_inv_norm_rowVec_inv_le_sqrt_card_mul_minSingularValue`,
      `minSingularValue_le_inf'_inv_norm_rowVec_inv_and_le_sqrt_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03138

open Matrix
open scoped InnerProductSpace

/-! ### 1. Euclidean Column/Row Vectors, Max Column Norm, and Entrywise Max-Norm -/

section ColRowVec
variable {m n : Type*}

/-- The `j`-th column of `A : Matrix m n ℝ` viewed as a vector in `EuclideanSpace ℝ m`. -/
def colVec (A : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ A i j)
/-- Definitional expansion of `colVec`. -/
theorem colVec_def (A : Matrix m n ℝ) (j : n) : colVec A j = WithLp.toLp 2 (fun i ↦ A i j) := by rfl
@[simp, grind =] theorem colVec_apply (A : Matrix m n ℝ) (j : n) (i : m) :
    colVec A j i = A i j := by rfl

/-- The squared Euclidean norm of `colVec A j` equals the sum of squared entries in column `j`. -/
theorem norm_colVec_sq [Fintype m] (A : Matrix m n ℝ) (j : n) :
    ‖colVec A j‖ ^ 2 = ∑ i, (A i j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [colVec, Real.norm_eq_abs]

/-- The Euclidean inner product of columns `i` and `j` equals the `(i, j)`-entry of `Aᵀ * A`. -/
theorem inner_colVec_eq_dotProduct [Fintype m] (A : Matrix m n ℝ) (i j : n) :
    inner ℝ (colVec A i) (colVec A j) = (Aᵀ * A) i j := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- The `i`-th row of `A : Matrix m n ℝ` viewed as a vector in `EuclideanSpace ℝ n`. -/
def rowVec (A : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ A i j)
/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def (A : Matrix m n ℝ) (i : m) : rowVec A i = WithLp.toLp 2 (fun j ↦ A i j) := by rfl
@[simp, grind =] theorem rowVec_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    rowVec A i j = A i j := by rfl

/-- The squared Euclidean norm of `rowVec A i` equals the sum of squared entries in row `i`. -/
theorem norm_rowVec_sq [Fintype n] (A : Matrix m n ℝ) (i : m) :
    ‖rowVec A i‖ ^ 2 = ∑ j, (A i j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [rowVec, Real.norm_eq_abs]

@[simp, grind =] theorem colVec_transpose (A : Matrix m n ℝ) (i : m) :
    colVec Aᵀ i = rowVec A i := by rfl
@[simp, grind =] theorem rowVec_transpose (A : Matrix m n ℝ) (j : n) :
    rowVec Aᵀ j = colVec A j := by rfl
end ColRowVec

section MaxColAndEntryNorm
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The maximum Euclidean column norm $\max_j \|a_j\|_2$ of `A : Matrix m n ℝ`. -/
noncomputable def maxColNorm (A : Matrix m n ℝ) : ℝ :=
  ↑((Finset.univ : Finset n).sup fun j ↦ ‖colVec A j‖₊)
/-- Definitional expansion of `maxColNorm`. -/
theorem maxColNorm_def (A : Matrix m n ℝ) :
    maxColNorm A = ↑((Finset.univ : Finset n).sup fun j ↦ ‖colVec A j‖₊) := by rfl
/-- `maxColNorm` is unconditionally nonnegative. -/
theorem maxColNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ maxColNorm A := NNReal.coe_nonneg _
/-- Every column vector of `A` has Euclidean norm at most `maxColNorm A`. -/
theorem norm_colVec_le_maxColNorm (A : Matrix m n ℝ) (j : n) : ‖colVec A j‖ ≤ maxColNorm A := by
  rw [maxColNorm_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun k : n ↦ ‖colVec A k‖₊) (Finset.mem_univ j)
/-- For `0 ≤ c`, `maxColNorm A ≤ c` holds if and only if every column has Euclidean norm `≤ c`. -/
theorem maxColNorm_le_iff {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxColNorm A ≤ c ↔ ∀ j, ‖colVec A j‖ ≤ c := by
  refine ⟨fun h j ↦ (norm_colVec_le_maxColNorm A j).trans h, fun h ↦ ?_⟩
  rw [maxColNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro j _; rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk]; exact h j
@[simp, grind =] theorem maxColNorm_zero : maxColNorm (0 : Matrix m n ℝ) = 0 :=
  le_antisymm ((maxColNorm_le_iff le_rfl).mpr fun j ↦ by
    have hz : colVec (0 : Matrix m n ℝ) j = 0 := by ext i; simp
    simp [hz]) (maxColNorm_nonneg _)
@[simp, grind =] theorem maxColNorm_eq_zero_iff {A : Matrix m n ℝ} : maxColNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ maxColNorm_zero⟩
  ext i j
  have hcz : colVec A j = 0 := norm_le_zero_iff.mp (h ▸ norm_colVec_le_maxColNorm A j)
  simpa using congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hcz
/-- Over a nonempty column index type `n`, some column attains `maxColNorm A`. -/
theorem exists_norm_colVec_eq_maxColNorm [Nonempty n] (A : Matrix m n ℝ) :
    ∃ j : n, ‖colVec A j‖ = maxColNorm A := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k : n ↦ ‖colVec A k‖₊)
  exact ⟨j, by rw [maxColNorm_def, hj, coe_nnNorm]⟩
/-- Over a nonempty column index type `n`, `maxColNorm A` agrees with `Finset.sup'`. -/
theorem maxColNorm_eq_sup' [Nonempty n] (A : Matrix m n ℝ) :
    maxColNorm A = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖colVec A j‖) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ norm_colVec_le_maxColNorm A j)
  obtain ⟨j, hj⟩ := exists_norm_colVec_eq_maxColNorm A
  exact hj ▸ Finset.le_sup' (fun k : n ↦ ‖colVec A k‖) (Finset.mem_univ j)

/-- The entrywise maximum norm $\max_{i, j} |A_{i, j}|$ of `A : Matrix m n ℝ`. -/
noncomputable def maxEntryNorm (A : Matrix m n ℝ) : ℝ :=
  ↑((Finset.univ : Finset (m × n)).sup fun p ↦ ‖A p.1 p.2‖₊)
/-- Definitional expansion of `maxEntryNorm`. -/
theorem maxEntryNorm_def (A : Matrix m n ℝ) :
    maxEntryNorm A = ↑((Finset.univ : Finset (m × n)).sup fun p ↦ ‖A p.1 p.2‖₊) := by rfl
/-- `maxEntryNorm` is unconditionally nonnegative. -/
theorem maxEntryNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ maxEntryNorm A := NNReal.coe_nonneg _
/-- Every matrix entry has absolute value at most `maxEntryNorm A`. -/
theorem abs_apply_le_maxEntryNorm (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ maxEntryNorm A := by
  rw [maxEntryNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun p : m × n ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))
/-- For `0 ≤ c`, `maxEntryNorm A ≤ c` holds if and only if `|A i j| ≤ c` for all `i, j`. -/
theorem maxEntryNorm_le_iff {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxEntryNorm A ≤ c ↔ ∀ i j, |A i j| ≤ c := by
  refine ⟨fun h i j ↦ (abs_apply_le_maxEntryNorm A i j).trans h, fun h ↦ ?_⟩
  rw [maxEntryNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  rintro ⟨i, j⟩ _; rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]
  exact h i j
@[simp, grind =] theorem maxEntryNorm_zero : maxEntryNorm (0 : Matrix m n ℝ) = 0 :=
  le_antisymm ((maxEntryNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (maxEntryNorm_nonneg _)
@[simp, grind =] theorem maxEntryNorm_transpose (A : Matrix m n ℝ) :
    maxEntryNorm Aᵀ = maxEntryNorm A :=
  le_antisymm
    ((maxEntryNorm_le_iff (maxEntryNorm_nonneg A)).mpr fun i j ↦ abs_apply_le_maxEntryNorm A j i)
    ((maxEntryNorm_le_iff (maxEntryNorm_nonneg Aᵀ)).mpr fun i j ↦ abs_apply_le_maxEntryNorm Aᵀ j i)
@[simp, grind =] theorem maxEntryNorm_eq_zero_iff {A : Matrix m n ℝ} :
    maxEntryNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ maxEntryNorm_zero⟩
  ext i j; exact abs_nonpos_iff.mp (h ▸ abs_apply_le_maxEntryNorm A i j)

/-- Over nonempty row and column index types, `maxEntryNorm A` agrees with `Finset.sup'`. -/
theorem maxEntryNorm_eq_sup' [Nonempty m] [Nonempty n] (A : Matrix m n ℝ) :
    maxEntryNorm A =
      (Finset.univ : Finset (m × n)).sup' Finset.univ_nonempty (fun p ↦ |A p.1 p.2|) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun p _ ↦ abs_apply_le_maxEntryNorm A p.1 p.2)
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (m × n))
    Finset.univ_nonempty (fun q : m × n ↦ ‖A q.1 q.2‖₊)
  rw [maxEntryNorm_def, hp, coe_nnNorm, Real.norm_eq_abs]
  exact Finset.le_sup' (fun q : m × n ↦ |A q.1 q.2|) (Finset.mem_univ p)

/-- Explicit $2 \times 2$ counterexample showing `maxEntryNorm` is not submultiplicative. -/
theorem exists_maxEntryNorm_mul_gt :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      maxEntryNorm A * maxEntryNorm B < maxEntryNorm (A * B) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  have hJ : maxEntryNorm J = 1 :=
    le_antisymm ((maxEntryNorm_le_iff zero_le_one).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [J])
      (by simpa [J] using abs_apply_le_maxEntryNorm J 0 0)
  have hJJ_entry : ∀ i j : Fin 2, (J * J) i j = 2 := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num [J]
  have hJJ : maxEntryNorm (J * J) = 2 :=
    le_antisymm ((maxEntryNorm_le_iff (by norm_num)).mpr fun i j ↦ by rw [hJJ_entry]; norm_num)
      (by have h00 := abs_apply_le_maxEntryNorm (J * J) 0 0; rw [hJJ_entry] at h00
          norm_num at h00; exact h00)
  exact ⟨J, J, by rw [hJ, hJJ]; norm_num⟩

end MaxColAndEntryNorm

/-! ### 2. Rectangular Minimum Singular Value and Square Inverse Identity -/

section RectMinSingularValue
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_of_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℝ n, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma norm_toEuclideanLin_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := A.l2_opNorm_mulVec x

section Rectangular
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Rectangular minimum singular value $\sigma_{\min(|m|, |n|) - 1}(A)$ of `A : Matrix m n ℝ`. -/
noncomputable def rectMinSingularValue (A : Matrix m n ℝ) : ℝ :=
  A.toEuclideanLin.singularValues (min (Fintype.card m) (Fintype.card n) - 1)
/-- Definitional expansion of `rectMinSingularValue`. -/
theorem rectMinSingularValue_def (A : Matrix m n ℝ) :
    rectMinSingularValue A =
      A.toEuclideanLin.singularValues (min (Fintype.card m) (Fintype.card n) - 1) := by rfl
/-- `rectMinSingularValue` is unconditionally nonnegative. -/
theorem rectMinSingularValue_nonneg (A : Matrix m n ℝ) : 0 ≤ rectMinSingularValue A :=
  A.toEuclideanLin.singularValues_nonneg _
@[simp, grind =] theorem rectMinSingularValue_zero :
    rectMinSingularValue (0 : Matrix m n ℝ) = 0 := by simp [rectMinSingularValue_def]
/-- When `Fintype.card n ≤ Fintype.card m`, `rectMinSingularValue A` equals `A.minSingularValue`. -/
theorem rectMinSingularValue_eq_minSingularValue_of_card_le {A : Matrix m n ℝ}
    (h : Fintype.card n ≤ Fintype.card m) :
    rectMinSingularValue A = A.minSingularValue := by
  rw [rectMinSingularValue_def, minSingularValue_def, min_eq_right h]
/-- `rectMinSingularValue` is bounded above by the Euclidean operator norm `‖A‖`. -/
theorem rectMinSingularValue_le_l2_opNorm (A : Matrix m n ℝ) : rectMinSingularValue A ≤ ‖A‖ := by
  rw [rectMinSingularValue_def, l2_opNorm_eq_singularValues_zero]
  exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
/-- Transposing a real matrix preserves all singular values of its Euclidean linear operator. -/
@[scoped simp] theorem singularValues_toEuclideanLin_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    Aᵀ.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  have htr : Aᵀ = Aᴴ := by simp
  rw [htr, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
@[simp, grind =] theorem rectMinSingularValue_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    rectMinSingularValue Aᵀ = rectMinSingularValue A := by
  rw [rectMinSingularValue_def, rectMinSingularValue_def,
    singularValues_toEuclideanLin_transpose, min_comm]
/-- Transposing a real matrix preserves its Euclidean spectral operator norm. -/
@[scoped simp] theorem l2_opNorm_transpose [DecidableEq m] (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
    singularValues_toEuclideanLin_transpose]
end Rectangular

section SquareInverse
variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp, grind =] theorem rectMinSingularValue_square (A : Matrix n n ℝ) :
    rectMinSingularValue A = A.minSingularValue :=
  rectMinSingularValue_eq_minSingularValue_of_card_le le_rfl

private lemma inv_toEuclideanLin_apply_self {A : Matrix n n ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ n) : A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
  rw [mulVec_mulVec, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

private lemma toEuclideanLin_inv_apply_self {A : Matrix n n ℝ} (hA : IsUnit A)
    (y : EuclideanSpace ℝ n) : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
  apply WithLp.ofLp_injective 2; change A *ᵥ (A⁻¹ *ᵥ y.ofLp) = y.ofLp
  rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

/-- For a nonsingular square matrix `A` on a nonempty index type, `0 < A.minSingularValue`. -/
theorem minSingularValue_pos_of_isUnit [Nonempty n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    0 < A.minSingularValue :=
  A.minSingularValue_pos_iff.mpr ⟨‹Nonempty n›,
    Function.LeftInverse.injective (inv_toEuclideanLin_apply_self hA)⟩

/-- On a nonempty index type, nonsingular `A` satisfies `‖A⁻¹‖ = (A.minSingularValue)⁻¹`. -/
theorem l2_opNorm_inv_eq_inv_minSingularValue [Nonempty n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    ‖A⁻¹‖ = (A.minSingularValue)⁻¹ := by
  have hpos : 0 < A.minSingularValue := minSingularValue_pos_of_isUnit hA
  refine le_antisymm (l2_opNorm_le_of_bound (inv_nonneg.mpr hpos.le) fun y ↦ ?_) ?_
  · have hcoerc := A.minSingularValue_mul_norm_le (A⁻¹.toEuclideanLin y)
    rw [toEuclideanLin_inv_apply_self hA] at hcoerc; rwa [le_inv_mul_iff₀ hpos]
  · have hcard : Fintype.card n - 1 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨Fintype.card n - 1, hcard⟩
    let v : EuclideanSpace ℝ n := A.toEuclideanLin.rightSingularBasis k
    have hv_norm : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one k
    have hAv_norm : ‖A.toEuclideanLin v‖ = A.minSingularValue := by
      rw [LinearMap.norm_apply_rightSingularBasis, minSingularValue_def]
    have h1 : 1 ≤ A.minSingularValue * ‖A⁻¹‖ :=
      calc (1 : ℝ) = ‖v‖ := hv_norm.symm
        _ = ‖A⁻¹.toEuclideanLin (A.toEuclideanLin v)‖ := by rw [inv_toEuclideanLin_apply_self hA]
        _ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ := norm_toEuclideanLin_le_l2_opNorm A⁻¹ _
        _ = A.minSingularValue * ‖A⁻¹‖ := by rw [hAv_norm, mul_comm]
    rwa [inv_le_iff_one_le_mul₀' hpos]

/-- For a nonsingular square matrix `A` on a nonempty index type, `A.minSingularValue = ‖A⁻¹‖⁻¹`. -/
theorem minSingularValue_eq_inv_l2_opNorm_inv [Nonempty n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    A.minSingularValue = ‖A⁻¹‖⁻¹ := by
  rw [l2_opNorm_inv_eq_inv_minSingularValue hA, inv_inv]
end SquareInverse
end RectMinSingularValue

/-! ### 3. Singular-Value Characterizations and Invariances -/

section CharacterizationsAndInvariances

/-- **Rectangular real singular value decomposition**: every `A : Matrix (Fin m) (Fin n) ℝ` factors
as `A = U * Σ * Vᵀ` with `U ∈ orthogonalGroup (Fin m) ℝ`, `V ∈ orthogonalGroup (Fin n) ℝ`, and
pseudo-diagonal `Σ` carrying the singular values of `A` along its main diagonal. -/
theorem exists_orthogonal_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ U ∈ orthogonalGroup (Fin m) ℝ, ∃ V ∈ orthogonalGroup (Fin n) ℝ,
      A = U * (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = (j : ℕ) then A.toEuclideanLin.singularValues i else 0) * Vᵀ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let f := EuclideanSpace.basisFun (Fin m) ℝ
  obtain ⟨U_op, V_op, hA⟩ := A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  have hcU : (U_op : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      U_op.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V_op : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      V_op.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hA
  let U : Matrix (Fin m) (Fin m) ℝ := U_op.toMatrix f.toBasis f.toBasis
  let W : Matrix (Fin n) (Fin n) ℝ := V_op.toMatrix e.toBasis e.toBasis
  have hU : U ∈ orthogonalGroup (Fin m) ℝ := U_op.toMatrix_mem_unitaryGroup f f
  have hWt : Wᵀ ∈ orthogonalGroup (Fin n) ℝ := Unitary.star_mem (V_op.toMatrix_mem_unitaryGroup e e)
  have hLHS : (LinearMap.toMatrix e.toBasis f.toBasis) A.toEuclideanLin = A := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  rw [hLHS, LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis, LinearMap.toMatrix_toLin] at hmat
  refine ⟨U, hU, Wᵀ, hWt, ?_⟩
  rw [transpose_transpose, Matrix.mul_assoc]
  refine hmat.trans ?_
  congr 2; ext i j; simp only [of_apply]
  split_ifs with hij
  · exact congrArg A.toEuclideanLin.singularValues hij.symm
  · rfl

section GramEigenvalues
variable {m n : Type*}

/-- The real Gram matrix `Aᵀ * A` is symmetric (`IsHermitian`). -/
theorem isHermitian_transpose_mul_self [Fintype m] (A : Matrix m n ℝ) : (Aᵀ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose]

/-- The real target Gram matrix `A * Aᵀ` is symmetric (`IsHermitian`). -/
theorem isHermitian_self_mul_transpose [Fintype n] (A : Matrix m n ℝ) : (A * Aᵀ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose]

/-- The squared singular values of `A` are the decreasingly sorted eigenvalues of `Aᵀ * A`. -/
theorem sq_singularValues_eq_eigenvalues_transpose_mul_self [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (i : Fin (Fintype.card n)) :
    A.toEuclideanLin.singularValues i ^ 2 = (isHermitian_transpose_mul_self A).eigenvalues₀ i := by
  let _ : DecidableEq m := Classical.decEq m
  have hcomp : (Aᵀ * A).toEuclideanLin =
      LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
    ext x
    have hmul : (Aᵀ * A).toEuclideanLin x = (Aᴴ).toEuclideanLin (A.toEuclideanLin x) := by
      apply WithLp.ofLp_injective 2; change (Aᵀ * A) *ᵥ x.ofLp = Aᴴ *ᵥ (A *ᵥ x.ofLp)
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]
    rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint]; rfl
  rw [A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace i]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hcomp.symm
    A.toEuclideanLin.isSymmetric_adjoint_comp_self
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_transpose_mul_self A))
    finrank_euclideanSpace) i

/-- The squared singular values of `A` are the decreasingly sorted eigenvalues of `A * Aᵀ`. -/
theorem sq_singularValues_eq_eigenvalues_self_mul_transpose [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (i : Fin (Fintype.card m)) :
    A.toEuclideanLin.singularValues i ^ 2 = (isHermitian_self_mul_transpose A).eigenvalues₀ i := by
  rw [← singularValues_toEuclideanLin_transpose A,
    sq_singularValues_eq_eigenvalues_transpose_mul_self Aᵀ i]; congr 1

/-- The sorted eigenvalues of `Aᵀ * A` and `A * Aᵀ` agree up to `min (card m) (card n)`. -/
theorem eigenvalues_transpose_mul_self_eq_self_mul_transpose [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {k : ℕ}
    (hkm : k < Fintype.card m) (hkn : k < Fintype.card n) :
    (isHermitian_transpose_mul_self A).eigenvalues₀ ⟨k, hkn⟩ =
      (isHermitian_self_mul_transpose A).eigenvalues₀ ⟨k, hkm⟩ := by
  rw [← sq_singularValues_eq_eigenvalues_transpose_mul_self A ⟨k, hkn⟩,
    ← sq_singularValues_eq_eigenvalues_self_mul_transpose A ⟨k, hkm⟩]

end GramEigenvalues

section OrthogonalAndUnitaryCols
variable {m n p : Type*}

/-- Left multiplication by `Q ∈ orthogonalGroup m ℝ` preserves the Gram matrix `Aᵀ * A`. -/
theorem transpose_mul_self_orthogonal_mul [Fintype m] [DecidableEq m] {Q : Matrix m m ℝ}
    (hQ : Q ∈ orthogonalGroup m ℝ) (A : Matrix m n ℝ) : (Q * A)ᵀ * (Q * A) = Aᵀ * A := by
  have hQtQ : Qᵀ * Q = 1 := mem_unitaryGroup_iff'.mp hQ
  calc (Q * A)ᵀ * (Q * A) = Aᵀ * (Qᵀ * Q) * A := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Aᵀ * A := by rw [hQtQ, Matrix.mul_one]

/-- Left multiplication by a rectangular matrix `U` with orthonormal columns (`U.IsUnitaryCols`)
preserves all singular values. -/
theorem singularValues_toEuclideanLin_mul_of_isUnitaryCols [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {U : Matrix p m ℝ} (hU : U.IsUnitaryCols)
    (A : Matrix m n ℝ) :
    (U * A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  let _ : DecidableEq p := Classical.decEq p
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
  have hmul : (U * A).toEuclideanLin x = U.toEuclideanLin (A.toEuclideanLin x) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
  rw [hmul]; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    isUnitaryCols_iff.mp hU] using
    U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix p p ℝ) (A.toEuclideanLin x)

/-- Left multiplication by `Q ∈ orthogonalGroup m ℝ` preserves all singular values. -/
theorem singularValues_toEuclideanLin_orthogonal_mul [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ)
    (A : Matrix m n ℝ) :
    (Q * A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
  singularValues_toEuclideanLin_mul_of_isUnitaryCols (IsUnitaryCols.of_mem_unitaryGroup hQ) A

/-- Right multiplication by `Q ∈ orthogonalGroup n ℝ` preserves the target Gram matrix `A * Aᵀ`. -/
theorem mul_transpose_self_mul_orthogonal [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : (A * Q) * (A * Q)ᵀ = A * Aᵀ := by
  have hQQt : Q * Qᵀ = 1 := mem_unitaryGroup_iff.mp hQ
  calc (A * Q) * (A * Q)ᵀ = A * (Q * Qᵀ) * Aᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = A * Aᵀ := by rw [hQQt, Matrix.mul_one]

/-- Right multiplication by `Q ∈ orthogonalGroup n ℝ` preserves all singular values. -/
theorem singularValues_toEuclideanLin_mul_orthogonal [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) :
    (A * Q).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
  singularValues_toEuclideanLin_mul_unitary A ⟨Q, hQ⟩

end OrthogonalAndUnitaryCols

section PermutationAndSubmatrixEquiv
variable {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']

private lemma singularValues_toEuclideanLin_rowEquiv [DecidableEq n]
    (B : Matrix m n ℝ) (σ : m' ≃ m) :
    (B.submatrix σ id).toEuclideanLin.singularValues = B.toEuclideanLin.singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact σ.sum_comp (fun i ↦ ‖(B.toEuclideanLin x) i‖ ^ 2)

/-- Reindexing rows and columns along equivalences `σ : m' ≃ m` and `τ : n' ≃ n` preserves all
singular values. -/
theorem singularValues_toEuclideanLin_submatrix_equiv [DecidableEq n] [DecidableEq n']
    (A : Matrix m n ℝ) (σ : m' ≃ m) (τ : n' ≃ n) :
    (A.submatrix σ τ).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  let _ : DecidableEq m := Classical.decEq m
  have hcol : (A.submatrix id τ).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
    rw [← singularValues_toEuclideanLin_transpose (A.submatrix id τ),
      ← singularValues_toEuclideanLin_transpose A]
    exact singularValues_toEuclideanLin_rowEquiv Aᵀ τ
  exact (singularValues_toEuclideanLin_rowEquiv (A.submatrix id τ) σ).trans hcol

/-- Every permutation matrix `σ.permMatrix ℝ` lies in `orthogonalGroup n ℝ`. -/
theorem permMatrix_mem_orthogonalGroup [DecidableEq n] (σ : Equiv.Perm n) :
    σ.permMatrix ℝ ∈ orthogonalGroup n ℝ := by
  rw [mem_unitaryGroup_iff]; change σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1
  rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Right multiplication by a permutation matrix `σ.permMatrix ℝ` preserves all singular values. -/
theorem singularValues_toEuclideanLin_mul_permMatrix [DecidableEq n] (A : Matrix m n ℝ)
    (σ : Equiv.Perm n) :
    (A * σ.permMatrix ℝ).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
  singularValues_toEuclideanLin_mul_orthogonal A (permMatrix_mem_orthogonalGroup σ)

end PermutationAndSubmatrixEquiv

section ZeroBlocks
variable {m n p q : Type*}

/-- Appending a zero row block below `A` leaves the Gram matrix `Aᵀ * A` unchanged. -/
@[scoped simp] theorem transpose_fromRows_zero_mul_self [Fintype m] [Fintype p]
    (A : Matrix m n ℝ) :
    (fromRows A (0 : Matrix p n ℝ))ᵀ * fromRows A (0 : Matrix p n ℝ) = Aᵀ * A := by
  rw [transpose_fromRows, fromCols_mul_fromRows]; simp
/-- Prepending a zero row block above `A` leaves the Gram matrix `Aᵀ * A` unchanged. -/
@[scoped simp] theorem transpose_zero_fromRows_mul_self [Fintype m] [Fintype p]
    (A : Matrix m n ℝ) :
    (fromRows (0 : Matrix p n ℝ) A)ᵀ * fromRows (0 : Matrix p n ℝ) A = Aᵀ * A := by
  rw [transpose_fromRows, fromCols_mul_fromRows]; simp
/-- Appending a zero row block below `A` preserves all singular values. -/
@[scoped simp] theorem singularValues_toEuclideanLin_fromRows_zero [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] (A : Matrix m n ℝ) :
    (fromRows A (0 : Matrix p n ℝ)).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [toLpLin_apply, fromRows_mulVec]
/-- Prepending a zero row block above `A` preserves all singular values. -/
@[scoped simp] theorem singularValues_toEuclideanLin_zero_fromRows [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] (A : Matrix m n ℝ) :
    (fromRows (0 : Matrix p n ℝ) A).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [toLpLin_apply, fromRows_mulVec]
/-- Appending a zero column block to the right of `A` preserves all singular values. -/
@[scoped simp] theorem singularValues_toEuclideanLin_fromCols_zero [Fintype m] [Fintype n]
    [Fintype q] [DecidableEq n] [DecidableEq q] (A : Matrix m n ℝ) :
    (fromCols A (0 : Matrix m q ℝ)).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
  let _ : DecidableEq m := Classical.decEq m
  rw [← singularValues_toEuclideanLin_transpose (fromCols A (0 : Matrix m q ℝ)),
    transpose_fromCols, transpose_zero, singularValues_toEuclideanLin_fromRows_zero,
    singularValues_toEuclideanLin_transpose]
/-- Prepending a zero column block to the left of `A` preserves all singular values. -/
@[scoped simp] theorem singularValues_toEuclideanLin_zero_fromCols [Fintype m] [Fintype n]
    [Fintype q] [DecidableEq n] [DecidableEq q] (A : Matrix m n ℝ) :
    (fromCols (0 : Matrix m q ℝ) A).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
  let _ : DecidableEq m := Classical.decEq m
  rw [← singularValues_toEuclideanLin_transpose (fromCols (0 : Matrix m q ℝ) A),
    transpose_fromCols, transpose_zero, singularValues_toEuclideanLin_zero_fromRows,
    singularValues_toEuclideanLin_transpose]
end ZeroBlocks
end CharacterizationsAndInvariances

/-! ### 4. Spectral Norm Sandwiches and Inverse Row-Norm Bounds -/

section NormAndSingularValueBounds
open scoped Matrix.Norms.L2Operator

section RectangularBounds
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The maximum column norm of `A` is bounded above by the Euclidean operator norm `‖A‖`. -/
theorem maxColNorm_le_l2_opNorm (A : Matrix m n ℝ) : maxColNorm A ≤ ‖A‖ := by
  refine (maxColNorm_le_iff (norm_nonneg A)).mpr fun j ↦ ?_
  let e : EuclideanSpace ℝ n := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  have hAe : A.toEuclideanLin e = colVec A j := by
    ext i; simp [e, colVec, toLpLin_apply, mulVec_single]
  calc ‖colVec A j‖ = ‖A.toEuclideanLin e‖ := by rw [hAe]
    _ ≤ ‖A‖ * ‖e‖ := norm_toEuclideanLin_le_l2_opNorm A e
    _ = ‖A‖ := by rw [he, mul_one]

/-- The Euclidean operator norm `‖A‖` is at most `√(card n) * maxColNorm A`. -/
theorem l2_opNorm_le_sqrt_card_mul_maxColNorm (A : Matrix m n ℝ) :
    ‖A‖ ≤ Real.sqrt (Fintype.card n) * maxColNorm A := by
  refine l2_opNorm_le_of_bound (mul_nonneg (Real.sqrt_nonneg _) (maxColNorm_nonneg A)) fun x ↦ ?_
  have hexp : A.toEuclideanLin x = ∑ j : n, x j • colVec A j := by
    ext i; simp [colVec, toLpLin_apply, mulVec, dotProduct, mul_comm]
  calc ‖A.toEuclideanLin x‖ = ‖∑ j : n, x j • colVec A j‖ := by rw [hexp]
    _ ≤ ∑ j : n, ‖x j • colVec A j‖ := norm_sum_le _ _
    _ = ∑ j : n, ‖x j‖ * ‖colVec A j‖ := by simp only [norm_smul]
    _ ≤ ∑ j : n, ‖x j‖ * maxColNorm A := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_colVec_le_maxColNorm A j) (norm_nonneg _)
    _ = (∑ j : n, ‖x j‖) * maxColNorm A := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt (Fintype.card n) * ‖x‖) * maxColNorm A :=
        mul_le_mul_of_nonneg_right (PiLp.sum_norm_le_sqrt_card_mul_norm x) (maxColNorm_nonneg A)
    _ = (Real.sqrt (Fintype.card n) * maxColNorm A) * ‖x‖ := by ring

/-- Two-sided sandwich `maxColNorm A ≤ ‖A‖ ≤ √(card n) * maxColNorm A`. -/
theorem maxColNorm_le_l2_opNorm_and_le_sqrt_card (A : Matrix m n ℝ) :
    maxColNorm A ≤ ‖A‖ ∧ ‖A‖ ≤ Real.sqrt (Fintype.card n) * maxColNorm A :=
  ⟨maxColNorm_le_l2_opNorm A, l2_opNorm_le_sqrt_card_mul_maxColNorm A⟩

/-- The entrywise maximum norm `maxEntryNorm A` is at most the Euclidean operator norm `‖A‖`. -/
theorem maxEntryNorm_le_l2_opNorm (A : Matrix m n ℝ) : maxEntryNorm A ≤ ‖A‖ :=
  (maxEntryNorm_le_iff (norm_nonneg A)).mpr fun i j ↦ by
    simpa [Real.norm_eq_abs] using A.norm_apply_le_l2_opNorm i j

/-- The Euclidean operator norm `‖A‖` is at most `√(card m * card n) * maxEntryNorm A`. -/
theorem l2_opNorm_le_sqrt_card_mul_maxEntryNorm (A : Matrix m n ℝ) :
    ‖A‖ ≤ Real.sqrt (Fintype.card m * Fintype.card n) * maxEntryNorm A := by
  refine l2_opNorm_le_of_bound (mul_nonneg (Real.sqrt_nonneg _) (maxEntryNorm_nonneg A)) fun x ↦ ?_
  have hentry : ∀ i j, ‖A i j‖ ≤ maxEntryNorm A := fun i j ↦ by
    simpa [Real.norm_eq_abs] using abs_apply_le_maxEntryNorm A i j
  calc ‖A.toEuclideanLin x‖
      ≤ Real.sqrt (Fintype.card m) * maxEntryNorm A * Real.sqrt (Fintype.card n) * ‖x‖ :=
        norm_toEuclideanLin_le_of_entry_le hentry x
    _ = (Real.sqrt (Fintype.card m) * Real.sqrt (Fintype.card n)) * maxEntryNorm A * ‖x‖ := by
        ring
    _ = (Real.sqrt (Fintype.card m * Fintype.card n) * maxEntryNorm A) * ‖x‖ := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]

/-- Two-sided sandwich `maxEntryNorm A ≤ ‖A‖ ≤ √(card m * card n) * maxEntryNorm A`. -/
theorem maxEntryNorm_le_l2_opNorm_and_le_sqrt_card (A : Matrix m n ℝ) :
    maxEntryNorm A ≤ ‖A‖ ∧ ‖A‖ ≤ Real.sqrt (Fintype.card m * Fintype.card n) * maxEntryNorm A :=
  ⟨maxEntryNorm_le_l2_opNorm A, l2_opNorm_le_sqrt_card_mul_maxEntryNorm A⟩

end RectangularBounds

section SmallestSingularValueRowBounds
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every row of the inverse of a nonsingular square matrix `A` is nonzero. -/
theorem rowVec_inv_ne_zero {A : Matrix n n ℝ} (hA : IsUnit A) (i : n) : rowVec A⁻¹ i ≠ 0 := by
  intro h0
  have hmul : A⁻¹ * A = 1 := nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  have hii : (A⁻¹ * A) i i = 1 := by rw [hmul, one_apply_eq]
  have hzero : (A⁻¹ * A) i i = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : A⁻¹ i j = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ n ↦ v j) h0
    rw [hij, zero_mul]
  exact one_ne_zero (hii.symm.trans hzero)

/-- For a nonsingular square matrix `A` on `[Nonempty n]`, `A.minSingularValue` is at most
$\min_i \|(A^{-1})_{i, :}\|_2^{-1}$. -/
theorem minSingularValue_le_inf'_inv_norm_rowVec_inv [Nonempty n] {A : Matrix n n ℝ}
    (hA : IsUnit A) :
    A.minSingularValue ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖rowVec A⁻¹ i‖⁻¹) := by
  rw [Finset.le_inf'_iff]; intro i _
  have hrow_pos : 0 < ‖rowVec A⁻¹ i‖ := norm_pos_iff.mpr (rowVec_inv_ne_zero hA i)
  have hσ_pos : 0 < A.minSingularValue := minSingularValue_pos_of_isUnit hA
  have hle : ‖rowVec A⁻¹ i‖ ≤ (A.minSingularValue)⁻¹ :=
    calc ‖rowVec A⁻¹ i‖ = ‖colVec (A⁻¹)ᵀ i‖ := by rw [colVec_transpose]
      _ ≤ maxColNorm (A⁻¹)ᵀ := norm_colVec_le_maxColNorm (A⁻¹)ᵀ i
      _ ≤ ‖(A⁻¹)ᵀ‖ := maxColNorm_le_l2_opNorm (A⁻¹)ᵀ
      _ = ‖A⁻¹‖ := l2_opNorm_transpose A⁻¹
      _ = (A.minSingularValue)⁻¹ := l2_opNorm_inv_eq_inv_minSingularValue hA
  exact (le_inv_comm₀ hσ_pos hrow_pos).mpr hle

/-- For a nonsingular square matrix `A` on `[Nonempty n]`, $\min_i \|(A^{-1})_{i, :}\|_2^{-1}$ is at
most $\sqrt{|n|} \, \sigma_{\min}(A)$. -/
theorem inf'_inv_norm_rowVec_inv_le_sqrt_card_mul_minSingularValue [Nonempty n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖rowVec A⁻¹ i‖⁻¹) ≤
      Real.sqrt (Fintype.card n) * A.minSingularValue := by
  obtain ⟨i₀, hi₀⟩ := exists_norm_colVec_eq_maxColNorm (A⁻¹)ᵀ
  have hrow_pos : 0 < ‖rowVec A⁻¹ i₀‖ := norm_pos_iff.mpr (rowVec_inv_ne_zero hA i₀)
  have hσ_pos : 0 < A.minSingularValue := minSingularValue_pos_of_isUnit hA
  have hinv_le : (A.minSingularValue)⁻¹ ≤ Real.sqrt (Fintype.card n) * ‖rowVec A⁻¹ i₀‖ :=
    calc (A.minSingularValue)⁻¹ = ‖A⁻¹‖ := (l2_opNorm_inv_eq_inv_minSingularValue hA).symm
      _ = ‖(A⁻¹)ᵀ‖ := (l2_opNorm_transpose A⁻¹).symm
      _ ≤ Real.sqrt (Fintype.card n) * maxColNorm (A⁻¹)ᵀ :=
          l2_opNorm_le_sqrt_card_mul_maxColNorm (A⁻¹)ᵀ
      _ = Real.sqrt (Fintype.card n) * ‖rowVec A⁻¹ i₀‖ := by rw [← hi₀, colVec_transpose]
  have h1 : 1 ≤ ‖rowVec A⁻¹ i₀‖ * (Real.sqrt (Fintype.card n) * A.minSingularValue) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le hσ_pos.le
    rw [mul_inv_cancel₀ hσ_pos.ne'] at hmul; linarith
  exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans ((inv_le_iff_one_le_mul₀' hrow_pos).mpr h1)

/-- Two-sided inverse-row-norm sandwich for the smallest singular value of nonsingular `A`:
$\sigma_{\min}(A) \le \min_i \|(A^{-1})_{i, :}\|_2^{-1} \le \sqrt{|n|} \, \sigma_{\min}(A)$. -/
theorem minSingularValue_le_inf'_inv_norm_rowVec_inv_and_le_sqrt_card [Nonempty n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    A.minSingularValue ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖rowVec A⁻¹ i‖⁻¹) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖rowVec A⁻¹ i‖⁻¹) ≤
        Real.sqrt (Fintype.card n) * A.minSingularValue :=
  ⟨minSingularValue_le_inf'_inv_norm_rowVec_inv hA,
    inf'_inv_norm_rowVec_inv_le_sqrt_card_mul_minSingularValue hA⟩

end SmallestSingularValueRowBounds
end NormAndSingularValueBounds

/-! ### 5. Thompson Submatrix Singular-Value Interlacing and Block Upper-Triangular Bounds -/

section SubmatrixInterlacing
open scoped Matrix.Norms.L2Operator

private lemma singularValues_colSubmatrix_le {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n'] (A : Matrix m n ℝ) (g : n' ↪ n) (k : ℕ) :
    (A.submatrix id g).toEuclideanLin.singularValues k ≤ A.toEuclideanLin.singularValues k := by
  rcases lt_or_ge k (Fintype.card n') with hk | hk
  · have hcard : Fintype.card n' ≤ Fintype.card n := Fintype.card_le_of_embedding g
    have hH := isHermitian_transpose_mul_self A
    have hsub_eq : (hH.submatrix g).eigenvalues₀ ⟨k, hk⟩ =
        (isHermitian_transpose_mul_self (A.submatrix id g)).eigenvalues₀ ⟨k, hk⟩ := rfl
    have hsq : (A.submatrix id g).toEuclideanLin.singularValues k ^ 2 ≤
        A.toEuclideanLin.singularValues k ^ 2 := by
      rw [sq_singularValues_eq_eigenvalues_transpose_mul_self (A.submatrix id g) ⟨k, hk⟩, ← hsub_eq]
      exact (hH.eigenvalues₀_submatrix_le g ⟨k, hk⟩).trans_eq
        (sq_singularValues_eq_eigenvalues_transpose_mul_self A (Fin.castLE hcard ⟨k, hk⟩)).symm
    exact (sq_le_sq₀ ((A.submatrix id g).toEuclideanLin.singularValues_nonneg k)
      (A.toEuclideanLin.singularValues_nonneg k)).mp hsq
  · rw [(A.submatrix id g).toEuclideanLin.singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using hk)]
    exact A.toEuclideanLin.singularValues_nonneg k

private lemma singularValues_le_singularValues_colSubmatrix {m n n' : Type*} [Fintype m]
    [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (A : Matrix m n ℝ) (g : n' ↪ n) (k : ℕ) :
    A.toEuclideanLin.singularValues (k + (Fintype.card n - Fintype.card n')) ≤
      (A.submatrix id g).toEuclideanLin.singularValues k := by
  have hcard : Fintype.card n' ≤ Fintype.card n := Fintype.card_le_of_embedding g
  rcases lt_or_ge k (Fintype.card n') with hk | hk
  · have hH := isHermitian_transpose_mul_self A
    have hsub_eq : (hH.submatrix g).eigenvalues₀ ⟨k, hk⟩ =
        (isHermitian_transpose_mul_self (A.submatrix id g)).eigenvalues₀ ⟨k, hk⟩ := rfl
    let idx : Fin (Fintype.card n) := Fin.cast (Nat.add_sub_of_le hcard)
      (Fin.addNat (⟨k, hk⟩ : Fin (Fintype.card n')) (Fintype.card n - Fintype.card n'))
    have hidx_val : (idx : ℕ) = k + (Fintype.card n - Fintype.card n') := by simp [idx]
    have hsq : A.toEuclideanLin.singularValues (k + (Fintype.card n - Fintype.card n')) ^ 2 ≤
        (A.submatrix id g).toEuclideanLin.singularValues k ^ 2 := by
      rw [← hidx_val, sq_singularValues_eq_eigenvalues_transpose_mul_self A idx,
        sq_singularValues_eq_eigenvalues_transpose_mul_self (A.submatrix id g) ⟨k, hk⟩, ← hsub_eq]
      exact hH.eigenvalues₀_le_eigenvalues₀_submatrix g ⟨k, hk⟩
    exact (sq_le_sq₀ (A.toEuclideanLin.singularValues_nonneg _)
      ((A.submatrix id g).toEuclideanLin.singularValues_nonneg k)).mp hsq
  · have hge : Module.finrank ℝ (EuclideanSpace ℝ n) ≤
        k + (Fintype.card n - Fintype.card n') := by rw [finrank_euclideanSpace]; omega
    rw [A.toEuclideanLin.singularValues_of_finrank_le hge]
    exact (A.submatrix id g).toEuclideanLin.singularValues_nonneg k

variable {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n']

/-- **Thompson submatrix singular-value upper bound**: for any row embedding `f : m' ↪ m`, column
embedding `g : n' ↪ n`, and index `k : ℕ`, $\sigma_k(A[f, g]) \le \sigma_k(A)$. -/
theorem singularValues_submatrix_le (A : Matrix m n ℝ) (f : m' ↪ m) (g : n' ↪ n) (k : ℕ) :
    (A.submatrix f g).toEuclideanLin.singularValues k ≤ A.toEuclideanLin.singularValues k := by
  let _ : DecidableEq m := Classical.decEq m; let _ : DecidableEq m' := Classical.decEq m'
  let B : Matrix m n' ℝ := A.submatrix id g
  have hrow : (B.submatrix f id).toEuclideanLin.singularValues k ≤
      B.toEuclideanLin.singularValues k := by
    rw [← singularValues_toEuclideanLin_transpose (B.submatrix f id),
      ← singularValues_toEuclideanLin_transpose B]
    exact singularValues_colSubmatrix_le Bᵀ f k
  exact hrow.trans (singularValues_colSubmatrix_le A g k)

/-- **Thompson submatrix singular-value lower bound**: for any row embedding `f : m' ↪ m`, column
embedding `g : n' ↪ n`, and index `k : ℕ`,
$\sigma_{k + (|m| - |m'|) + (|n| - |n'|)}(A) \le \sigma_k(A[f, g])$. -/
theorem singularValues_le_singularValues_submatrix (A : Matrix m n ℝ) (f : m' ↪ m) (g : n' ↪ n)
    (k : ℕ) :
    A.toEuclideanLin.singularValues
        (k + (Fintype.card m - Fintype.card m') + (Fintype.card n - Fintype.card n')) ≤
      (A.submatrix f g).toEuclideanLin.singularValues k := by
  let _ : DecidableEq m := Classical.decEq m; let _ : DecidableEq m' := Classical.decEq m'
  let B : Matrix m n' ℝ := A.submatrix id g
  have hcol :=
    singularValues_le_singularValues_colSubmatrix A g (k + (Fintype.card m - Fintype.card m'))
  have hrow : B.toEuclideanLin.singularValues (k + (Fintype.card m - Fintype.card m')) ≤
      (B.submatrix f id).toEuclideanLin.singularValues k := by
    rw [← singularValues_toEuclideanLin_transpose B,
      ← singularValues_toEuclideanLin_transpose (B.submatrix f id)]
    exact singularValues_le_singularValues_colSubmatrix Bᵀ f k
  exact hcol.trans hrow

/-- **Thompson submatrix singular-value interlacing**: for embeddings `f : m' ↪ m` and `g : n' ↪ n`
and all `k : ℕ`,
$\sigma_{k + (|m| - |m'|) + (|n| - |n'|)}(A) \le \sigma_k(A[f, g]) \le \sigma_k(A)$. -/
theorem singularValues_submatrix_interlaces (A : Matrix m n ℝ) (f : m' ↪ m) (g : n' ↪ n) (k : ℕ) :
    A.toEuclideanLin.singularValues
        (k + (Fintype.card m - Fintype.card m') + (Fintype.card n - Fintype.card n')) ≤
      (A.submatrix f g).toEuclideanLin.singularValues k ∧
      (A.submatrix f g).toEuclideanLin.singularValues k ≤ A.toEuclideanLin.singularValues k :=
  ⟨singularValues_le_singularValues_submatrix A f g k, singularValues_submatrix_le A f g k⟩

/-- Taking a submatrix along embeddings `f : m' ↪ m` and `g : n' ↪ n` cannot increase the Euclidean
operator norm: `‖A.submatrix f g‖ ≤ ‖A‖`. -/
theorem l2_opNorm_submatrix_le (A : Matrix m n ℝ) (f : m' ↪ m) (g : n' ↪ n) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
  exact singularValues_submatrix_le A f g 0
end SubmatrixInterlacing

section BlockUpperTriangular
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A $2 \times 2$ block upper-triangular matrix `fromBlocks R B 0 T` with nonsingular diagonal
blocks `R` and `T` is nonsingular (`IsUnit`). -/
theorem isUnit_fromBlocks_upper {R : Matrix ι ι ℝ} (B : Matrix ι κ ℝ) {T : Matrix κ κ ℝ}
    (hR : IsUnit R) (hT : IsUnit T) : IsUnit (fromBlocks R B 0 T) := by
  rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
  exact (R.isUnit_iff_isUnit_det.mp hR).mul (T.isUnit_iff_isUnit_det.mp hT)

/-- Explicit block formula for the inverse of a $2 \times 2$ block upper-triangular matrix:
`(fromBlocks R B 0 T)⁻¹ = fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹`. -/
theorem fromBlocks_upper_inv {R : Matrix ι ι ℝ} (B : Matrix ι κ ℝ) {T : Matrix κ κ ℝ}
    (hR : IsUnit R) (hT : IsUnit T) :
    (fromBlocks R B 0 T)⁻¹ = fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hRR : R * R⁻¹ = 1 := mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR)
  have hTT : T * T⁻¹ = 1 := mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT)
  rw [fromBlocks_multiply]
  have h12 : R * (-R⁻¹ * B * T⁻¹) + B * T⁻¹ = 0 := by
    calc R * (-R⁻¹ * B * T⁻¹) + B * T⁻¹
        = -((R * R⁻¹) * B * T⁻¹) + B * T⁻¹ := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hRR, Matrix.one_mul, neg_add_cancel]
  rw [hRR, hTT, h12]; simp [fromBlocks_one]

omit [DecidableEq ι] in
private lemma norm_sq_add_minSingularValue_sq_le_fromRows [Nonempty κ]
    (B : Matrix ι κ ℝ) (T : Matrix κ κ ℝ) :
    ‖B‖ ^ 2 + T.minSingularValue ^ 2 ≤ ‖fromRows B T‖ ^ 2 := by
  have h0 : 0 < Module.finrank ℝ (EuclideanSpace ℝ κ) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  let v : EuclideanSpace ℝ κ := B.toEuclideanLin.rightSingularBasis ⟨0, h0⟩
  have hv : ‖v‖ = 1 := B.toEuclideanLin.rightSingularBasis.norm_eq_one ⟨0, h0⟩
  have hBv : ‖B.toEuclideanLin v‖ = ‖B‖ := by
    rw [LinearMap.norm_apply_rightSingularBasis, ← l2_opNorm_eq_singularValues_zero]
  have hTv : T.minSingularValue ≤ ‖T.toEuclideanLin v‖ := by
    simpa [hv] using T.minSingularValue_mul_norm_le v
  have hsum_sq : ‖B.toEuclideanLin v‖ ^ 2 + ‖T.toEuclideanLin v‖ ^ 2 =
      ‖(fromRows B T).toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]; simp [toLpLin_apply, fromRows_mulVec]
  calc ‖B‖ ^ 2 + T.minSingularValue ^ 2
      ≤ ‖B.toEuclideanLin v‖ ^ 2 + ‖T.toEuclideanLin v‖ ^ 2 := by
        rw [hBv]; exact add_le_add le_rfl (pow_le_pow_left₀ T.minSingularValue_nonneg hTv 2)
    _ = ‖(fromRows B T).toEuclideanLin v‖ ^ 2 := hsum_sq
    _ ≤ ‖fromRows B T‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_toEuclideanLin_le_l2_opNorm (fromRows B T) v).trans_eq (by rw [hv, mul_one])) 2

/-- **Block upper-triangular minimum singular value lower bound**: for nonsingular diagonal blocks
`R : Matrix ι ι ℝ` and `T : Matrix κ κ ℝ` on nonempty index types `[Nonempty ι] [Nonempty κ]` and
any bound `M : ℝ` satisfying `‖fromRows B T‖ ≤ M` and `R.minSingularValue ≤ M`,
`R.minSingularValue * T.minSingularValue / (√2 * M) ≤ (fromBlocks R B 0 T).minSingularValue`. -/
theorem minSingularValue_fromBlocks_upper_ge [Nonempty ι] [Nonempty κ]
    {R : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {T : Matrix κ κ ℝ} {M : ℝ}
    (hR : IsUnit R) (hT : IsUnit T) (hBT : ‖fromRows B T‖ ≤ M) (hRM : R.minSingularValue ≤ M) :
    R.minSingularValue * T.minSingularValue / (Real.sqrt 2 * M) ≤
      (fromBlocks R B 0 T).minSingularValue := by
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks R B 0 T
  have hU : IsUnit U := isUnit_fromBlocks_upper B hR hT
  have hσR : 0 < R.minSingularValue := minSingularValue_pos_of_isUnit hR
  have hσT : 0 < T.minSingularValue := minSingularValue_pos_of_isUnit hT
  have hσU : 0 < U.minSingularValue := minSingularValue_pos_of_isUnit hU
  have hM_pos : 0 < M := hσR.trans_le hRM
  have hBT_sq : ‖B‖ ^ 2 + T.minSingularValue ^ 2 ≤ M ^ 2 :=
    (norm_sq_add_minSingularValue_sq_le_fromRows B T).trans
      (pow_le_pow_left₀ (norm_nonneg _) hBT 2)
  have hR_sq : R.minSingularValue ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hσR.le hRM 2
  set c : ℝ := Real.sqrt 2 * M / (R.minSingularValue * T.minSingularValue)
  have hc_pos : 0 < c := div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hM_pos) (mul_pos hσR hσT)
  have hUinv_le : ‖U⁻¹‖ ≤ c := by
    refine l2_opNorm_le_of_bound hc_pos.le fun z ↦ ?_
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
    let y : EuclideanSpace ℝ κ := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
    have hz_sq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]; rfl
    let w : EuclideanSpace ℝ ι := x - B.toEuclideanLin (T⁻¹.toEuclideanLin y)
    have hblock_inl :
        R⁻¹ *ᵥ (z.ofLp ∘ Sum.inl) + (-R⁻¹ * B * T⁻¹) *ᵥ (z.ofLp ∘ Sum.inr) = R⁻¹ *ᵥ w.ofLp := by
      change R⁻¹ *ᵥ x.ofLp + (-R⁻¹ * B * T⁻¹) *ᵥ y.ofLp = R⁻¹ *ᵥ (x.ofLp - B *ᵥ (T⁻¹ *ᵥ y.ofLp))
      rw [Matrix.mulVec_sub, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, ← sub_eq_add_neg,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hUz_sq : ‖U⁻¹.toEuclideanLin z‖ ^ 2 =
        ‖R⁻¹.toEuclideanLin w‖ ^ 2 + ‖T⁻¹.toEuclideanLin y‖ ^ 2 := by
      rw [show U⁻¹ = fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹ from fromBlocks_upper_inv B hR hT,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
      simp only [toLpLin_apply, WithLp.ofLp_toLp, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
        hblock_inl, zero_mulVec, zero_add]; rfl
    have hTy : T.minSingularValue * ‖T⁻¹.toEuclideanLin y‖ ≤ ‖y‖ := by
      have h := norm_toEuclideanLin_le_l2_opNorm T⁻¹ y
      rwa [l2_opNorm_inv_eq_inv_minSingularValue hT, le_inv_mul_iff₀ hσT] at h
    have hw_mul : T.minSingularValue * ‖w‖ ≤ T.minSingularValue * ‖x‖ + ‖B‖ * ‖y‖ := by
      have hw1 : ‖w‖ ≤ ‖x‖ + ‖B‖ * ‖T⁻¹.toEuclideanLin y‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_toEuclideanLin_le_l2_opNorm B _))
      have hw2 := mul_le_mul_of_nonneg_left hw1 hσT.le
      have hBy : T.minSingularValue * (‖B‖ * ‖T⁻¹.toEuclideanLin y‖) ≤ ‖B‖ * ‖y‖ := by
        calc T.minSingularValue * (‖B‖ * ‖T⁻¹.toEuclideanLin y‖)
            = ‖B‖ * (T.minSingularValue * ‖T⁻¹.toEuclideanLin y‖) := by ring
          _ ≤ ‖B‖ * ‖y‖ := mul_le_mul_of_nonneg_left hTy (norm_nonneg B)
      linarith
    have hRw : R.minSingularValue * ‖R⁻¹.toEuclideanLin w‖ ≤ ‖w‖ := by
      have h := norm_toEuclideanLin_le_l2_opNorm R⁻¹ w
      rwa [l2_opNorm_inv_eq_inv_minSingularValue hR, le_inv_mul_iff₀ hσR] at h
    have h1 : (R.minSingularValue * T.minSingularValue) ^ 2 * ‖R⁻¹.toEuclideanLin w‖ ^ 2 ≤
        (T.minSingularValue ^ 2 + ‖B‖ ^ 2) * ‖z‖ ^ 2 := by
      have hRT_w : R.minSingularValue * T.minSingularValue * ‖R⁻¹.toEuclideanLin w‖ ≤
          T.minSingularValue * ‖x‖ + ‖B‖ * ‖y‖ := by
        calc R.minSingularValue * T.minSingularValue * ‖R⁻¹.toEuclideanLin w‖
            = T.minSingularValue * (R.minSingularValue * ‖R⁻¹.toEuclideanLin w‖) := by ring
          _ ≤ T.minSingularValue * ‖w‖ := mul_le_mul_of_nonneg_left hRw hσT.le
          _ ≤ T.minSingularValue * ‖x‖ + ‖B‖ * ‖y‖ := hw_mul
      have hsq1 := pow_le_pow_left₀ (by positivity) hRT_w 2
      rw [← hz_sq]; nlinarith [sq_nonneg (‖B‖ * ‖x‖ - T.minSingularValue * ‖y‖)]
    have h2 : (R.minSingularValue * T.minSingularValue) ^ 2 * ‖T⁻¹.toEuclideanLin y‖ ^ 2 ≤
        R.minSingularValue ^ 2 * ‖z‖ ^ 2 := by
      have hsq2 : (T.minSingularValue * ‖T⁻¹.toEuclideanLin y‖) ^ 2 ≤ ‖z‖ ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hTy 2).trans (by linarith [sq_nonneg ‖x‖])
      nlinarith [mul_le_mul_of_nonneg_left hsq2 (sq_nonneg R.minSingularValue)]
    have htot_sq : ‖U⁻¹.toEuclideanLin z‖ ^ 2 ≤ (c * ‖z‖) ^ 2 := by
      have hden : 0 < (R.minSingularValue * T.minSingularValue) ^ 2 :=
        sq_pos_of_pos (mul_pos hσR hσT)
      have hcle : (R.minSingularValue * T.minSingularValue) ^ 2 * ‖U⁻¹.toEuclideanLin z‖ ^ 2 ≤
          (R.minSingularValue * T.minSingularValue) ^ 2 * (c * ‖z‖) ^ 2 := by
        have hc_mul : (R.minSingularValue * T.minSingularValue) ^ 2 * (c * ‖z‖) ^ 2 =
            2 * M ^ 2 * ‖z‖ ^ 2 := by
          have hRT0 : R.minSingularValue * T.minSingularValue ≠ 0 := (mul_pos hσR hσT).ne'
          simp only [c, div_pow, mul_pow, Real.sq_sqrt two_pos.le]
          field_simp
        rw [hc_mul, hUz_sq]; nlinarith [sq_nonneg ‖z‖]
      exact le_of_mul_le_mul_left hcle hden
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_pos.le (norm_nonneg z))).mp htot_sq
  rw [l2_opNorm_inv_eq_inv_minSingularValue hU] at hUinv_le
  have hcinv : c⁻¹ = R.minSingularValue * T.minSingularValue / (Real.sqrt 2 * M) := by
    simp only [c, inv_div]
  rw [← hcinv]
  exact (inv_le_comm₀ hc_pos hσU).mpr hUinv_le

/-- **Intrinsic block upper-triangular minimum singular value lower bound**: for nonsingular
diagonal blocks `R : Matrix ι ι ℝ` and `T : Matrix κ κ ℝ` on nonempty index types,
`R.minSingularValue * T.minSingularValue / (√2 * max ‖fromRows B T‖ R.minSingularValue) ≤
  (fromBlocks R B 0 T).minSingularValue`. -/
theorem minSingularValue_fromBlocks_upper_ge_max [Nonempty ι] [Nonempty κ]
    {R : Matrix ι ι ℝ} (B : Matrix ι κ ℝ) {T : Matrix κ κ ℝ}
    (hR : IsUnit R) (hT : IsUnit T) :
    R.minSingularValue * T.minSingularValue /
        (Real.sqrt 2 * max ‖fromRows B T‖ R.minSingularValue) ≤
      (fromBlocks R B 0 T).minSingularValue :=
  minSingularValue_fromBlocks_upper_ge hR hT (le_max_left _ _) (le_max_right _ _)

end BlockUpperTriangular

end Papers.arxiv_2106_03138
