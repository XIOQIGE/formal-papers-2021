module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "On the partial sums of Riordan
   arrays", arXiv:2108.13537, https://arxiv.org/abs/2108.13537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Subgroups
public import Mathlib.Data.Nat.Fib.Basic

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Definitions, Partial Sums, and Column Partial Sums of Riordan Arrays

This module defines the column and row partial sum operators on infinite matrices, the summation
Riordan array $\Sigma = ((1 - x)^{-1}, x)$ and its inverse and transpose, row sums, diagonal sums,
and bivariate generating series in `(R⟦X⟧)⟦X⟧`, and formalizes Sections 1 and 2 of
`arXiv:2108.13537v1`.

## Main declarations

- **Summation matrices and partial sums**: `Papers.arxiv_2108_13537.sigmaArray`,
  `Papers.arxiv_2108_13537.sigmaInvArray`, `Papers.arxiv_2108_13537.sigmaTranspose`,
  `Papers.arxiv_2108_13537.sigmaInvTranspose`, `Papers.arxiv_2108_13537.colPartialSum`,
  `Papers.arxiv_2108_13537.rowPartialSum`, `Papers.arxiv_2108_13537.rowSum`,
  `Papers.arxiv_2108_13537.diagonalSum`.
- **Bivariate and specialized generating functions (§1)**: `Papers.arxiv_2108_13537.bivariateGF`,
  `Papers.arxiv_2108_13537.bivariateGF_riordan`, `Papers.arxiv_2108_13537.mk_rowSum_riordan`,
  `Papers.arxiv_2108_13537.mk_diagonalSum_riordan`,
  `Papers.arxiv_2108_13537.diagonalSum_pascal_eq_fib`,
  `Papers.arxiv_2108_13537.colPartialSum_pascal_eq_choose`.
- **Column partial sums (§2)**: `Papers.arxiv_2108_13537.colPartialSum_eq_sigma_mul`,
  `Papers.arxiv_2108_13537.bivariateGF_colPartialSum`,
  `Papers.arxiv_2108_13537.rowSum_colPartialSum`,
  `Papers.arxiv_2108_13537.diagonalSum_colPartialSum`,
  `Papers.arxiv_2108_13537.diagonalSum_colPartialSum_pascal`,
  `Papers.arxiv_2108_13537.inv_sigma_mul_riordan`.

## Source correspondence

Sections 1 and 2 of `main.tex` (`arXiv:2108.13537v1`):
- Generating functions of Riordan arrays, row sums, and diagonal sums (`main.tex:85-87`):
  `bivariateGF_riordan`, `mk_rowSum_riordan`, `mk_diagonalSum_riordan`,
  `diagonalSum_pascal_eq_fib`.
- Section 1 examples (`main.tex:92-134`, noting §1 temporarily swaps the labels "row partial sum"
  and "column partial sum" relative to §§2-8): `colPartialSum_pascal_eq_choose`,
  `colPartialSum_pascal_eq_choose_sub`, `colPartialSum_pascal_matrix_witness`,
  `rowPartialSum_pascal_matrix_witness`.
- Proposition (`main.tex:139-141`): `colPartialSum_eq_sigma_mul`.
- Bivariate generating function of column partial sums (`main.tex:168`):
  `bivariateGF_colPartialSum`.
- Corollary (`main.tex:169-171`) and Example (`main.tex:178`): `rowSum_colPartialSum`,
  `diagonalSum_colPartialSum`, `diagonalSum_colPartialSum_pascal`.
- Proposition (`main.tex:179-181`): `inv_sigma_mul_riordan`.

## Formalization Notes

Section 1 (`main.tex:90, 118, 122`) momentarily swaps the phrases "row partial sum" and "column
partial sum" compared to Sections 2-8; we follow the consistent convention of Sections 2-8, and at
`main.tex:104` the binomial formula `choose (n + 1) (n - k)` is recorded under `k ≤ n` (while
`choose (n + 1) (k + 1)` holds unconditionally for all `n, k`).
-/

public section

namespace Papers.arxiv_2108_13537

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### 1. Summation Arrays and Partial Sum Operators -/

section SummationArrays

variable (R : Type*) [CommRing R]

/-- The column-summation Riordan array $\Sigma = ((1 - x)^{-1}, x)$ over a commutative ring `R`.
-/
noncomputable def sigmaArray : RiordanArray R where
  g := invOneSubX R
  f := PowerSeries.X
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := PowerSeries.constantCoeff_X
  isUnit_coeff_one_f := by simp

/-- Unfolding formula for `sigmaArray`. -/
theorem sigmaArray_def :
    sigmaArray R = ⟨invOneSubX R, PowerSeries.X, by simp, PowerSeries.constantCoeff_X, by simp⟩ :=
  by rfl

/-- First generating series of `sigmaArray R`. -/
@[simp]
theorem sigmaArray_g : (sigmaArray R).g = invOneSubX R := by rfl

/-- Second generating series of `sigmaArray R`. -/
@[simp]
theorem sigmaArray_f : (sigmaArray R).f = PowerSeries.X := by rfl

/-- `sigmaArray R` is normalized. -/
theorem isNormalized_sigmaArray : (sigmaArray R).IsNormalized := by
  rw [RiordanArray.isNormalized_iff, sigmaArray_g, constantCoeff_invOneSubX]

/-- Entry evaluation for `sigmaArray R`: `1` on and below the main diagonal, `0` above. -/
@[simp]
theorem sigmaArray_entry (n k : ℕ) :
    (sigmaArray R).entry n k = if k ≤ n then 1 else 0 := by
  rw [RiordanArray.entry_def, sigmaArray_g, sigmaArray_f, PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · rw [coeff_invOneSubX]
  · rfl

/-- The inverse summation Riordan array $\Sigma^{-1} = (1 - x, x)$ over `R`. -/
noncomputable def sigmaInvArray : RiordanArray R where
  g := 1 - PowerSeries.X
  f := PowerSeries.X
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := PowerSeries.constantCoeff_X
  isUnit_coeff_one_f := by simp

/-- Unfolding formula for `sigmaInvArray`. -/
theorem sigmaInvArray_def :
    sigmaInvArray R =
      ⟨1 - PowerSeries.X, PowerSeries.X, by simp, PowerSeries.constantCoeff_X, by simp⟩ :=
  by rfl

/-- First generating series of `sigmaInvArray R`. -/
@[simp]
theorem sigmaInvArray_g : (sigmaInvArray R).g = 1 - PowerSeries.X := by rfl

/-- Second generating series of `sigmaInvArray R`. -/
@[simp]
theorem sigmaInvArray_f : (sigmaInvArray R).f = PowerSeries.X := by rfl

/-- Entry evaluation for `sigmaInvArray R`: `1` on the diagonal, `-1` on the first subdiagonal,
and `0` elsewhere. -/
@[simp]
theorem sigmaInvArray_entry (n k : ℕ) :
    (sigmaInvArray R).entry n k = if n = k then 1 else if n = k + 1 then -1 else 0 := by
  rw [RiordanArray.entry_def, sigmaInvArray_g, sigmaInvArray_f, PowerSeries.coeff_mul_X_pow']
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
    have hsub0 : n - k = 0 ↔ n = k := by omega
    have hsub1 : n - k = 1 ↔ n = k + 1 := by omega
    simp only [hsub0, hsub1]
    split_ifs <;> try omega
    all_goals simp
  · rw [ite_eq_right hk]
    have hnk : n ≠ k := by omega
    have hnk1 : n ≠ k + 1 := by omega
    simp [hnk, hnk1]

/-- Product identity `sigmaArray R * sigmaInvArray R = 1`. -/
@[simp]
theorem sigmaArray_mul_sigmaInvArray : sigmaArray R * sigmaInvArray R = 1 := by
  ext : 1
  · rw [RiordanArray.mul_g, sigmaArray_g, sigmaArray_f, sigmaInvArray_g, PowerSeries.X_subst,
      invOneSubX_mul_one_sub_X, RiordanArray.one_g]
  · rw [RiordanArray.mul_f, sigmaArray_f, sigmaInvArray_f, PowerSeries.X_subst, RiordanArray.one_f]

/-- Product identity `sigmaInvArray R * sigmaArray R = 1`. -/
@[simp]
theorem sigmaInvArray_mul_sigmaArray : sigmaInvArray R * sigmaArray R = 1 := by
  ext : 1
  · rw [RiordanArray.mul_g, sigmaInvArray_g, sigmaInvArray_f, sigmaArray_g, PowerSeries.X_subst,
      one_sub_X_mul_invOneSubX, RiordanArray.one_g]
  · rw [RiordanArray.mul_f, sigmaInvArray_f, sigmaArray_f, PowerSeries.X_subst, RiordanArray.one_f]

/-- Group inverse of `sigmaArray R` is `sigmaInvArray R`. -/
@[simp]
theorem inv_sigmaArray : (sigmaArray R)⁻¹ = sigmaInvArray R := by
  rw [_root_.inv_eq_iff_mul_eq_one, sigmaArray_mul_sigmaInvArray]

/-- Group inverse of `sigmaInvArray R` is `sigmaArray R`. -/
@[simp]
theorem inv_sigmaInvArray : (sigmaInvArray R)⁻¹ = sigmaArray R := by
  rw [_root_.inv_eq_iff_mul_eq_one, sigmaInvArray_mul_sigmaArray]

/-- Transpose $\Sigma^T$ of `sigmaArray R`: upper-triangular matrix of all `1`s on and above the
diagonal. -/
noncomputable def sigmaTranspose : Matrix ℕ ℕ R :=
  Matrix.transpose (sigmaArray R).toMatrix

/-- Unfolding formula for `sigmaTranspose`. -/
theorem sigmaTranspose_def : sigmaTranspose R = Matrix.transpose (sigmaArray R).toMatrix := by
  rfl

/-- Entry evaluation for `sigmaTranspose`. -/
@[simp]
theorem sigmaTranspose_apply (n k : ℕ) :
    sigmaTranspose R n k = if n ≤ k then 1 else 0 := by
  rw [sigmaTranspose_def, Matrix.transpose_apply, RiordanArray.toMatrix_apply, sigmaArray_entry]

/-- Transpose $(\Sigma^{-1})^T = (1 - x, x)^T$ of `sigmaInvArray R`. -/
noncomputable def sigmaInvTranspose : Matrix ℕ ℕ R :=
  Matrix.transpose (sigmaInvArray R).toMatrix

/-- Unfolding formula for `sigmaInvTranspose`. -/
theorem sigmaInvTranspose_def :
    sigmaInvTranspose R = Matrix.transpose (sigmaInvArray R).toMatrix := by
  rfl

/-- Entry evaluation for `sigmaInvTranspose`. -/
@[simp]
theorem sigmaInvTranspose_apply (n k : ℕ) :
    sigmaInvTranspose R n k =
      if k = n then 1 else if k = n + 1 then -1 else 0 := by
  rw [sigmaInvTranspose_def, Matrix.transpose_apply, RiordanArray.toMatrix_apply,
    sigmaInvArray_entry]

end SummationArrays

section PartialSumOps

variable {R : Type*} [AddCommMonoid R]

/-- The column partial sum of an infinite matrix `M`, with `(n, k)`-entry `∑ i ≤ n, M i k`. -/
def colPartialSum (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ ∑ i ∈ Finset.range (n + 1), M i k

/-- Unfolding formula for `colPartialSum`. -/
theorem colPartialSum_def (M : Matrix ℕ ℕ R) :
    colPartialSum M = Matrix.of fun n k ↦ ∑ i ∈ Finset.range (n + 1), M i k := by
  rfl

/-- Entry evaluation for `colPartialSum`. -/
@[simp]
theorem colPartialSum_apply (M : Matrix ℕ ℕ R) (n k : ℕ) :
    colPartialSum M n k = ∑ i ∈ Finset.range (n + 1), M i k := by
  rfl

/-- The row partial sum of an infinite matrix `M`, with `(n, k)`-entry `∑ i ≤ k, M n i`. -/
def rowPartialSum (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ ∑ i ∈ Finset.range (k + 1), M n i

/-- Unfolding formula for `rowPartialSum`. -/
theorem rowPartialSum_def (M : Matrix ℕ ℕ R) :
    rowPartialSum M = Matrix.of fun n k ↦ ∑ i ∈ Finset.range (k + 1), M n i := by
  rfl

/-- Entry evaluation for `rowPartialSum`. -/
@[simp]
theorem rowPartialSum_apply (M : Matrix ℕ ℕ R) (n k : ℕ) :
    rowPartialSum M n k = ∑ i ∈ Finset.range (k + 1), M n i := by
  rfl

/-- The `n`-th row sum `∑ k ≤ n, M n k` of a lower-triangular matrix `M`. -/
def rowSum (M : Matrix ℕ ℕ R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), M n k

/-- Unfolding formula for `rowSum`. -/
theorem rowSum_def (M : Matrix ℕ ℕ R) (n : ℕ) :
    rowSum M n = ∑ k ∈ Finset.range (n + 1), M n k := by
  rfl

/-- The `n`-th diagonal sum `∑ k ≤ n, M (n - k) k` of an infinite matrix `M`. -/
def diagonalSum (M : Matrix ℕ ℕ R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), M (n - k) k

/-- Unfolding formula for `diagonalSum`. -/
theorem diagonalSum_def (M : Matrix ℕ ℕ R) (n : ℕ) :
    diagonalSum M n = ∑ k ∈ Finset.range (n + 1), M (n - k) k := by
  rfl

/-- Column partial sum of a lower-triangular matrix is lower triangular. -/
theorem isLowerTriangular_colPartialSum {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) :
    (colPartialSum M).IsLowerTriangular := by
  intro n k hnk
  have hlt : n < k := OrderDual.toDual_lt_toDual.mp hnk
  rw [colPartialSum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hlt
  exact hM (OrderDual.toDual_lt_toDual.mpr hik)

end PartialSumOps

/-! ### 2. Bivariate, Row-Sum, and Diagonal-Sum Generating Functions (§1) -/

section BivariateCore

/-- The bivariate generating series `∑ k, (∑ n, M n k · Xⁿ) Yᵏ` of an infinite matrix `M`,
represented in `(R⟦X⟧)⟦X⟧` where the outer indeterminate represents `y` and the inner represents
`x`. -/
noncomputable def bivariateGF {R : Type*} (M : Matrix ℕ ℕ R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun n ↦ M n k

/-- Unfolding formula for `bivariateGF`. -/
theorem bivariateGF_def {R : Type*} (M : Matrix ℕ ℕ R) :
    bivariateGF M = PowerSeries.mk fun k ↦ PowerSeries.mk fun n ↦ M n k := by
  rfl

/-- Column generating series `[yᵏ] bivariateGF M`. -/
@[simp]
theorem coeff_bivariateGF {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (k : ℕ) :
    PowerSeries.coeff k (bivariateGF M) = PowerSeries.mk fun n ↦ M n k := by
  rw [bivariateGF_def, PowerSeries.coeff_mk]

/-- Entry extraction `[xⁿ][yᵏ] bivariateGF M = M n k`. -/
theorem coeff_coeff_bivariateGF {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff k (bivariateGF M)) = M n k := by
  rw [coeff_bivariateGF, PowerSeries.coeff_mk]

end BivariateCore

section GeneratingFunctions

variable {R : Type*} [CommRing R]

/-- Generating series of `(1 - Y * C f)⁻¹` in `(R⟦X⟧)⟦X⟧`:
`(1 - Y * C f) * mk (fun k ↦ f ^ k) = 1`. -/
theorem one_sub_X_mul_C_mul_mk_pow (f : R⟦X⟧) :
    (1 - PowerSeries.X * PowerSeries.C f) * PowerSeries.mk (fun k ↦ f ^ k) = 1 := by
  refine PowerSeries.ext fun k ↦ ?_
  cases k with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_zero_X_mul,
      sub_zero, pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_one]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ',
      sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- Explicit inverse `invOfUnit (1 - Y * C f) 1 = mk (fun k ↦ f ^ k)` in `(R⟦X⟧)⟦X⟧`. -/
theorem invOfUnit_one_sub_X_mul_C (f : R⟦X⟧) :
    PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C f) 1 =
      PowerSeries.mk fun k ↦ f ^ k := by
  refine eq_comm.mp ?_
  calc
    PowerSeries.mk (fun k ↦ f ^ k)
      = ((PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C f) 1) *
          (1 - PowerSeries.X * PowerSeries.C f)) * PowerSeries.mk (fun k ↦ f ^ k) := by
        rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C f) 1 *
          ((1 - PowerSeries.X * PowerSeries.C f) * PowerSeries.mk (fun k ↦ f ^ k)) :=
        mul_assoc _ _ _
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C f) 1 := by
        rw [one_sub_X_mul_C_mul_mk_pow, mul_one]

/-- Bivariate generating series of a Riordan array `D`:
`bivariateGF D.toMatrix = C D.g * invOfUnit (1 - Y * C D.f) 1`. -/
theorem bivariateGF_riordan (D : RiordanArray R) :
    bivariateGF D.toMatrix =
      PowerSeries.C D.g * PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 := by
  rw [invOfUnit_one_sub_X_mul_C]
  ext k n
  rw [coeff_coeff_bivariateGF, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    RiordanArray.toMatrix_apply, RiordanArray.entry_def]

/-- Cleared-denominator bivariate generating function identity for a Riordan array `D`:
`(1 - Y * C D.f) * bivariateGF D.toMatrix = C D.g`. -/
theorem one_sub_X_mul_C_mul_bivariateGF_riordan (D : RiordanArray R) :
    (1 - PowerSeries.X * PowerSeries.C D.f) * bivariateGF D.toMatrix = PowerSeries.C D.g := by
  rw [bivariateGF_riordan, ← mul_assoc, mul_comm _ (PowerSeries.C D.g), mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]

/-- Generating function of the row sums of a Riordan array `D = (g, f)`:
`mk (rowSum D.toMatrix) = D.g * (invOneSubX R).subst D.f`. -/
theorem mk_rowSum_riordan (D : RiordanArray R) :
    PowerSeries.mk (rowSum D.toMatrix) = D.g * (invOneSubX R).subst D.f := by
  have heq :
      rowSum D.toMatrix = D.toMatrix.ltMulVec fun k ↦ PowerSeries.coeff k (invOneSubX R) := by
    ext n
    rw [rowSum_def, Matrix.ltMulVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_invOneSubX, mul_one, RiordanArray.toMatrix_apply]
  rw [heq, D.mk_ltMulVec_toMatrix]

/-- Cleared-denominator row-sum generating function identity for a Riordan array `D = (g, f)`:
`(1 - D.f) * mk (rowSum D.toMatrix) = D.g`. -/
theorem one_sub_f_mul_mk_rowSum_riordan (D : RiordanArray R) :
    (1 - D.f) * PowerSeries.mk (rowSum D.toMatrix) = D.g := by
  rw [mk_rowSum_riordan, ← mul_assoc]
  have h1 : (1 - D.f) * D.g = D.g * (1 - PowerSeries.X : R⟦X⟧).subst D.f := by
    rw [PowerSeries.subst_sub D.hasSubst_f, PowerSeries.subst_one, PowerSeries.subst_X D.hasSubst_f,
      mul_comm]
  rw [h1, mul_assoc, ← PowerSeries.subst_mul D.hasSubst_f, one_sub_X_mul_invOneSubX,
    PowerSeries.subst_one, mul_one]

/-- Explicit `invOfUnit` formula for the row-sum generating series of `D = (g, f)`:
`mk (rowSum D.toMatrix) = D.g * invOfUnit (1 - D.f) 1`. -/
theorem mk_rowSum_riordan_eq_invOfUnit (D : RiordanArray R) :
    PowerSeries.mk (rowSum D.toMatrix) = D.g * PowerSeries.invOfUnit (1 - D.f) 1 := by
  have hc : PowerSeries.constantCoeff (1 - D.f) = ((1 : Rˣ) : R) := by
    simp [D.constantCoeff_f]
  calc
    PowerSeries.mk (rowSum D.toMatrix)
      = (PowerSeries.invOfUnit (1 - D.f) 1 * (1 - D.f)) * PowerSeries.mk (rowSum D.toMatrix) := by
        rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]
    _ = PowerSeries.invOfUnit (1 - D.f) 1 * ((1 - D.f) * PowerSeries.mk (rowSum D.toMatrix)) :=
        mul_assoc _ _ _
    _ = D.g * PowerSeries.invOfUnit (1 - D.f) 1 := by
        rw [one_sub_f_mul_mk_rowSum_riordan, mul_comm]

private lemma coeff_subst_invOneSubX_mul (g ψ : R⟦X⟧) (hψ : PowerSeries.constantCoeff ψ = 0)
    (n : ℕ) :
    PowerSeries.coeff n (g * (invOneSubX R).subst ψ) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (g * ψ ^ k) := by
  rw [PowerSeries.coeff_mul]
  have hsub : ∀ m ≤ n,
      PowerSeries.coeff m ((invOneSubX R).subst ψ) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff m (ψ ^ k) := by
    intro m hm
    rw [PowerSeries.coeff_subst_eq_sum_range (invOneSubX R) hψ m]
    simp_rw [coeff_invOneSubX, one_smul]
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk2 ↦ ?_
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hm))
    · simp only [Finset.mem_range, not_lt] at hk2
      have hord : (m : ℕ∞) < (ψ ^ k).order :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk2))
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hψ)
      rw [PowerSeries.coeff_of_lt_order m hord]
  have hcalc :
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 g *
          PowerSeries.coeff p.2 ((invOneSubX R).subst ψ) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 g * ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff p.2 (ψ ^ k) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [hsub p.2 hp2]
  rw [hcalc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mul]

/-- Generating function of the diagonal sums of a Riordan array `D = (g, f)`:
`mk (diagonalSum D.toMatrix) = D.g * (invOneSubX R).subst (X * D.f)`. -/
theorem mk_diagonalSum_riordan (D : RiordanArray R) :
    PowerSeries.mk (diagonalSum D.toMatrix) =
      D.g * (invOneSubX R).subst (PowerSeries.X * D.f) := by
  ext n
  rw [PowerSeries.coeff_mk, diagonalSum_def,
    coeff_subst_invOneSubX_mul D.g (PowerSeries.X * D.f) (by simp)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [RiordanArray.toMatrix_apply, RiordanArray.entry_def, mul_pow,
    ← mul_assoc D.g (PowerSeries.X ^ k), mul_comm D.g (PowerSeries.X ^ k), mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_left hkn]

/-- Cleared-denominator diagonal-sum generating function identity for a Riordan array `D`:
`(1 - X * D.f) * mk (diagonalSum D.toMatrix) = D.g`. -/
theorem one_sub_X_mul_f_mul_mk_diagonalSum_riordan (D : RiordanArray R) :
    (1 - PowerSeries.X * D.f) * PowerSeries.mk (diagonalSum D.toMatrix) = D.g := by
  have hs : PowerSeries.HasSubst (PowerSeries.X * D.f) := .of_constantCoeff_zero' (by simp)
  rw [mk_diagonalSum_riordan, ← mul_assoc]
  have h1 :
      (1 - PowerSeries.X * D.f) * D.g =
        D.g * (1 - PowerSeries.X : R⟦X⟧).subst (PowerSeries.X * D.f) := by
    rw [PowerSeries.subst_sub hs, PowerSeries.subst_one, PowerSeries.subst_X hs, mul_comm]
  rw [h1, mul_assoc, ← PowerSeries.subst_mul hs, one_sub_X_mul_invOneSubX,
    PowerSeries.subst_one, mul_one]

/-- Explicit `invOfUnit` formula for the diagonal-sum generating series of `D = (g, f)`. -/
theorem mk_diagonalSum_riordan_eq_invOfUnit (D : RiordanArray R) :
    PowerSeries.mk (diagonalSum D.toMatrix) =
      D.g * PowerSeries.invOfUnit (1 - PowerSeries.X * D.f) 1 := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X * D.f) = ((1 : Rˣ) : R) := by simp
  calc
    PowerSeries.mk (diagonalSum D.toMatrix)
      = (PowerSeries.invOfUnit (1 - PowerSeries.X * D.f) 1 * (1 - PowerSeries.X * D.f)) *
          PowerSeries.mk (diagonalSum D.toMatrix) := by
        rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X * D.f) 1 *
          ((1 - PowerSeries.X * D.f) * PowerSeries.mk (diagonalSum D.toMatrix)) := mul_assoc _ _ _
    _ = D.g * PowerSeries.invOfUnit (1 - PowerSeries.X * D.f) 1 := by
        rw [one_sub_X_mul_f_mul_mk_diagonalSum_riordan, mul_comm]

end GeneratingFunctions

/-! ### 3. Section 1 Examples: Pascal's Triangle and Fibonacci Diagonal Sums -/

section SectionOneExamples

/-- Section 1 (`main.tex:87`): the diagonal sums of Pascal's array are the shifted Fibonacci
numbers `F_{n+1}`. -/
theorem diagonalSum_pascal_eq_fib (n : ℕ) :
    diagonalSum (RiordanArray.pascal ℤ).toMatrix n = (Nat.fib (n + 1) : ℤ) := by
  have hdiag : (1 - PowerSeries.X - PowerSeries.X ^ 2) *
      PowerSeries.mk (diagonalSum (RiordanArray.pascal ℤ).toMatrix) = (1 : ℤ⟦X⟧) := by
    have hd := one_sub_X_mul_f_mul_mk_diagonalSum_riordan (RiordanArray.pascal ℤ)
    have hmul := congrArg ((1 - PowerSeries.X) * ·) hd
    rw [RiordanArray.pascal_g, one_sub_X_mul_invOneSubX] at hmul
    have hcoef : (1 - PowerSeries.X) * (1 - PowerSeries.X * (RiordanArray.pascal ℤ).f) =
        (1 - PowerSeries.X - PowerSeries.X ^ 2 : ℤ⟦X⟧) := by
      rw [RiordanArray.pascal_f]
      have hx : (1 - PowerSeries.X) * (PowerSeries.X * (PowerSeries.X * invOneSubX ℤ)) =
          PowerSeries.X ^ 2 := by
        calc
          (1 - PowerSeries.X) * (PowerSeries.X * (PowerSeries.X * invOneSubX ℤ))
            = PowerSeries.X * PowerSeries.X * ((1 - PowerSeries.X) * invOneSubX ℤ) := by ring
          _ = PowerSeries.X ^ 2 := by rw [one_sub_X_mul_invOneSubX, mul_one, sq]
      calc
        (1 - PowerSeries.X) * (1 - PowerSeries.X * (PowerSeries.X * invOneSubX ℤ))
          = (1 - PowerSeries.X) -
              (1 - PowerSeries.X) * (PowerSeries.X * (PowerSeries.X * invOneSubX ℤ)) := by ring
        _ = 1 - PowerSeries.X - PowerSeries.X ^ 2 := by rw [hx]
    rwa [← mul_assoc, hcoef] at hmul
  have hfib : (1 - PowerSeries.X - PowerSeries.X ^ 2 : ℤ⟦X⟧) *
      PowerSeries.mk (fun k ↦ (Nat.fib (k + 1) : ℤ)) = 1 := by
    ext k
    rcases k with _ | _ | k
    · simp
    · rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
      simp [Nat.fib_one, Nat.fib_two]
    · rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
      simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, show k + 2 ≠ 0 by omega]
      have hsub : k + 2 - 2 + 1 = k + 1 := by omega
      have hk1 : k + 1 + 1 = k + 2 := rfl
      have hk2 : k + 2 + 1 = k + 3 := rfl
      have hrec : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
      rw [hsub, hk1, hk2, hrec, Nat.cast_add]
      ring
  have hu : IsUnit (1 - PowerSeries.X - PowerSeries.X ^ 2 : ℤ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hcoeff := congrArg (PowerSeries.coeff n) (hu.mul_left_cancel (hdiag.trans hfib.symm))
  simpa only [PowerSeries.coeff_mk] using hcoeff

private lemma sum_range_choose_eq_choose_succ (n k : ℕ) :
    ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, zero_add]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (by omega)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) k, add_comm]

/-- Section 1 (`main.tex:104`, hockey-stick identity): for every `n, k : ℕ`,
`colPartialSum (pascal R).toMatrix n k = choose (n + 1) (k + 1)`. -/
theorem colPartialSum_pascal_eq_choose (R : Type*) [CommRing R] (n k : ℕ) :
    colPartialSum (RiordanArray.pascal R).toMatrix n k = ((n + 1).choose (k + 1) : R) := by
  rw [colPartialSum_apply]
  have hsum : ∑ i ∈ Finset.range (n + 1), (RiordanArray.pascal R).toMatrix i k =
      ((∑ i ∈ Finset.range (n + 1), i.choose k : ℕ) : R) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RiordanArray.toMatrix_apply, RiordanArray.pascal_entry]
  rw [hsum, sum_range_choose_eq_choose_succ]

/-- Section 1 (`main.tex:104`): when `k ≤ n`, `colPartialSum (pascal R).toMatrix n k` equals
`choose (n + 1) (n - k)`. -/
theorem colPartialSum_pascal_eq_choose_sub (R : Type*) [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    colPartialSum (RiordanArray.pascal R).toMatrix n k = ((n + 1).choose (n - k) : R) := by
  rw [colPartialSum_pascal_eq_choose]
  have hsymm : (n + 1).choose (k + 1) = (n + 1).choose (n - k) := by
    rw [← Nat.choose_symm (show k + 1 ≤ n + 1 by omega), show n + 1 - (k + 1) = n - k by omega]
  rw [hsymm]

/-- Section 1 Example (`main.tex:107-115`): entrywise verification of the column partial sums of
Pascal's triangle (e.g., entry `(6, 3) = 35` and `(5, 2) = 20`). -/
theorem colPartialSum_pascal_matrix_witness :
    colPartialSum (RiordanArray.pascal ℤ).toMatrix 4 1 = 10 ∧
      colPartialSum (RiordanArray.pascal ℤ).toMatrix 5 2 = 20 ∧
      colPartialSum (RiordanArray.pascal ℤ).toMatrix 6 3 = 35 ∧
      colPartialSum (RiordanArray.pascal ℤ).toMatrix 3 4 = 0 := by
  simp only [colPartialSum_pascal_eq_choose]
  decide

/-- Section 1 Example (`main.tex:120-134`): row partial sums of Pascal's triangle satisfy
`rowPartialSum (pascal R).toMatrix n k = ∑ i ∈ range (k + 1), n.choose i`. -/
theorem rowPartialSum_pascal_eq_sum_choose (R : Type*) [CommRing R] (n k : ℕ) :
    rowPartialSum (RiordanArray.pascal R).toMatrix n k =
      ∑ i ∈ Finset.range (k + 1), (n.choose i : R) := by
  rw [rowPartialSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RiordanArray.toMatrix_apply, RiordanArray.pascal_entry]

/-- Section 1 Example (`main.tex:124-132`): concrete `7 × 7` entry witnesses for the row partial
sums of Pascal's triangle. -/
theorem rowPartialSum_pascal_matrix_witness :
    rowPartialSum (RiordanArray.pascal ℤ).toMatrix 4 2 = 11 ∧
      rowPartialSum (RiordanArray.pascal ℤ).toMatrix 5 4 = 31 ∧
      rowPartialSum (RiordanArray.pascal ℤ).toMatrix 6 4 = 57 ∧
      rowPartialSum (RiordanArray.pascal ℤ).toMatrix 6 6 = 64 := by
  simp only [rowPartialSum_pascal_eq_sum_choose]
  decide

end SectionOneExamples

/-! ### 4. Section 2: Column Partial Sum of a Riordan Array -/

section ColumnPartialSum

variable {R : Type*} [CommRing R]

/-- Section 2 Proposition (`main.tex:139-141`): the column partial sum of a Riordan array
`D = (g, f)` is the Riordan array `sigmaArray R * D = (g / (1 - x), f)`. -/
theorem colPartialSum_eq_sigma_mul (D : RiordanArray R) :
    colPartialSum D.toMatrix = (sigmaArray R * D).toMatrix ∧
      (sigmaArray R * D).g = D.g * invOneSubX R ∧
      (sigmaArray R * D).f = D.f := by
  refine ⟨?_, ?_, ?_⟩
  · ext n k
    rw [colPartialSum_apply, RiordanArray.toMatrix_mul, Matrix.ltMul_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [RiordanArray.toMatrix_apply, RiordanArray.toMatrix_apply, sigmaArray_entry,
      ite_eq_left hin, one_mul]
  · rw [RiordanArray.mul_g, sigmaArray_g, sigmaArray_f, PowerSeries.X_subst, mul_comm]
  · rw [RiordanArray.mul_f, sigmaArray_f, PowerSeries.X_subst]

/-- Section 2 (`main.tex:168`): explicit `invOfUnit` form of the bivariate generating function of
the column partial sum of `D = (g, f)`. -/
theorem bivariateGF_colPartialSum (D : RiordanArray R) :
    bivariateGF (colPartialSum D.toMatrix) =
      PowerSeries.C (D.g * invOneSubX R) *
        PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 := by
  obtain ⟨hm, hg, hf⟩ := colPartialSum_eq_sigma_mul D
  rw [hm, bivariateGF_riordan, hg, hf]

/-- Cleared-denominator bivariate generating function identity (`main.tex:168`):
`(1 - C x) * (1 - Y * C D.f) * bivariateGF (colPartialSum D.toMatrix) = C D.g`. -/
theorem one_sub_x_mul_one_sub_y_f_mul_bivariateGF_colPartialSum (D : RiordanArray R) :
    PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X * PowerSeries.C D.f) *
        bivariateGF (colPartialSum D.toMatrix) =
      PowerSeries.C D.g := by
  obtain ⟨hm, hg, hf⟩ := colPartialSum_eq_sigma_mul D
  rw [hm, mul_assoc, ← hf, one_sub_X_mul_C_mul_bivariateGF_riordan, hg, ← map_mul]
  congr 1
  rw [mul_comm D.g, ← mul_assoc, one_sub_X_mul_invOneSubX, one_mul]

/-- Section 2 Corollary (`main.tex:169-171`, row sums): the row sums of the column partial sum of
`D` are the partial sums of the row sums of `D`, with generating function `(1 - x)⁻¹` times the
row-sum generating function of `D`. -/
theorem rowSum_colPartialSum (D : RiordanArray R) :
    PowerSeries.mk (rowSum (colPartialSum D.toMatrix)) =
        invOneSubX R * PowerSeries.mk (rowSum D.toMatrix) ∧
      ∀ n : ℕ,
        rowSum (colPartialSum D.toMatrix) n = ∑ k ∈ Finset.range (n + 1), rowSum D.toMatrix k := by
  obtain ⟨hm, hg, hf⟩ := colPartialSum_eq_sigma_mul D
  have hgf : PowerSeries.mk (rowSum (colPartialSum D.toMatrix)) =
      invOneSubX R * PowerSeries.mk (rowSum D.toMatrix) := by
    rw [hm, mk_rowSum_riordan, hg, hf, mk_rowSum_riordan]
    ring
  refine ⟨hgf, fun n ↦ ?_⟩
  have hcoeff := congrArg (PowerSeries.coeff n) (hgf.trans (mul_comm _ _))
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk (rowSum D.toMatrix)) *
        PowerSeries.coeff j (invOneSubX R)) n] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_invOneSubX, PowerSeries.coeff_mk, mul_one]

/-- Section 2 Corollary (`main.tex:169-171`, diagonal sums): the diagonal sums of the column
partial sum of `D` are the partial sums of the diagonal sums of `D`, with generating function
`(1 - x)⁻¹` times the diagonal-sum generating function of `D`. -/
theorem diagonalSum_colPartialSum (D : RiordanArray R) :
    PowerSeries.mk (diagonalSum (colPartialSum D.toMatrix)) =
        invOneSubX R * PowerSeries.mk (diagonalSum D.toMatrix) ∧
      ∀ n : ℕ,
        diagonalSum (colPartialSum D.toMatrix) n =
          ∑ k ∈ Finset.range (n + 1), diagonalSum D.toMatrix k := by
  obtain ⟨hm, hg, hf⟩ := colPartialSum_eq_sigma_mul D
  have hgf : PowerSeries.mk (diagonalSum (colPartialSum D.toMatrix)) =
      invOneSubX R * PowerSeries.mk (diagonalSum D.toMatrix) := by
    rw [hm, mk_diagonalSum_riordan, hg, hf, mk_diagonalSum_riordan]
    ring
  refine ⟨hgf, fun n ↦ ?_⟩
  have hcoeff := congrArg (PowerSeries.coeff n) (hgf.trans (mul_comm _ _))
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk (diagonalSum D.toMatrix)) *
        PowerSeries.coeff j (invOneSubX R)) n] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_invOneSubX, PowerSeries.coeff_mk, mul_one]

private lemma sum_range_fib_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.fib (k + 1) : ℤ) = (Nat.fib (n + 3) : ℤ) - 1 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, zero_add, show Nat.fib 3 = 2 by decide]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + 1 = n + 2 by rfl]
    have hrec : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 2)
    omega

/-- Section 2 Example (`main.tex:178`): the diagonal sums of the column partial sum of Pascal's
triangle are `∑ k ≤ n, F_{k+1} = F_{n+3} - 1`. -/
theorem diagonalSum_colPartialSum_pascal (n : ℕ) :
    diagonalSum (colPartialSum (RiordanArray.pascal ℤ).toMatrix) n =
        ∑ k ∈ Finset.range (n + 1), (Nat.fib (k + 1) : ℤ) ∧
      diagonalSum (colPartialSum (RiordanArray.pascal ℤ).toMatrix) n =
        (Nat.fib (n + 3) : ℤ) - 1 := by
  have hsum : diagonalSum (colPartialSum (RiordanArray.pascal ℤ).toMatrix) n =
      ∑ k ∈ Finset.range (n + 1), (Nat.fib (k + 1) : ℤ) := by
    rw [(diagonalSum_colPartialSum (RiordanArray.pascal ℤ)).2 n]
    refine Finset.sum_congr rfl fun k _ ↦ diagonalSum_pascal_eq_fib k
  exact ⟨hsum, hsum.trans (sum_range_fib_succ n)⟩

/-- Section 2 Proposition (`main.tex:179-181`): the inverse of the column partial sum of `D` is
`(1 - f̄, x) * D⁻¹ = D⁻¹ * (1 - x, x)`. -/
theorem inv_sigma_mul_riordan (D : RiordanArray R) :
    (sigmaArray R * D)⁻¹ =
        RiordanArray.appellOf (1 - (D⁻¹).f) (by simp) * D⁻¹ ∧
      (sigmaArray R * D)⁻¹ = D⁻¹ * sigmaInvArray R := by
  have h1 : (sigmaArray R * D)⁻¹ = D⁻¹ * sigmaInvArray R := by
    rw [mul_inv_rev, inv_sigmaArray]
  refine ⟨?_, h1⟩
  rw [h1]
  ext : 1
  · rw [RiordanArray.mul_g, RiordanArray.mul_g, RiordanArray.appellOf_g, RiordanArray.appellOf_f,
      sigmaInvArray_g, PowerSeries.subst_sub (D⁻¹).hasSubst_f, PowerSeries.subst_one,
      PowerSeries.subst_X (D⁻¹).hasSubst_f, PowerSeries.X_subst, mul_comm]
  · rw [RiordanArray.mul_f, RiordanArray.mul_f, RiordanArray.appellOf_f, sigmaInvArray_f,
      PowerSeries.X_subst, PowerSeries.subst_X (D⁻¹).hasSubst_f]

end ColumnPartialSum

end Papers.arxiv_2108_13537
