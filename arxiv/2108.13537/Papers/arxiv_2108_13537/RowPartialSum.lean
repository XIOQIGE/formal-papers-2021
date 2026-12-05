module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "On the partial sums of Riordan
   arrays", arXiv:2108.13537, https://arxiv.org/abs/2108.13537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13537.Defs
public import PaperLib.Combinatorics.Riordan.QuasiRiordan
public import PaperLib.LinearAlgebra.Determinant.LowerHessenberg
public import Mathlib.RingTheory.LaurentSeries

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Row Partial Sums of Riordan Arrays and Lower-Hessenberg Inverses

This module formalizes Section 3 of `arXiv:2108.13537v1`
(`main.tex`, lines 193–463): `rowPartialSum M = M · Σᵀ`, its
bivariate generating function, the inverse `(1 - x, x)ᵀ` of `Σᵀ`, Hessenberg stability under
lower-triangular products, the shift matrix `U` and auxiliary matrix `V`, the shifted inverse
`H = \overline{(-g / (1 - f), f)⁻¹}` and finite `(n + 1) × (n + 1)` truncation inverses,
concrete `6 × 6` examples, the disproof and sharp repair of Corollary (`main.tex:449-452`), and
combined row/column partial sum and diagonal sum identities. All results are proved under
standard Lean axioms.

## Source correspondence (`main.tex:193-463`, `arXiv:2108.13537v1`)

- Prop (`L195-197`) and Cor (`L213-215`): `rowPartialSum_eq_ltMul_sigmaTranspose`,
  `rowPartialSum_riordan`, `leadPrincipal_rowPartialSum`, `bivariateGF_rowPartialSum`,
  `one_sub_y_mul_one_sub_y_f_mul_bivariateGF_rowPartialSum`.
- Lemma (`L225-226`), Hessenberg remark (`L239`), Prop (`L240-245`), shift `U` (`L248-260`):
  `isLowerHessenberg_mul_of_isLowerTriangular`, `isLowerHessenberg_of_isLowerTriangular_mul`,
  `leadPrincipal_sigmaTranspose_mul_sigmaInvTranspose`,
  `leadPrincipal_sigmaInvTranspose_mul_sigmaTranspose`, `sigmaInvTranspose_dot_sigmaTranspose`,
  `shiftUpMatrix`, `shiftUpMatrixFin`, `rowPartialSumFinInv`,
  `isLowerHessenberg_rowPartialSumFinInv`.
- Example (`L261-335`): `barryExArray`, `barryExArray_six_by_six_witness`.
- Prop `\label{ref}` (`L336-377`) via `V`: `vMatrix`, `vMatrixFin`, `vMatrixFinInv`,
  `negShiftRow`, `sigmaArray_ltMul_vMatrix`, `negGArray`, `negQuotientArray`,
  `inv_negQuotientArray`, `rowPartialSumH`, `rowPartialSumH_dot_rowPartialSum`.
- Pascal `6 × 6` example (`L389-447`): `inv_negGArray_pascal`, `inv_negQuotientArray_pascal`,
  `pascal_rowPartialSum_six_by_six_witness`, `rowPartialSumFinInv_apply_lt`,
  `rowPartialSumFinInv_apply_last`.
- Cor (`L449-452`, Erratum #1): `bivariateGF_laurent`,
  `erratum1_rowPartialSumH_bgf_disproof_laurent`, `erratum1_rowPartialSumH_bgf_disproof_int`,
  `rowPartialSumH_bgf_repaired`, `bivariateGF_laurent_rowPartialSumH`.
- Props (`L454-463`): `colPartialSum_rowPartialSum_eq`, `colPartialSum_rowPartialSum_riordan`,
  `diagonalSum_colPartialSum_eq_rowPartialSum`, `mk_diagonalSum_rowPartialSum`.

## Formalization Notes

In Corollary (`main.tex:449-452`), the bivariate generating function of
`H = \overline{(-g / (1 - f), f)⁻¹}` is stated with `- 1` instead of `+ 1` (`+ coeff 0 (D⁻¹).g`
in general), because the deleted `(0, 0)`-entry of `(-g / (1 - f), f)⁻¹` is `-1 / g(0) = -1`.
Both the `LaurentSeries ℚ` and cleared-denominator `(ℤ⟦X⟧)⟦X⟧` forms of the `- 1` formula are
refuted for Pascal's triangle, and the sharp `+ 1` / `+ coeff 0 (D⁻¹).g` identity is proved.
-/

public section

namespace Papers.arxiv_2108_13537

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### 1. Row Partial Sum Matrix Product and Bivariate Generating Function -/

section RowPartialSumCore

variable {R : Type*} [CommRing R]

/-- Proposition (`main.tex:195-197`): `rowPartialSum M = M.ltMul (sigmaTranspose R)` for lower-
triangular `M`. -/
theorem rowPartialSum_eq_ltMul_sigmaTranspose {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) :
    rowPartialSum M = M.ltMul (sigmaTranspose R) := by
  ext n k
  rw [rowPartialSum_apply, Matrix.ltMul_apply]
  by_cases hkn : k ≤ n
  · symm
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
    · intro j _ hj2
      simp only [Finset.mem_range, not_lt] at hj2
      simp [show ¬ j ≤ k by omega]
  · have hlt : ∑ j ∈ Finset.range (n + 1), M n j * sigmaTranspose R j k =
        ∑ j ∈ Finset.range (n + 1), M n j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [show j ≤ k by omega]
    rw [hlt]; symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega))) fun j _ hj2 ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj2
    exact hM (OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_succ_le hj2))

/-- Proposition (`main.tex:195-197`): `rowPartialSum D.toMatrix = D.toMatrix.ltMul
(sigmaTranspose R)`. -/
theorem rowPartialSum_riordan (D : RiordanArray R) :
    rowPartialSum D.toMatrix = D.toMatrix.ltMul (sigmaTranspose R) :=
  rowPartialSum_eq_ltMul_sigmaTranspose D.isLowerTriangular_toMatrix

/-- Finite `(n + 1) × (n + 1)` factorization `(rowPartialSum M).leadPrincipal n =
M.leadPrincipal n * (sigmaTranspose R).leadPrincipal n`. -/
theorem leadPrincipal_rowPartialSum (M : Matrix ℕ ℕ R) (n : ℕ) :
    (rowPartialSum M).leadPrincipal n =
      M.leadPrincipal n * (sigmaTranspose R).leadPrincipal n := by
  ext i k
  rw [Matrix.leadPrincipal_apply, rowPartialSum_apply, Matrix.mul_apply,
    Finset.sum_fin_eq_sum_range]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.isLt)))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [lt_of_le_of_lt hjk k.isLt, hjk]
  · intro j hj1 hj2
    simp only [Finset.mem_range, not_lt] at hj1 hj2
    simp [hj1, show ¬ j ≤ k.1 by omega]

/-- Multiplication by `(1 - Y)` recovers `bivariateGF M` from `bivariateGF (rowPartialSum M)`. -/
theorem one_sub_y_mul_bivariateGF_rowPartialSum (M : Matrix ℕ ℕ R) :
    (1 - PowerSeries.X) * bivariateGF (rowPartialSum M) = bivariateGF M := by
  ext k n
  cases k with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, coeff_bivariateGF,
      coeff_bivariateGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk, rowPartialSum_apply,
      Finset.sum_range_one]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, map_sub, coeff_bivariateGF,
      coeff_bivariateGF, coeff_bivariateGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, rowPartialSum_apply, rowPartialSum_apply, Finset.sum_range_succ,
      add_sub_cancel_left]

/-- Matrix bivariate generating series formula `bivariateGF (rowPartialSum M) =
invOfUnit (1 - Y) 1 * bivariateGF M`. -/
theorem bivariateGF_rowPartialSum_matrix (M : Matrix ℕ ℕ R) :
    bivariateGF (rowPartialSum M) =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * bivariateGF M := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X : (R⟦X⟧)⟦X⟧) = ((1 : (R⟦X⟧)ˣ) : R⟦X⟧) :=
    by simp
  calc
    bivariateGF (rowPartialSum M)
      = (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * (1 - PowerSeries.X)) *
          bivariateGF (rowPartialSum M) := by rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
          ((1 - PowerSeries.X) * bivariateGF (rowPartialSum M)) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * bivariateGF M := by
        rw [one_sub_y_mul_bivariateGF_rowPartialSum]

/-- Corollary (`main.tex:213-215`, cleared-denominator form):
`(1 - Y) * (1 - Y * C D.f) * bivariateGF (rowPartialSum D.toMatrix) = C D.g`. -/
theorem one_sub_y_mul_one_sub_y_f_mul_bivariateGF_rowPartialSum (D : RiordanArray R) :
    (1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f) *
        bivariateGF (rowPartialSum D.toMatrix) =
      PowerSeries.C D.g := by
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f) *
        bivariateGF (rowPartialSum D.toMatrix)
      = (1 - PowerSeries.X * PowerSeries.C D.f) *
          ((1 - PowerSeries.X) * bivariateGF (rowPartialSum D.toMatrix)) := by ring
    _ = PowerSeries.C D.g := by
        rw [one_sub_y_mul_bivariateGF_rowPartialSum, one_sub_X_mul_C_mul_bivariateGF_riordan]

/-- Corollary (`main.tex:213-215`): explicit `invOfUnit` form of
`bivariateGF (rowPartialSum D.toMatrix)`. -/
theorem bivariateGF_rowPartialSum (D : RiordanArray R) :
    bivariateGF (rowPartialSum D.toMatrix) =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * PowerSeries.C D.g *
        PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 := by
  rw [bivariateGF_rowPartialSum_matrix, bivariateGF_riordan, mul_assoc]

end RowPartialSumCore

/-! ### 2. Inverse of $\Sigma^T$, Hessenberg Preservation, and Shift Matrix $U$ -/

section HessenbergAndShift

/-- Remark (`main.tex:239`): `lowerHessenberg * lowerTriangular` is lower Hessenberg. -/
theorem isLowerHessenberg_mul_of_isLowerTriangular {R : Type*} [NonUnitalNonAssocSemiring R]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerHessenberg)
    (hB : B.IsLowerTriangular) : (A * B).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_iff]
  intro i k hik
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : (j : ℕ) ≤ (i : ℕ) + 1
  · rw [hB (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (by omega))), mul_zero]
  · rw [hA i j (by omega), zero_mul]

/-- Remark (`main.tex:239`): `lowerTriangular * lowerHessenberg` is lower Hessenberg. -/
theorem isLowerHessenberg_of_isLowerTriangular_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerHessenberg) : (A * B).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_iff]
  intro i k hik
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : (j : ℕ) ≤ (i : ℕ)
  · rw [hB j k (by omega), mul_zero]
  · rw [hA (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (by omega))), zero_mul]

/-- The infinite upper-shift matrix `U` (`main.tex:248-259`), with `1` at `j = i + 1` and `0`
elsewhere. -/
def shiftUpMatrix (R : Type*) [Zero R] [One R] : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Unfolding formula for `shiftUpMatrix`. -/
theorem shiftUpMatrix_def (R : Type*) [Zero R] [One R] :
    shiftUpMatrix R = Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 := by rfl

/-- Entry evaluation for `shiftUpMatrix`. -/
@[simp, grind =]
theorem shiftUpMatrix_apply (R : Type*) [Zero R] [One R] (i j : ℕ) :
    shiftUpMatrix R i j = if j = i + 1 then 1 else 0 := by rfl

/-- Finite `(n + 1) × (n + 1)` truncation of `shiftUpMatrix R`. -/
def shiftUpMatrixFin (R : Type*) [Zero R] [One R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (shiftUpMatrix R).leadPrincipal n

/-- Unfolding formula for `shiftUpMatrixFin`. -/
theorem shiftUpMatrixFin_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    shiftUpMatrixFin R n = (shiftUpMatrix R).leadPrincipal n := by rfl

/-- Entry evaluation for `shiftUpMatrixFin`. -/
@[simp, grind =]
theorem shiftUpMatrixFin_apply (R : Type*) [Zero R] [One R] (n : ℕ) (i j : Fin (n + 1)) :
    shiftUpMatrixFin R n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

/-- Multiplying `shiftUpMatrix R` on the left of `M` removes row `0` (`main.tex:248`). -/
theorem shiftUpMatrix_dot_eq_shiftRowMatrix {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R)
    (i k : ℕ) :
    ∑ j ∈ Finset.range (i + 2), shiftUpMatrix R i j * M j k =
      Combinatorics.shiftRowMatrix M i k := by
  rw [Finset.sum_eq_single (i + 1)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self (i + 1))))

/-- Finite row-shift agreement (`main.tex:260`) on rows `i < n`. -/
theorem shiftUpMatrixFin_mul_leadPrincipal_lt {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) {n : ℕ}
    {i : Fin (n + 1)} (hi : (i : ℕ) < n) (k : Fin (n + 1)) :
    (shiftUpMatrixFin R n * M.leadPrincipal n) i k =
      Combinatorics.shiftRowMatrix M i.1 k.1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
  · simp
  · intro j _ hj
    have hne : (j : ℕ) ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Finite last-row adjustment (`main.tex:260`): last row of `shiftUpMatrixFin R n * M` is `0`. -/
theorem shiftUpMatrixFin_mul_leadPrincipal_last {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R)
    (n : ℕ) (k : Fin (n + 1)) :
    (shiftUpMatrixFin R n * M.leadPrincipal n) (Fin.last n) k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [Fin.val_last, show (j : ℕ) ≠ n + 1 by omega]

variable (R : Type*) [CommRing R]

/-- Every leading principal submatrix of `sigmaInvTranspose R` is lower Hessenberg. -/
theorem isLowerHessenberg_leadPrincipal_sigmaInvTranspose (n : ℕ) :
    ((sigmaInvTranspose R).leadPrincipal n).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_iff]
  intro i j hij
  rw [Matrix.leadPrincipal_apply, sigmaInvTranspose_apply]
  simp [show (j : ℕ) ≠ (i : ℕ) by omega, show (j : ℕ) ≠ (i : ℕ) + 1 by omega]

/-- Matrix decomposition `(sigmaInvTranspose R).leadPrincipal n = 1 - shiftUpMatrixFin R n`. -/
theorem leadPrincipal_sigmaInvTranspose_eq_one_sub (n : ℕ) :
    (sigmaInvTranspose R).leadPrincipal n = 1 - shiftUpMatrixFin R n := by
  ext i j
  rw [Matrix.leadPrincipal_apply, sigmaInvTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
    shiftUpMatrixFin_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ite_false, Fin.val_ne_of_ne (Ne.symm hij), zero_sub]
    split_ifs <;> simp

/-- Lemma (`main.tex:225-226`, finite right-inverse):
`(sigmaTranspose R).leadPrincipal n * (sigmaInvTranspose R).leadPrincipal n = 1`. -/
theorem leadPrincipal_sigmaTranspose_mul_sigmaInvTranspose (n : ℕ) :
    (sigmaTranspose R).leadPrincipal n * (sigmaInvTranspose R).leadPrincipal n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy (i : ℕ) k with hik | hik | hki
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) (by omega)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
    · simp [hik.le, show (i : ℕ) ≤ k - 1 by omega, show (k : ℕ) ≠ k - 1 by omega,
        show k.1 - 1 + 1 = k.1 by omega]
    · intro j hj hjk
      have h1 : (k : ℕ) ≠ j := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
      have h2 : (k : ℕ) ≠ j + 1 := fun h ↦ hjk (Fin.ext (by simp; omega))
      simp [h1, h2]
    · intro hm; exact False.elim (hm (Finset.mem_erase.mpr
        ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)), Finset.mem_univ _⟩))
  · have hik' : i = k := Fin.ext hik
    subst hik'
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (j : ℕ) ≠ i := Fin.val_ne_of_ne hji
      by_cases hij : (i : ℕ) ≤ j
      · simp [hne.symm, hij, show (i : ℕ) ≠ j + 1 by omega]
      · simp [hij]
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) (by omega))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i : ℕ) ≤ j
    · simp [hij, show (k : ℕ) ≠ j by omega, show (k : ℕ) ≠ j + 1 by omega]
    · simp [hij]

/-- Lemma (`main.tex:225-226`, finite left-inverse):
`(sigmaInvTranspose R).leadPrincipal n * (sigmaTranspose R).leadPrincipal n = 1`. -/
theorem leadPrincipal_sigmaInvTranspose_mul_sigmaTranspose (n : ℕ) :
    (sigmaInvTranspose R).leadPrincipal n * (sigmaTranspose R).leadPrincipal n = 1 :=
  mul_eq_one_comm.mp (leadPrincipal_sigmaTranspose_mul_sigmaInvTranspose R n)

/-- Lemma (`main.tex:225-226`, infinite left-inverse band sum). -/
theorem sigmaInvTranspose_dot_sigmaTranspose (i k : ℕ) :
    ∑ j ∈ Finset.range (i + 2), sigmaInvTranspose R i j * sigmaTranspose R j k =
      if i = k then 1 else 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range i, sigmaInvTranspose R i j * sigmaTranspose R j k = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j < i := Finset.mem_range.mp hj
    simp [show j ≠ i by omega, show j ≠ i + 1 by omega]
  rw [hzero, zero_add, sigmaInvTranspose_apply, sigmaInvTranspose_apply,
    sigmaTranspose_apply, sigmaTranspose_apply]
  simp only [ite_true, one_mul, show i + 1 ≠ i by omega, ite_false, neg_mul]
  by_cases hik : i = k
  · subst hik; simp
  · by_cases hik' : i ≤ k <;> simp [hik, hik', show i + 1 ≤ k ↔ i ≤ k ∧ i ≠ k by omega]

/-- Two-term band identity for `sigmaInvTranspose R` on `sigmaTranspose R`. -/
theorem sigmaInvTranspose_two_term_dot_sigmaTranspose (i k : ℕ) :
    sigmaInvTranspose R i i * sigmaTranspose R i k +
        sigmaInvTranspose R i (i + 1) * sigmaTranspose R (i + 1) k =
      if i = k then 1 else 0 := by
  have h := sigmaInvTranspose_dot_sigmaTranspose R i k
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
    have hji : j < i := Finset.mem_range.mp hj
    simp [show j ≠ i by omega, show j ≠ i + 1 by omega]), zero_add] at h
  exact h

/-- Infinite column-finite inverse identity for `sigmaTranspose R * sigmaInvTranspose R`. -/
theorem sigmaTranspose_dot_sigmaInvTranspose (i k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), sigmaTranspose R i j * sigmaInvTranspose R j k =
      if i = k then 1 else 0 := by
  cases k with
  | zero =>
    rw [Finset.sum_range_one, sigmaTranspose_apply, sigmaInvTranspose_apply]
    by_cases hi : i = 0 <;> simp [hi, show i ≤ 0 ↔ i = 0 by omega]
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range m, sigmaTranspose R i j * sigmaInvTranspose R j (m + 1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        simp [show m + 1 ≠ j by omega, show m ≠ j by omega]
    rw [hzero, zero_add, sigmaTranspose_apply, sigmaTranspose_apply,
      sigmaInvTranspose_apply, sigmaInvTranspose_apply]
    simp only [show m + 1 ≠ m by omega, ite_false, ite_true, mul_neg, mul_one]
    by_cases him : i = m + 1
    · subst him; simp
    · by_cases hi : i ≤ m <;> simp [him, hi, show i ≤ m + 1 ↔ i ≤ m ∨ i = m + 1 by omega]

end HessenbergAndShift

/-! ### 3. Auxiliary Matrix $V$, Quotient Arrays, and Row Partial Sum Inverse $H$ -/

section AuxiliaryVMatrix

variable (R : Type*) [Ring R]

/-- Auxiliary matrix `V` (`main.tex:339-350`), row `0` all `1`s, `(i + 1, j)` is `-1` if `j = i`.
-/
def vMatrix : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ match i with | 0 => 1 | i' + 1 => if j = i' then -1 else 0

/-- Unfolding formula for `vMatrix`. -/
theorem vMatrix_def :
    vMatrix R = Matrix.of fun i j ↦
      match i with | 0 => 1 | i' + 1 => if j = i' then -1 else 0 := by rfl

/-- Row-`0` entry evaluation for `vMatrix`. -/
@[simp, grind =]
theorem vMatrix_apply_zero (j : ℕ) : vMatrix R 0 j = 1 := by rfl

/-- Successor-row entry evaluation for `vMatrix`. -/
@[simp, grind =]
theorem vMatrix_apply_succ (i j : ℕ) : vMatrix R (i + 1) j = if j = i then -1 else 0 := by rfl

/-- Finite `(n + 1) × (n + 1)` leading principal submatrix of `vMatrix R`. -/
def vMatrixFin (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (vMatrix R).leadPrincipal n

/-- Unfolding formula for `vMatrixFin`. -/
theorem vMatrixFin_def (n : ℕ) : vMatrixFin R n = (vMatrix R).leadPrincipal n := by rfl

/-- Entry evaluation for `vMatrixFin`. -/
@[simp, grind =]
theorem vMatrixFin_apply (n : ℕ) (i j : Fin (n + 1)) :
    vMatrixFin R n i j = vMatrix R i.1 j.1 := by rfl

/-- Finite `(n + 1) × (n + 1)` inverse of `vMatrixFin R n` (`main.tex:351-362`). -/
def vMatrixFinInv (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) < n then if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 else 1

/-- Unfolding formula for `vMatrixFinInv`. -/
theorem vMatrixFinInv_def (n : ℕ) :
    vMatrixFinInv R n = Matrix.of fun (i j : Fin (n + 1)) ↦
      if (i : ℕ) < n then if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 else 1 := by rfl

/-- Entry evaluation for `vMatrixFinInv`. -/
@[simp, grind =]
theorem vMatrixFinInv_apply (n : ℕ) (i j : Fin (n + 1)) :
    vMatrixFinInv R n i j =
      if (i : ℕ) < n then if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 else 1 := by rfl

/-- Every `vMatrixFinInv R n` is lower Hessenberg. -/
theorem isLowerHessenberg_vMatrixFinInv (n : ℕ) : (vMatrixFinInv R n).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_iff]
  intro i j _
  rw [vMatrixFinInv_apply]
  split_ifs <;> first | rfl | omega

/-- Right inverse identity `vMatrixFin R n * vMatrixFinInv R n = 1` (`main.tex:351-362`). -/
theorem vMatrixFin_mul_vMatrixFinInv (n : ℕ) : vMatrixFin R n * vMatrixFinInv R n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi0' : i = 0 := Fin.ext hi0
    subst hi0'
    have hrow : ∑ j : Fin (n + 1), vMatrixFin R n 0 j * vMatrixFinInv R n j k =
        ∑ j : Fin (n + 1), vMatrixFinInv R n j k :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hrow, Fin.sum_univ_castSucc]
    simp only [vMatrixFinInv_apply, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last,
      lt_irrefl, ite_false]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hk0' : k = 0 := Fin.ext hk0
      subst hk0'
      simp
    · have hk_ne : (0 : Fin (n + 1)) ≠ k := Fin.ne_of_lt (Fin.lt_def.mpr (by simpa))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne),
        Finset.sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin n)]
      · simp [Nat.sub_add_cancel hkpos]
      · intro j _ hjn
        have hne : k.1 ≠ (j : ℕ) + 1 := fun h ↦ hjn (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · let m : ℕ := i.1 - 1
    have hsum : ∑ j : Fin (n + 1), vMatrixFin R n i j * vMatrixFinInv R n j k =
        (-1 : R) * vMatrixFinInv R n ⟨m, by omega⟩ k := by
      rw [Finset.sum_eq_single ⟨m, by omega⟩]
      · simp [show i.1 = m + 1 by omega]
      · intro j _ hjm
        have hne : (j : ℕ) ≠ m := fun h ↦ hjm (Fin.ext h)
        simp [show i.1 = m + 1 by omega, hne]
      · intro hm'; exact False.elim (hm' (Finset.mem_univ _))
    rw [hsum, vMatrixFinInv_apply]
    simp only [show m < n by omega, ite_true, mul_ite, mul_neg, mul_one, mul_zero, neg_neg]
    by_cases hik : i = k
    · subst hik; simp [show i.1 = m + 1 by omega]
    · simp [hik, show (k : ℕ) ≠ m + 1 by intro h; exact hik (Fin.ext (by omega))]

/-- Left inverse identity `vMatrixFinInv R n * vMatrixFin R n = 1` (`main.tex:351-362`). -/
theorem vMatrixFinInv_mul_vMatrixFin (n : ℕ) : vMatrixFinInv R n * vMatrixFin R n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) < n
  · rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
    · simp only [vMatrixFinInv_apply, vMatrixFin_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        ite_true, vMatrix_apply_succ]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Fin.val_ne_of_ne (Ne.symm hik)]
    · intro j _ hj
      have hne : (j : ℕ) ≠ i + 1 := fun h ↦ hj (Fin.ext h)
      simp [hi, hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hi_last : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    subst hi_last
    have hrow : ∑ j : Fin (n + 1), vMatrixFinInv R n (Fin.last n) j * vMatrixFin R n j k =
        ∑ j : Fin (n + 1), vMatrix R j.1 k.1 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_last]
    rw [hrow, Fin.sum_univ_succ]
    simp only [Fin.val_zero, vMatrix_apply_zero, Fin.val_succ, vMatrix_apply_succ]
    by_cases hk : k = Fin.last n
    · subst hk
      have hz : ∑ j : Fin n, (if (Fin.last n : Fin (n + 1)).1 = j.1 then (-1 : R) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [Fin.val_last]; simp [show n ≠ j.1 by omega]
      rw [hz, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hk_lt : (k : ℕ) < n := by
        have hk_ne : (k : ℕ) ≠ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_last]; exact h))
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hk)),
        Finset.sum_eq_single (⟨k.1, hk_lt⟩ : Fin n)]
      · simp
      · intro j _ hjk
        have hne : (k : ℕ) ≠ j := fun h ↦ hjk (Fin.ext h.symm)
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Negated row-shift operator `M ↦ -Combinatorics.shiftRowMatrix M` (`main.tex:371`). -/
def negShiftRow {R : Type*} [Neg R] (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  -Combinatorics.shiftRowMatrix M

/-- Unfolding formula for `negShiftRow`. -/
theorem negShiftRow_def {R : Type*} [Neg R] (M : Matrix ℕ ℕ R) :
    negShiftRow M = -Combinatorics.shiftRowMatrix M := by rfl

/-- Entry evaluation for `negShiftRow`. -/
@[simp, grind =]
theorem negShiftRow_apply {R : Type*} [Neg R] (M : Matrix ℕ ℕ R) (i k : ℕ) :
    negShiftRow M i k = -M (i + 1) k := by
  rw [negShiftRow_def, Matrix.neg_apply, Combinatorics.shiftRowMatrix_apply]

/-- The negative shift matrix `-U` (`main.tex:351-372`), infinite left inverse of `vMatrix R`. -/
def negShiftUpMatrix : Matrix ℕ ℕ R := -shiftUpMatrix R

/-- Unfolding formula for `negShiftUpMatrix`. -/
theorem negShiftUpMatrix_def : negShiftUpMatrix R = -shiftUpMatrix R := by rfl

/-- Entry evaluation for `negShiftUpMatrix`. -/
@[simp, grind =]
theorem negShiftUpMatrix_apply (i j : ℕ) :
    negShiftUpMatrix R i j = if j = i + 1 then -1 else 0 := by
  rw [negShiftUpMatrix_def, Matrix.neg_apply, shiftUpMatrix_apply]
  split_ifs <;> simp

/-- Left multiplication by `negShiftUpMatrix R` equals `negShiftRow M`. -/
theorem negShiftUpMatrix_dot_eq_negShiftRow (M : Matrix ℕ ℕ R) (i k : ℕ) :
    ∑ j ∈ Finset.range (i + 2), negShiftUpMatrix R i j * M j k = negShiftRow M i k := by
  rw [Finset.sum_eq_single (i + 1)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self (i + 1))))

/-- `negShiftRow (vMatrix R) = 1`, showing `-shiftRowMatrix` left-inverts `vMatrix R`. -/
theorem negShiftRow_vMatrix : negShiftRow (vMatrix R) = 1 := by
  ext i k
  rw [negShiftRow_apply, vMatrix_apply_succ, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

/-- Infinite left inverse identity for `negShiftUpMatrix R` on `vMatrix R`. -/
theorem negShiftUpMatrix_dot_vMatrix (i k : ℕ) :
    ∑ j ∈ Finset.range (i + 2), negShiftUpMatrix R i j * vMatrix R j k =
      if i = k then 1 else 0 := by
  rw [negShiftUpMatrix_dot_eq_negShiftRow, negShiftRow_vMatrix, Matrix.one_apply]

end AuxiliaryVMatrix

section QuotientArraysAndH

variable {R : Type*} [CommRing R]

/-- Identity `Σ · V = Σᵀ` (`main.tex:364`). -/
theorem sigmaArray_ltMul_vMatrix :
    (sigmaArray R).toMatrix.ltMul (vMatrix R) = sigmaTranspose R := by
  ext i k
  rw [Matrix.ltMul_apply, sigmaTranspose_apply, Finset.sum_range_succ']
  have h0 : (sigmaArray R).toMatrix i 0 * vMatrix R 0 k = 1 := by simp [sigmaArray_entry]
  have htail :
      ∑ m ∈ Finset.range i, (sigmaArray R).toMatrix i (m + 1) * vMatrix R (m + 1) k =
        if k < i then -1 else 0 := by
    have hcongr :
        ∑ m ∈ Finset.range i, (sigmaArray R).toMatrix i (m + 1) * vMatrix R (m + 1) k =
          ∑ m ∈ Finset.range i, if m = k then (-1 : R) else 0 :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp [sigmaArray_entry, Finset.mem_range.mp hm, eq_comm]
    rw [hcongr, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  rw [h0, htail]
  by_cases hik : i ≤ k <;> simp [hik, show k < i ↔ ¬ i ≤ k by omega]

/-- Finite version of `Σ · V = Σᵀ`. -/
theorem leadPrincipal_sigmaArray_mul_vMatrixFin (n : ℕ) :
    (sigmaArray R).leadPrincipal n * vMatrixFin R n = (sigmaTranspose R).leadPrincipal n := by
  rw [RiordanArray.leadPrincipal_def, vMatrixFin_def,
    ← (sigmaArray R).isLowerTriangular_toMatrix.leadPrincipal_ltMul n, sigmaArray_ltMul_vMatrix]

/-- Finite transpose-inverse factorization
`vMatrixFinInv R n * (sigmaInvArray R).leadPrincipal n =
(sigmaInvTranspose R).leadPrincipal n`. -/
theorem vMatrixFinInv_mul_leadPrincipal_sigmaInvArray (n : ℕ) :
    vMatrixFinInv R n * (sigmaInvArray R).leadPrincipal n =
      (sigmaInvTranspose R).leadPrincipal n := by
  calc
    vMatrixFinInv R n * (sigmaInvArray R).leadPrincipal n
      = (vMatrixFinInv R n * (sigmaInvArray R).leadPrincipal n) *
          ((sigmaTranspose R).leadPrincipal n * (sigmaInvTranspose R).leadPrincipal n) := by
        rw [leadPrincipal_sigmaTranspose_mul_sigmaInvTranspose, mul_one]
    _ = vMatrixFinInv R n *
          (((sigmaInvArray R * sigmaArray R).leadPrincipal n) * vMatrixFin R n) *
          (sigmaInvTranspose R).leadPrincipal n := by
        rw [← leadPrincipal_sigmaArray_mul_vMatrixFin, RiordanArray.leadPrincipal_mul]
        simp only [mul_assoc]
    _ = (vMatrixFinInv R n * vMatrixFin R n) * (sigmaInvTranspose R).leadPrincipal n := by
        rw [sigmaInvArray_mul_sigmaArray, RiordanArray.leadPrincipal_one, one_mul, mul_assoc]
    _ = (sigmaInvTranspose R).leadPrincipal n := by rw [vMatrixFinInv_mul_vMatrixFin, one_mul]

/-- The negated Riordan array `(-g, f)` associated with `D = (g, f)`. -/
noncomputable def negGArray (D : RiordanArray R) : RiordanArray R where
  g := -D.g
  f := D.f
  isUnit_constantCoeff_g := by rw [map_neg]; exact D.isUnit_constantCoeff_g.neg
  constantCoeff_f := D.constantCoeff_f
  isUnit_coeff_one_f := D.isUnit_coeff_one_f

/-- Unfolding formula for `negGArray`. -/
theorem negGArray_def (D : RiordanArray R) :
    negGArray D = ⟨-D.g, D.f, by rw [map_neg]; exact D.isUnit_constantCoeff_g.neg,
      D.constantCoeff_f, D.isUnit_coeff_one_f⟩ := by rfl

/-- First generating series of `negGArray D`. -/
@[simp] theorem negGArray_g (D : RiordanArray R) : (negGArray D).g = -D.g := by rfl

/-- Second generating series of `negGArray D`. -/
@[simp] theorem negGArray_f (D : RiordanArray R) : (negGArray D).f = D.f := by rfl

/-- Inverse of `negGArray D`: `(negGArray D)⁻¹ = D⁻¹ * appellOf (-1)`. -/
theorem inv_negGArray (D : RiordanArray R) :
    (negGArray D)⁻¹ = D⁻¹ * RiordanArray.appellOf (-1) (by simp) := by
  have h1 : negGArray D = RiordanArray.appellOf (-1) (by simp) * D := by
    ext : 1 <;> simp [PowerSeries.X_subst]
  have h2 : (RiordanArray.appellOf (-1 : R⟦X⟧) (by simp))⁻¹ =
      RiordanArray.appellOf (-1) (by simp) := by
    rw [_root_.inv_eq_iff_mul_eq_one]
    ext : 1 <;> simp [PowerSeries.X_subst]
  rw [h1, mul_inv_rev, h2]

/-- First generating series of `(negGArray D)⁻¹` is `-(D⁻¹).g`. -/
@[simp]
theorem inv_negGArray_g (D : RiordanArray R) : ((negGArray D)⁻¹).g = -(D⁻¹).g := by
  rw [inv_negGArray, RiordanArray.mul_g, RiordanArray.appellOf_g,
    ← PowerSeries.coe_substAlgHom (D⁻¹).hasSubst_f, map_neg, map_one, mul_neg_one]

/-- Second generating series of `(negGArray D)⁻¹` is `(D⁻¹).f`. -/
theorem inv_negGArray_f (D : RiordanArray R) : ((negGArray D)⁻¹).f = (D⁻¹).f := by
  rw [inv_negGArray, RiordanArray.mul_f, RiordanArray.appellOf_f,
    PowerSeries.subst_X (D⁻¹).hasSubst_f]

/-- Entry evaluation of `(negGArray D)⁻¹`. -/
@[simp]
theorem inv_negGArray_entry (D : RiordanArray R) (n k : ℕ) :
    ((negGArray D)⁻¹).entry n k = -(D⁻¹).entry n k := by
  rw [RiordanArray.entry_def, RiordanArray.entry_def, inv_negGArray_g, inv_negGArray_f,
    neg_mul, map_neg]

/-- Matrix representation of `(negGArray D)⁻¹`. -/
@[simp]
theorem inv_negGArray_toMatrix (D : RiordanArray R) :
    ((negGArray D)⁻¹).toMatrix = -(D⁻¹).toMatrix := by ext n k; simp

/-- The Riordan array `(-g / (1 - f), f)` appearing in Proposition `\label{ref}`
(`main.tex:336-377`). -/
noncomputable def negQuotientArray (D : RiordanArray R) : RiordanArray R where
  g := -D.g * PowerSeries.invOfUnit (1 - D.f) 1
  f := D.f
  isUnit_constantCoeff_g := by
    rw [map_mul, map_neg, PowerSeries.constantCoeff_invOfUnit]
    simp [D.isUnit_constantCoeff_g.neg]
  constantCoeff_f := D.constantCoeff_f
  isUnit_coeff_one_f := D.isUnit_coeff_one_f

/-- Unfolding formula for `negQuotientArray`. -/
theorem negQuotientArray_def (D : RiordanArray R) :
    negQuotientArray D =
      ⟨-D.g * PowerSeries.invOfUnit (1 - D.f) 1, D.f, by
        rw [map_mul, map_neg, PowerSeries.constantCoeff_invOfUnit]
        simp [D.isUnit_constantCoeff_g.neg], D.constantCoeff_f, D.isUnit_coeff_one_f⟩ := by rfl

/-- First generating series of `negQuotientArray D`. -/
@[simp]
theorem negQuotientArray_g (D : RiordanArray R) :
    (negQuotientArray D).g = -D.g * PowerSeries.invOfUnit (1 - D.f) 1 := by rfl

/-- Second generating series of `negQuotientArray D`. -/
@[simp]
theorem negQuotientArray_f (D : RiordanArray R) : (negQuotientArray D).f = D.f := by rfl

private lemma subst_invOneSubX_eq_invOfUnit (f : R⟦X⟧) (hf : PowerSeries.constantCoeff f = 0) :
    (invOneSubX R).subst f = PowerSeries.invOfUnit (1 - f) 1 := by
  have hs : PowerSeries.HasSubst f := .of_constantCoeff_zero' hf
  have hmul : (1 - f) * (invOneSubX R).subst f = 1 := by
    have h1 : 1 - f = (1 - PowerSeries.X : R⟦X⟧).subst f := by
      rw [PowerSeries.subst_sub hs, PowerSeries.subst_one, PowerSeries.subst_X hs]
    rw [h1, ← PowerSeries.subst_mul hs, one_sub_X_mul_invOneSubX, PowerSeries.subst_one]
  have hc : PowerSeries.constantCoeff (1 - f) = ((1 : Rˣ) : R) := by simp [hf]
  calc
    (invOneSubX R).subst f
      = (PowerSeries.invOfUnit (1 - f) 1 * (1 - f)) * (invOneSubX R).subst f := by
        rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]
    _ = PowerSeries.invOfUnit (1 - f) 1 * ((1 - f) * (invOneSubX R).subst f) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit (1 - f) 1 := by rw [hmul, mul_one]

/-- Product factorization `negQuotientArray D = negGArray D * sigmaArray R`. -/
theorem negQuotientArray_eq_negGArray_mul_sigmaArray (D : RiordanArray R) :
    negQuotientArray D = negGArray D * sigmaArray R := by
  ext : 1
  · rw [negQuotientArray_g, RiordanArray.mul_g, negGArray_g, negGArray_f, sigmaArray_g,
      subst_invOneSubX_eq_invOfUnit D.f D.constantCoeff_f]
  · rw [negQuotientArray_f, RiordanArray.mul_f, negGArray_f, sigmaArray_f,
      PowerSeries.subst_X D.hasSubst_f]

/-- Factorization `(-g / (1 - f), f)⁻¹ = (1 - x, x) · (-g, f)⁻¹` (`main.tex:374-376`). -/
theorem inv_negQuotientArray (D : RiordanArray R) :
    (negQuotientArray D)⁻¹ = sigmaInvArray R * (negGArray D)⁻¹ := by
  rw [negQuotientArray_eq_negGArray_mul_sigmaArray, mul_inv_rev, inv_sigmaArray]

/-- First generating series of `(negQuotientArray D)⁻¹` (`main.tex:375`): `-(1 - x) * (D⁻¹).g`. -/
@[simp]
theorem inv_negQuotientArray_g (D : RiordanArray R) :
    ((negQuotientArray D)⁻¹).g = -(1 - PowerSeries.X) * (D⁻¹).g := by
  rw [inv_negQuotientArray, RiordanArray.mul_g, sigmaInvArray_g, sigmaInvArray_f,
    PowerSeries.X_subst, inv_negGArray_g, mul_neg, neg_mul]

/-- Second generating series of `(negQuotientArray D)⁻¹` (`main.tex:375`): `(D⁻¹).f`. -/
theorem inv_negQuotientArray_f (D : RiordanArray R) :
    ((negQuotientArray D)⁻¹).f = (D⁻¹).f := by
  rw [inv_negQuotientArray, RiordanArray.mul_f, sigmaInvArray_f, PowerSeries.X_subst,
    inv_negGArray_f]

/-- Row-`0` entry of `(negQuotientArray D)⁻¹`. -/
theorem inv_negQuotientArray_entry_zero (D : RiordanArray R) (k : ℕ) :
    ((negQuotientArray D)⁻¹).entry 0 k =
      if k = 0 then -PowerSeries.coeff 0 (D⁻¹).g else 0 := by
  cases k with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), RiordanArray.entry_def, pow_zero, mul_one,
      inv_negQuotientArray_g, neg_mul, map_neg, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_zero_X_mul, sub_zero]
  | succ k =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
    exact ((negQuotientArray D)⁻¹).entry_eq_zero_of_lt (Nat.zero_lt_succ k)

/-- Successor-row entry of `(negQuotientArray D)⁻¹`:
`((negQuotientArray D)⁻¹).entry (i + 1) k = (D⁻¹).entry i k - (D⁻¹).entry (i + 1) k`. -/
theorem inv_negQuotientArray_entry_succ (D : RiordanArray R) (i k : ℕ) :
    ((negQuotientArray D)⁻¹).entry (i + 1) k = (D⁻¹).entry i k - (D⁻¹).entry (i + 1) k := by
  rw [RiordanArray.entry_def, inv_negQuotientArray_g, inv_negQuotientArray_f, neg_mul, neg_mul,
    mul_assoc (1 - PowerSeries.X), sub_mul, one_mul, map_neg, map_sub,
    PowerSeries.coeff_succ_X_mul, neg_sub, ← RiordanArray.entry_def, ← RiordanArray.entry_def]

/-- Product identity `rowPartialSum D.toMatrix = (D * sigmaArray R).toMatrix.ltMul (vMatrix R)`
(`main.tex:366-367`). -/
theorem rowPartialSum_riordan_mul_vMatrix (D : RiordanArray R) :
    rowPartialSum D.toMatrix = (D * sigmaArray R).toMatrix.ltMul (vMatrix R) := by
  rw [rowPartialSum_riordan, ← sigmaArray_ltMul_vMatrix,
    ← (sigmaArray R).isLowerTriangular_toMatrix.ltMul_assoc, RiordanArray.toMatrix_mul]

/-- Finite version of `main.tex:366-367`. -/
theorem leadPrincipal_rowPartialSum_eq_mul_vMatrixFin (D : RiordanArray R) (n : ℕ) :
    (rowPartialSum D.toMatrix).leadPrincipal n =
      (D * sigmaArray R).leadPrincipal n * vMatrixFin R n := by
  rw [leadPrincipal_rowPartialSum, ← leadPrincipal_sigmaArray_mul_vMatrixFin, ← mul_assoc,
    ← RiordanArray.leadPrincipal_def, RiordanArray.leadPrincipal_mul]

/-- The infinite matrix `H = \overline{((-g / (1 - f), f))⁻¹}` (`main.tex:336-338`). -/
noncomputable def rowPartialSumH (D : RiordanArray R) : Matrix ℕ ℕ R :=
  Combinatorics.shiftRowMatrix ((negQuotientArray D)⁻¹).toMatrix

/-- Unfolding formula for `rowPartialSumH`. -/
theorem rowPartialSumH_def (D : RiordanArray R) :
    rowPartialSumH D = Combinatorics.shiftRowMatrix ((negQuotientArray D)⁻¹).toMatrix := by rfl

/-- Entry evaluation for `rowPartialSumH`. -/
@[simp, grind =]
theorem rowPartialSumH_apply (D : RiordanArray R) (i k : ℕ) :
    rowPartialSumH D i k = ((negQuotientArray D)⁻¹).entry (i + 1) k := by
  rw [rowPartialSumH_def, Combinatorics.shiftRowMatrix_apply, RiordanArray.toMatrix_apply]

/-- Difference formula (`main.tex:245`, `377`):
`rowPartialSumH D i k = (D⁻¹).entry i k - (D⁻¹).entry (i + 1) k`. -/
theorem rowPartialSumH_eq_sub (D : RiordanArray R) (i k : ℕ) :
    rowPartialSumH D i k = (D⁻¹).entry i k - (D⁻¹).entry (i + 1) k := by
  rw [rowPartialSumH_apply, inv_negQuotientArray_entry_succ]

/-- Product form `H = (1 - x, x)^T · D⁻¹` (`main.tex:245`). -/
theorem rowPartialSumH_eq_sigmaInvTranspose_mul_inv (D : RiordanArray R) (i k : ℕ) :
    rowPartialSumH D i k =
      ∑ j ∈ Finset.range (i + 2), sigmaInvTranspose R i j * (D⁻¹).entry j k := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range i, sigmaInvTranspose R i j * (D⁻¹).entry j k = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j < i := Finset.mem_range.mp hj
    simp [show j ≠ i by omega, show j ≠ i + 1 by omega]
  rw [hzero, zero_add, sigmaInvTranspose_apply, sigmaInvTranspose_apply]
  simp only [ite_true, one_mul, show i + 1 ≠ i by omega, ite_false, neg_mul,
    ← sub_eq_add_neg, rowPartialSumH_eq_sub]

/-- Shifted product identity (`main.tex:377`). -/
theorem rowPartialSumH_eq_shiftRow_sigmaInv_mul_neg_inv (D : RiordanArray R) :
    rowPartialSumH D =
      Combinatorics.shiftRowMatrix (sigmaInvArray R * (negGArray D)⁻¹).toMatrix := by
  rw [rowPartialSumH_def, inv_negQuotientArray]

/-- Auxiliary-`V` inverse identity (`main.tex:371`):
`H = V⁻¹ · (D · Σ)⁻¹ = negShiftRow ((D * sigmaArray R)⁻¹).toMatrix`. -/
theorem rowPartialSumH_eq_neg_shiftRow_inv_mul_sigmaArray (D : RiordanArray R) :
    rowPartialSumH D = negShiftRow ((D * sigmaArray R)⁻¹).toMatrix := by
  ext i k
  rw [rowPartialSumH_eq_sub, negShiftRow_apply, mul_inv_rev, inv_sigmaArray,
    RiordanArray.toMatrix_mul, Matrix.ltMul_apply, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range i,
      (sigmaInvArray R).toMatrix (i + 1) j * (D⁻¹).toMatrix j k = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hji : j < i := Finset.mem_range.mp hj
      simp [RiordanArray.toMatrix_apply, show i + 1 ≠ j by omega, show i ≠ j by omega]
  rw [hzero, zero_add]
  simp [RiordanArray.toMatrix_apply]; ring

/-- Vanishing above the superdiagonal for `rowPartialSumH D`. -/
theorem rowPartialSumH_eq_zero_of_lt (D : RiordanArray R) {i k : ℕ} (hik : i + 1 < k) :
    rowPartialSumH D i k = 0 := by
  rw [rowPartialSumH_eq_sub, (D⁻¹).entry_eq_zero_of_lt (by omega),
    (D⁻¹).entry_eq_zero_of_lt hik, sub_zero]

/-- Every leading principal submatrix of `rowPartialSumH D` is lower Hessenberg. -/
theorem isLowerHessenberg_rowPartialSumH (D : RiordanArray R) (n : ℕ) :
    ((rowPartialSumH D).leadPrincipal n).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_iff]
  intro i k hik
  exact rowPartialSumH_eq_zero_of_lt D hik

/-- Proposition `\label{ref}` (`main.tex:336-338`): infinite left-inverse identity `H · S = I`. -/
theorem rowPartialSumH_dot_rowPartialSum (D : RiordanArray R) (i k : ℕ) :
    ∑ j ∈ Finset.range (i + 2), rowPartialSumH D i j * rowPartialSum D.toMatrix j k =
      if i = k then 1 else 0 := by
  have hm : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (D⁻¹).entry m j * rowPartialSum D.toMatrix j k =
        sigmaTranspose R m k := fun m ↦ by
    have hlt : ∑ j ∈ Finset.range (m + 1), (D⁻¹).entry m j * rowPartialSum D.toMatrix j k =
        ((D⁻¹).toMatrix.ltMul (rowPartialSum D.toMatrix)) m k := rfl
    rw [hlt, rowPartialSum_riordan, ← D.isLowerTriangular_toMatrix.ltMul_assoc,
      RiordanArray.toMatrix_inv_mul, Matrix.IsLowerTriangular.one_ltMul]
  have h1 : ∑ j ∈ Finset.range (i + 2), (D⁻¹).entry i j * rowPartialSum D.toMatrix j k =
      sigmaTranspose R i k := by
    rw [Finset.sum_range_succ, (D⁻¹).entry_eq_zero_of_lt (Nat.lt_succ_self i), zero_mul, add_zero]
    exact hm i
  calc
    ∑ j ∈ Finset.range (i + 2), rowPartialSumH D i j * rowPartialSum D.toMatrix j k
      = ∑ j ∈ Finset.range (i + 2),
          ((D⁻¹).entry i j * rowPartialSum D.toMatrix j k -
            (D⁻¹).entry (i + 1) j * rowPartialSum D.toMatrix j k) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [rowPartialSumH_eq_sub, sub_mul]
    _ = (∑ j ∈ Finset.range (i + 2), (D⁻¹).entry i j * rowPartialSum D.toMatrix j k) -
          (∑ j ∈ Finset.range (i + 2), (D⁻¹).entry (i + 1) j * rowPartialSum D.toMatrix j k) := by
        rw [Finset.sum_sub_distrib]
    _ = sigmaTranspose R i k - sigmaTranspose R (i + 1) k := by rw [h1, hm (i + 1)]
    _ = if i = k then 1 else 0 := by
        rw [sigmaTranspose_apply, sigmaTranspose_apply]
        by_cases hik : i = k
        · subst hik; simp
        · by_cases hik' : i ≤ k <;> simp [hik, hik', show i + 1 ≤ k ↔ i ≤ k ∧ i ≠ k by omega]

/-- Finite `(n + 1) × (n + 1)` inverse (`main.tex:240-245`, `393-446`) of
`(rowPartialSum D.toMatrix).leadPrincipal n`. -/
noncomputable def rowPartialSumFinInv (D : RiordanArray R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (sigmaInvTranspose R).leadPrincipal n * (D⁻¹).leadPrincipal n

/-- Unfolding formula for `rowPartialSumFinInv`. -/
theorem rowPartialSumFinInv_def (D : RiordanArray R) (n : ℕ) :
    rowPartialSumFinInv D n = (sigmaInvTranspose R).leadPrincipal n * (D⁻¹).leadPrincipal n := by
  rfl

/-- Proposition (`main.tex:240-241`): `rowPartialSumFinInv D n` is lower Hessenberg. -/
theorem isLowerHessenberg_rowPartialSumFinInv (D : RiordanArray R) (n : ℕ) :
    (rowPartialSumFinInv D n).IsLowerHessenberg :=
  isLowerHessenberg_mul_of_isLowerTriangular
    (isLowerHessenberg_leadPrincipal_sigmaInvTranspose R n)
    ((D⁻¹).leadPrincipal_isLowerTriangular n)

/-- Right inverse identity for finite truncation (`main.tex:240-245`, `393-423`). -/
theorem leadPrincipal_rowPartialSum_mul_finInv (D : RiordanArray R) (n : ℕ) :
    (rowPartialSum D.toMatrix).leadPrincipal n * rowPartialSumFinInv D n = 1 := by
  rw [leadPrincipal_rowPartialSum, rowPartialSumFinInv_def, RiordanArray.leadPrincipal_def]
  calc
    D.leadPrincipal n * (sigmaTranspose R).leadPrincipal n *
        ((sigmaInvTranspose R).leadPrincipal n * (D⁻¹).leadPrincipal n)
      = D.leadPrincipal n *
          ((sigmaTranspose R).leadPrincipal n * (sigmaInvTranspose R).leadPrincipal n) *
          (D⁻¹).leadPrincipal n := by simp only [mul_assoc]
    _ = (D * D⁻¹).leadPrincipal n := by
        rw [leadPrincipal_sigmaTranspose_mul_sigmaInvTranspose, mul_one,
          RiordanArray.leadPrincipal_mul]
    _ = 1 := by rw [mul_inv_cancel, RiordanArray.leadPrincipal_one]

/-- Left inverse identity for finite truncation (`main.tex:240-245`, `393-423`). -/
theorem finInv_mul_leadPrincipal_rowPartialSum (D : RiordanArray R) (n : ℕ) :
    rowPartialSumFinInv D n * (rowPartialSum D.toMatrix).leadPrincipal n = 1 :=
  mul_eq_one_comm.mp (leadPrincipal_rowPartialSum_mul_finInv D n)

/-- Decomposition `rowPartialSumFinInv D n = (D⁻¹).leadPrincipal n - shiftUpMatrixFin R n *
(D⁻¹).leadPrincipal n` (`main.tex:305-334`). -/
theorem rowPartialSumFinInv_eq_sub_shiftUp (D : RiordanArray R) (n : ℕ) :
    rowPartialSumFinInv D n =
      (D⁻¹).leadPrincipal n - shiftUpMatrixFin R n * (D⁻¹).leadPrincipal n := by
  rw [rowPartialSumFinInv_def, leadPrincipal_sigmaInvTranspose_eq_one_sub, sub_mul, one_mul]

/-- Row agreement (`main.tex:393-446`): for rows `i < n`, `rowPartialSumFinInv D n` matches
`rowPartialSumH D`. -/
theorem rowPartialSumFinInv_apply_lt (D : RiordanArray R) {n : ℕ} {i : Fin (n + 1)}
    (hi : (i : ℕ) < n) (j : Fin (n + 1)) :
    rowPartialSumFinInv D n i j = rowPartialSumH D i.1 j.1 := by
  rw [rowPartialSumFinInv_eq_sub_shiftUp, Matrix.sub_apply, RiordanArray.leadPrincipal_def,
    shiftUpMatrixFin_mul_leadPrincipal_lt (D⁻¹).toMatrix hi j,
    Combinatorics.shiftRowMatrix_apply, RiordanArray.toMatrix_apply,
    Matrix.leadPrincipal_apply, RiordanArray.toMatrix_apply, rowPartialSumH_eq_sub]

/-- Last-row formula (`main.tex:435-446`): row `n` of `rowPartialSumFinInv D n` equals row `n`
of `(D⁻¹).toMatrix`. -/
theorem rowPartialSumFinInv_apply_last (D : RiordanArray R) (n : ℕ) (j : Fin (n + 1)) :
    rowPartialSumFinInv D n (Fin.last n) j = (D⁻¹).entry n j.1 := by
  rw [rowPartialSumFinInv_eq_sub_shiftUp, Matrix.sub_apply, RiordanArray.leadPrincipal_def,
    shiftUpMatrixFin_mul_leadPrincipal_last (D⁻¹).toMatrix n j, sub_zero,
    Matrix.leadPrincipal_apply, RiordanArray.toMatrix_apply, Fin.val_last]

/-- Entry evaluation for `rowPartialSumFinInv D n`. -/
theorem rowPartialSumFinInv_apply (D : RiordanArray R) (n : ℕ) (i j : Fin (n + 1)) :
    rowPartialSumFinInv D n i j =
      if (i : ℕ) < n then rowPartialSumH D i.1 j.1 else (D⁻¹).entry n j.1 := by
  by_cases hi : (i : ℕ) < n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), rowPartialSumFinInv_apply_lt D hi j]
  · have hilast : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    subst hilast
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), rowPartialSumFinInv_apply_last]

/-- Difference between `rowPartialSumFinInv D n` and `(rowPartialSumH D).leadPrincipal n`
(`main.tex:435-446`). -/
theorem rowPartialSumFinInv_sub_leadPrincipal_rowPartialSumH (D : RiordanArray R) (n : ℕ)
    (i j : Fin (n + 1)) :
    rowPartialSumFinInv D n i j - (rowPartialSumH D).leadPrincipal n i j =
      if i = Fin.last n then (D⁻¹).entry (n + 1) j.1 else 0 := by
  by_cases hi : (i : ℕ) < n
  · have hine : i ≠ Fin.last n := Fin.ne_of_lt (by simpa [Fin.lt_def] using hi)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hine), rowPartialSumFinInv_apply_lt D hi j,
      Matrix.leadPrincipal_apply, sub_self]
  · have hilast : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    subst hilast
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rowPartialSumFinInv_apply_last,
      Matrix.leadPrincipal_apply, rowPartialSumH_eq_sub, Fin.val_last, sub_sub_cancel]

end QuotientArraysAndH

/-! ### 4. Concrete `6 × 6` Examples -/

section ConcreteExamples

/-- Barry's Section 3 example (`main.tex:261-335`):
`((1 + x) / (1 - 2x), x(1 - x) / (1 - 3x))`. -/
noncomputable def barryExArray (R : Type*) [CommRing R] : RiordanArray R where
  g := (1 + PowerSeries.X) * PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1
  f := PowerSeries.X * ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - 3 * PowerSeries.X) 1)
  isUnit_constantCoeff_g := by rw [map_mul, PowerSeries.constantCoeff_invOfUnit]; simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_invOfUnit]
    simp

/-- Unfolding formula for `barryExArray`. -/
theorem barryExArray_def (R : Type*) [CommRing R] :
    barryExArray R =
      ⟨(1 + PowerSeries.X) * PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1,
        PowerSeries.X * ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - 3 * PowerSeries.X) 1),
        by rw [map_mul, PowerSeries.constantCoeff_invOfUnit]; simp, by simp, by
          rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            map_mul, PowerSeries.constantCoeff_invOfUnit]
          simp⟩ := by rfl

/-- First generating series of `barryExArray R`. -/
@[simp] theorem barryExArray_g (R : Type*) [CommRing R] :
    (barryExArray R).g =
      (1 + PowerSeries.X) * PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1 := by rfl

/-- Second generating series of `barryExArray R`. -/
@[simp] theorem barryExArray_f (R : Type*) [CommRing R] :
    (barryExArray R).f =
      PowerSeries.X *
        ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - 3 * PowerSeries.X) 1) := by
  rfl

private def barryGSeq (n : ℕ) : ℤ := if n = 0 then 1 else 3 * (2 : ℤ) ^ (n - 1)
private def barryFSeq (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else 2 * (3 : ℤ) ^ (n - 2)
private def seqMul (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
private def seqPow (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => seqMul (seqPow a k) a n

private lemma barryEx_g_eq_mk : (barryExArray ℤ).g = PowerSeries.mk barryGSeq := by
  have hu : IsUnit (1 - 2 * PowerSeries.X : ℤ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  refine hu.mul_left_cancel ?_
  have h1 : (1 - 2 * PowerSeries.X) * (barryExArray ℤ).g = 1 + PowerSeries.X := by
    rw [barryExArray_g, mul_left_comm,
      PowerSeries.mul_invOfUnit (1 - 2 * PowerSeries.X) 1 (by simp), mul_one]
  have h2 : (1 - 2 * PowerSeries.X) * PowerSeries.mk barryGSeq = 1 + PowerSeries.X := by
    ext n
    rw [sub_mul, one_mul, map_sub, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by simp, mul_assoc,
      PowerSeries.coeff_C_mul]
    rcases n with _ | _ | m
    · simp [barryGSeq]
    · simp [barryGSeq]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_add,
        PowerSeries.coeff_one, PowerSeries.coeff_X]
      simp [barryGSeq, pow_succ]; ring
  exact h1.trans h2.symm

private lemma barryEx_f_eq_mk : (barryExArray ℤ).f = PowerSeries.mk barryFSeq := by
  have hu : IsUnit (1 - 3 * PowerSeries.X : ℤ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  refine hu.mul_left_cancel ?_
  have h1 : (1 - 3 * PowerSeries.X) * (barryExArray ℤ).f =
      PowerSeries.X * (1 - PowerSeries.X) := by
    have hmul : (1 - 3 * PowerSeries.X : ℤ⟦X⟧) * (PowerSeries.X * ((1 - PowerSeries.X) *
          PowerSeries.invOfUnit (1 - 3 * PowerSeries.X) 1)) =
        PowerSeries.X * (1 - PowerSeries.X) *
          ((1 - 3 * PowerSeries.X) * PowerSeries.invOfUnit (1 - 3 * PowerSeries.X) 1) := by ring
    rw [barryExArray_f, hmul,
      PowerSeries.mul_invOfUnit (1 - 3 * PowerSeries.X : ℤ⟦X⟧) 1 (by simp), mul_one]
  have h2 : (1 - 3 * PowerSeries.X) * PowerSeries.mk barryFSeq =
      PowerSeries.X * (1 - PowerSeries.X) := by
    ext n
    rw [sub_mul, one_mul, map_sub, show (3 : ℤ⟦X⟧) = PowerSeries.C 3 by simp, mul_assoc,
      PowerSeries.coeff_C_mul]
    rcases n with _ | _ | _ | m
    · simp [barryFSeq]
    · simp [barryFSeq]
    · simp [barryFSeq]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_X_mul]
      simp [barryFSeq, pow_succ, PowerSeries.coeff_X]; ring
  exact h1.trans h2.symm

private lemma coeff_mul_seqMul {φ ψ : ℤ⟦X⟧} {a b : ℕ → ℤ}
    (h1 : ∀ n, PowerSeries.coeff n φ = a n) (h2 : ∀ n, PowerSeries.coeff n ψ = b n) (n : ℕ) :
    PowerSeries.coeff n (φ * ψ) = seqMul a b n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i φ * PowerSeries.coeff j ψ) n, seqMul]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [h1, h2]

private lemma coeff_barryEx_pow (k n : ℕ) :
    PowerSeries.coeff n ((barryExArray ℤ).f ^ k) = seqPow barryFSeq k n := by
  induction k generalizing n with
  | zero => simp [seqPow, PowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_seqMul ih (fun m ↦ by rw [barryEx_f_eq_mk, PowerSeries.coeff_mk]) n

/-- Concrete `6 × 6` verification of Barry's Example (`main.tex:261-335`) for
`M = ((1 + x)/(1 - 2x), x(1 - x)/(1 - 3x))`. -/
theorem barryExArray_six_by_six_witness :
    let M₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 0, 0, 0, 0, 0; 3, 1, 0, 0, 0, 0; 6, 5, 1, 0, 0, 0;
         12, 18, 7, 1, 0, 0; 24, 60, 34, 9, 1, 0; 48, 192, 144, 54, 11, 1]
    let N₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 0, 0, 0, 0, 0; -3, 1, 0, 0, 0, 0; 9, -5, 1, 0, 0, 0;
         -21, 17, -7, 1, 0, 0; 39, -43, 29, -9, 1, 0; -63, 83, -85, 45, -11, 1]
    let S₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 1, 1, 1, 1, 1; 3, 4, 4, 4, 4, 4; 6, 11, 12, 12, 12, 12;
         12, 30, 37, 38, 38, 38; 24, 84, 118, 127, 128, 128; 48, 240, 384, 438, 449, 450]
    let H₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![4, -1, 0, 0, 0, 0; -12, 6, -1, 0, 0, 0; 30, -22, 8, -1, 0, 0;
         -60, 60, -36, 10, -1, 0; 102, -126, 114, -54, 12, -1; -63, 83, -85, 45, -11, 1]
    (barryExArray ℤ).leadPrincipal 5 = M₆ ∧
      ((barryExArray ℤ)⁻¹).leadPrincipal 5 = N₆ ∧
      (rowPartialSum (barryExArray ℤ).toMatrix).leadPrincipal 5 = S₆ ∧
      rowPartialSumFinInv (barryExArray ℤ) 5 = H₆ ∧
      rowPartialSumFinInv (barryExArray ℤ) 5 = N₆ + (-shiftUpMatrixFin ℤ 5) * N₆ := by
  intro M₆ N₆ S₆ H₆
  have hM : (barryExArray ℤ).leadPrincipal 5 = M₆ := by
    ext i j
    rw [RiordanArray.leadPrincipal_apply, RiordanArray.entry_def,
      coeff_mul_seqMul (fun m ↦ by rw [barryEx_g_eq_mk, PowerSeries.coeff_mk])
        (coeff_barryEx_pow j.1) i.1]
    fin_cases i <;> fin_cases j <;> decide
  have hMN : M₆ * N₆ = 1 := by decide
  have hN : ((barryExArray ℤ)⁻¹).leadPrincipal 5 = N₆ := by
    calc
      ((barryExArray ℤ)⁻¹).leadPrincipal 5
        = ((barryExArray ℤ)⁻¹).leadPrincipal 5 * (M₆ * N₆) := by rw [hMN, mul_one]
      _ = (((barryExArray ℤ)⁻¹).leadPrincipal 5 * (barryExArray ℤ).leadPrincipal 5) * N₆ := by
          rw [hM, mul_assoc]
      _ = N₆ := by
          rw [← RiordanArray.leadPrincipal_mul, inv_mul_cancel, RiordanArray.leadPrincipal_one,
            one_mul]
  have hS : (rowPartialSum (barryExArray ℤ).toMatrix).leadPrincipal 5 = S₆ := by
    rw [leadPrincipal_rowPartialSum, ← RiordanArray.leadPrincipal_def, hM]
    ext i j; simp only [Matrix.mul_apply, Matrix.leadPrincipal_apply, sigmaTranspose_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hH : rowPartialSumFinInv (barryExArray ℤ) 5 = H₆ := by
    rw [rowPartialSumFinInv_eq_sub_shiftUp, hN]
    ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, shiftUpMatrixFin_apply]
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨hM, hN, hS, hH, by rw [rowPartialSumFinInv_eq_sub_shiftUp, hN, sub_eq_add_neg, neg_mul]⟩

/-- Pascal example (`main.tex:390`): `(negGArray (RiordanArray.pascal R))⁻¹`. -/
theorem inv_negGArray_pascal (R : Type*) [CommRing R] :
    ((negGArray (RiordanArray.pascal R))⁻¹).g = (-PowerSeries.mk fun n ↦ (-1 : R) ^ n) ∧
      ((negGArray (RiordanArray.pascal R))⁻¹).f =
        PowerSeries.X * (PowerSeries.mk fun n ↦ (-1 : R) ^ n) :=
  ⟨by rw [inv_negGArray_g, RiordanArray.inv_pascal_g],
   by rw [inv_negGArray_f, RiordanArray.inv_pascal_f]⟩

/-- Pascal example (`main.tex:391`): `(negQuotientArray (RiordanArray.pascal R))⁻¹`. -/
theorem inv_negQuotientArray_pascal (R : Type*) [CommRing R] :
    ((negQuotientArray (RiordanArray.pascal R))⁻¹).g =
        -(1 - PowerSeries.X) * (PowerSeries.mk fun n ↦ (-1 : R) ^ n) ∧
      ((negQuotientArray (RiordanArray.pascal R))⁻¹).f =
        PowerSeries.X * (PowerSeries.mk fun n ↦ (-1 : R) ^ n) :=
  ⟨by rw [inv_negQuotientArray_g, RiordanArray.inv_pascal_g],
   by rw [inv_negQuotientArray_f, RiordanArray.inv_pascal_f]⟩

/-- Concrete `6 × 6` Pascal truncation witness (`main.tex:393-446`). -/
theorem pascal_rowPartialSum_six_by_six_witness :
    let P₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 1, 2, 1, 0, 0, 0;
         1, 3, 3, 1, 0, 0; 1, 4, 6, 4, 1, 0; 1, 5, 10, 10, 5, 1]
    let S₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 1, 1, 1, 1, 1; 1, 2, 2, 2, 2, 2; 1, 3, 4, 4, 4, 4;
         1, 4, 7, 8, 8, 8; 1, 5, 11, 15, 16, 16; 1, 6, 16, 26, 31, 32]
    let F₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![2, -1, 0, 0, 0, 0; -2, 3, -1, 0, 0, 0; 2, -5, 4, -1, 0, 0;
         -2, 7, -9, 5, -1, 0; 2, -9, 16, -14, 6, -1; -1, 5, -10, 10, -5, 1]
    let H₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![2, -1, 0, 0, 0, 0; -2, 3, -1, 0, 0, 0; 2, -5, 4, -1, 0, 0;
         -2, 7, -9, 5, -1, 0; 2, -9, 16, -14, 6, -1; -2, 11, -25, 30, -20, 7]
    let D₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 1, -6, 15, -20, 15, -6]
    (RiordanArray.pascal ℤ).leadPrincipal 5 = P₆ ∧
      (rowPartialSum (RiordanArray.pascal ℤ).toMatrix).leadPrincipal 5 = S₆ ∧
      rowPartialSumFinInv (RiordanArray.pascal ℤ) 5 = F₆ ∧
      (rowPartialSumH (RiordanArray.pascal ℤ)).leadPrincipal 5 = H₆ ∧
      rowPartialSumFinInv (RiordanArray.pascal ℤ) 5 -
        (rowPartialSumH (RiordanArray.pascal ℤ)).leadPrincipal 5 = D₆ := by
  intro P₆ S₆ F₆ H₆ D₆
  have hP : (RiordanArray.pascal ℤ).leadPrincipal 5 = P₆ := by
    ext i j; rw [RiordanArray.leadPrincipal_apply, RiordanArray.pascal_entry]
    fin_cases i <;> fin_cases j <;> decide
  have hS : (rowPartialSum (RiordanArray.pascal ℤ).toMatrix).leadPrincipal 5 = S₆ := by
    ext i j; rw [Matrix.leadPrincipal_apply, rowPartialSum_apply]
    simp only [RiordanArray.toMatrix_apply, RiordanArray.pascal_entry]
    fin_cases i <;> fin_cases j <;> decide
  have hF : rowPartialSumFinInv (RiordanArray.pascal ℤ) 5 = F₆ := by
    ext i j
    simp only [rowPartialSumFinInv_apply, rowPartialSumH_eq_sub, RiordanArray.inv_pascal_entry]
    fin_cases i <;> fin_cases j <;> decide
  have hH : (rowPartialSumH (RiordanArray.pascal ℤ)).leadPrincipal 5 = H₆ := by
    ext i j; rw [Matrix.leadPrincipal_apply, rowPartialSumH_eq_sub,
      RiordanArray.inv_pascal_entry, RiordanArray.inv_pascal_entry]
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨hP, hS, hF, hH, by rw [hF, hH]; decide⟩

end ConcreteExamples

/-! ### 5. Erratum #1: Disproof and Sharp Repair of Corollary (`main.tex:449-452`) -/

section ErratumOne

/-- Embedding of `bivariateGF M` into `(LaurentSeries R)⟦X⟧` (outer `y`, inner Laurent `x`). -/
noncomputable def bivariateGF_laurent {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) :
    (LaurentSeries R)⟦X⟧ :=
  (bivariateGF M).map (HahnSeries.ofPowerSeries ℤ R)

/-- Unfolding formula for `bivariateGF_laurent`. -/
theorem bivariateGF_laurent_def {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) :
    bivariateGF_laurent M = (bivariateGF M).map (HahnSeries.ofPowerSeries ℤ R) := by rfl

/-- Column extraction `[yᵏ] bivariateGF_laurent M`. -/
@[simp]
theorem coeff_bivariateGF_laurent {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (k : ℕ) :
    PowerSeries.coeff k (bivariateGF_laurent M) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n ↦ M n k) := by
  rw [bivariateGF_laurent_def, PowerSeries.coeff_map, coeff_bivariateGF]

/-- Sharp repair of `main.tex:449-452` in `(R⟦X⟧)⟦X⟧` for any `D : RiordanArray R`. -/
theorem rowPartialSumH_bgf_repaired {R : Type*} [CommRing R] (D : RiordanArray R) :
    PowerSeries.C (PowerSeries.X : R⟦X⟧) * bivariateGF (rowPartialSumH D) =
      bivariateGF ((negQuotientArray D)⁻¹).toMatrix +
        PowerSeries.C (PowerSeries.C (PowerSeries.coeff 0 (D⁻¹).g)) := by
  ext k n
  rw [PowerSeries.coeff_C_mul, map_add, coeff_bivariateGF, coeff_bivariateGF]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_add]
    cases n with
    | zero => simp [PowerSeries.coeff_C]
    | succ n => simp
  | succ k =>
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      add_zero]
    cases n with
    | zero => simp [inv_negQuotientArray_entry_zero]
    | succ n => simp

/-- Explicit `invOfUnit` form of `rowPartialSumH_bgf_repaired`. -/
theorem rowPartialSumH_bgf_repaired_invOfUnit {R : Type*} [CommRing R] (D : RiordanArray R) :
    PowerSeries.C (PowerSeries.X : R⟦X⟧) * bivariateGF (rowPartialSumH D) =
      PowerSeries.C (-(1 - PowerSeries.X) * (D⁻¹).g) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C (D⁻¹).f) 1 +
        PowerSeries.C (PowerSeries.C (PowerSeries.coeff 0 (D⁻¹).g)) := by
  rw [rowPartialSumH_bgf_repaired, bivariateGF_riordan, inv_negQuotientArray_g,
    inv_negQuotientArray_f]

/-- Sharp `+ 1` repair in `(R⟦X⟧)⟦X⟧` under `D.IsNormalized`. -/
theorem rowPartialSumH_bgf_repaired_of_isNormalized {R : Type*} [CommRing R]
    {D : RiordanArray R} (hD : D.IsNormalized) :
    PowerSeries.C (PowerSeries.X : R⟦X⟧) * bivariateGF (rowPartialSumH D) =
      bivariateGF ((negQuotientArray D)⁻¹).toMatrix + 1 := by
  have hinv : PowerSeries.coeff 0 (D⁻¹).g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (RiordanArray.isNormalized_iff).mp hD.inv
  rw [rowPartialSumH_bgf_repaired, hinv, map_one, map_one]

/-- Sharp Laurent-series formula over any commutative ring `R` using `HahnSeries.single (-1) 1`.
-/
theorem bivariateGF_laurent_rowPartialSumH_ring {R : Type*} [CommRing R] (D : RiordanArray R) :
    bivariateGF_laurent (rowPartialSumH D) =
      PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : R)) *
        (bivariateGF_laurent ((negQuotientArray D)⁻¹).toMatrix +
          PowerSeries.C (HahnSeries.C (PowerSeries.coeff 0 (D⁻¹).g))) := by
  have hmap := congrArg (PowerSeries.map (HahnSeries.ofPowerSeries ℤ R))
    (rowPartialSumH_bgf_repaired D)
  simp only [map_mul, map_add, PowerSeries.map_C, HahnSeries.ofPowerSeries_C] at hmap
  have hmul :
      HahnSeries.single (-1 : ℤ) (1 : R) *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.X : R⟦X⟧) = 1 := by
    rw [show HahnSeries.ofPowerSeries ℤ R (PowerSeries.X : R⟦X⟧) =
      ((PowerSeries.X : R⟦X⟧) : LaurentSeries R) from rfl, PowerSeries.coe_X,
      HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    ext d; simp [HahnSeries.coeff_one]
  have hleft := congrArg (PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : R)) * ·) hmap
  rw [← mul_assoc, ← map_mul PowerSeries.C, hmul, map_one, one_mul] at hleft
  exact hleft

/-- Sharp Laurent-series formula over any field `K` (`main.tex:449-452` repaired with
`+ coeff 0 (D⁻¹).g`). -/
theorem bivariateGF_laurent_rowPartialSumH {K : Type*} [Field K] (D : RiordanArray K) :
    bivariateGF_laurent (rowPartialSumH D) =
      PowerSeries.C (((PowerSeries.X : K⟦X⟧) : LaurentSeries K)⁻¹) *
        (bivariateGF_laurent ((negQuotientArray D)⁻¹).toMatrix +
          PowerSeries.C (HahnSeries.C (PowerSeries.coeff 0 (D⁻¹).g))) := by
  have hxinv : (((PowerSeries.X : K⟦X⟧) : LaurentSeries K)⁻¹) =
      HahnSeries.single (-1 : ℤ) (1 : K) := by
    rw [PowerSeries.coe_X, HahnSeries.inv_single, inv_one]
  rw [hxinv]
  exact bivariateGF_laurent_rowPartialSumH_ring D

/-- Explicit `invOfUnit` Laurent-series formula for `bivariateGF_laurent (rowPartialSumH D)`. -/
theorem bivariateGF_laurent_rowPartialSumH_invOfUnit {K : Type*} [Field K] (D : RiordanArray K) :
    bivariateGF_laurent (rowPartialSumH D) =
      PowerSeries.C (((PowerSeries.X : K⟦X⟧) : LaurentSeries K)⁻¹) *
        (PowerSeries.C (HahnSeries.ofPowerSeries ℤ K (-(1 - PowerSeries.X) * (D⁻¹).g)) *
          PowerSeries.invOfUnit (1 - PowerSeries.X *
            PowerSeries.C (HahnSeries.ofPowerSeries ℤ K (D⁻¹).f)) 1 +
          PowerSeries.C (HahnSeries.C (PowerSeries.coeff 0 (D⁻¹).g))) := by
  rw [bivariateGF_laurent_rowPartialSumH, bivariateGF_laurent_def, bivariateGF_riordan,
    inv_negQuotientArray_g, inv_negQuotientArray_f, map_mul, PowerSeries.map_C]
  have hu : IsUnit (1 - PowerSeries.X *
      PowerSeries.C (HahnSeries.ofPowerSeries ℤ K (D⁻¹).f) : (LaurentSeries K)⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have hinv : PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C (D⁻¹).f) 1) =
      PowerSeries.invOfUnit (1 - PowerSeries.X *
        PowerSeries.C (HahnSeries.ofPowerSeries ℤ K (D⁻¹).f)) 1 := by
    refine hu.mul_left_cancel ?_
    have h0 := congrArg (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
      (PowerSeries.mul_invOfUnit (1 - PowerSeries.X * PowerSeries.C (D⁻¹).f) 1 (by simp))
    rw [PowerSeries.mul_invOfUnit (1 - PowerSeries.X *
      PowerSeries.C (HahnSeries.ofPowerSeries ℤ K (D⁻¹).f)) 1 (by simp)]
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C] using h0
  rw [hinv]

/-- Sharp `+ 1` Laurent-series formula over any field `K` when `D.IsNormalized`. -/
theorem bivariateGF_laurent_rowPartialSumH_of_isNormalized {K : Type*} [Field K]
    {D : RiordanArray K} (hD : D.IsNormalized) :
    bivariateGF_laurent (rowPartialSumH D) =
      PowerSeries.C (((PowerSeries.X : K⟦X⟧) : LaurentSeries K)⁻¹) *
        (bivariateGF_laurent ((negQuotientArray D)⁻¹).toMatrix + 1) := by
  have hinv : PowerSeries.coeff 0 (D⁻¹).g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (RiordanArray.isNormalized_iff).mp hD.inv
  rw [bivariateGF_laurent_rowPartialSumH, hinv, map_one, map_one]

/-- Non-vacuity witness showing `pascal ℤ` and `pascal ℚ` satisfy `g₀ = 1` and `f₁ = 1`. -/
theorem erratum1_standing_hypotheses_witness :
    (RiordanArray.pascal ℤ).IsNormalized ∧
      PowerSeries.coeff 1 (RiordanArray.pascal ℤ).f = 1 ∧
      (RiordanArray.pascal ℚ).IsNormalized ∧
      PowerSeries.coeff 1 (RiordanArray.pascal ℚ).f = 1 := by
  refine ⟨RiordanArray.isNormalized_pascal ℤ, ?_, RiordanArray.isNormalized_pascal ℚ, ?_⟩
  · rw [RiordanArray.pascal_f, PowerSeries.coeff_succ_X_mul 0,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invOneSubX]
  · rw [RiordanArray.pascal_f, PowerSeries.coeff_succ_X_mul 0,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invOneSubX]

/-- **Erratum #1 Disproof (Laurent series over `ℚ`)**: the `- 1` formula in `main.tex:449-452`
is false for `D = RiordanArray.pascal ℚ` satisfying `D.IsNormalized` and `coeff 1 D.f = 1`. -/
theorem erratum1_rowPartialSumH_bgf_disproof_laurent :
    let D := RiordanArray.pascal ℚ
    D.IsNormalized ∧ PowerSeries.coeff 1 D.f = 1 ∧
      PowerSeries.C (((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)⁻¹) *
          (bivariateGF_laurent ((negQuotientArray D)⁻¹).toMatrix - 1) ≠
        bivariateGF_laurent (rowPartialSumH D) := by
  intro D
  refine ⟨erratum1_standing_hypotheses_witness.2.2.1,
    erratum1_standing_hypotheses_witness.2.2.2, fun h ↦ ?_⟩
  rw [bivariateGF_laurent_rowPartialSumH_of_isNormalized (RiordanArray.isNormalized_pascal ℚ)] at h
  have hmul : ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) *
      (((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)⁻¹) = 1 := mul_inv_cancel₀ (by simp)
  have hc := congrArg (PowerSeries.C ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) * ·) h
  rw [← mul_assoc, ← map_mul PowerSeries.C, hmul, map_one, one_mul,
    ← mul_assoc, ← map_mul PowerSeries.C, hmul, map_one, one_mul] at hc
  have hc0 := congrArg (fun S ↦ (PowerSeries.coeff 0 S).coeff 0) hc
  simp only [map_sub, map_add, PowerSeries.coeff_one, ite_true, HahnSeries.coeff_sub,
    HahnSeries.coeff_add, HahnSeries.coeff_one] at hc0
  linarith

/-- Quantified Erratum #1 refutation over `ℚ`: Corollary `main.tex:449-452` fails even for
normalized Riordan arrays `D` with `coeff 1 D.f = 1` and integral entries. -/
theorem erratum1_not_forall_rowPartialSumH_bgf_laurent :
    ¬ ∀ D : RiordanArray ℚ, D.IsNormalized → PowerSeries.coeff 1 D.f = 1 →
      PowerSeries.C (((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)⁻¹) *
          (bivariateGF_laurent ((negQuotientArray D)⁻¹).toMatrix - 1) =
        bivariateGF_laurent (rowPartialSumH D) := fun h ↦
  erratum1_rowPartialSumH_bgf_disproof_laurent.2.2
    (h (RiordanArray.pascal ℚ) erratum1_rowPartialSumH_bgf_disproof_laurent.1
      erratum1_rowPartialSumH_bgf_disproof_laurent.2.1)

/-- **Erratum #1 Disproof (cleared-denominator over `ℤ` in `(ℤ⟦X⟧)⟦X⟧`)**: for
`D = RiordanArray.pascal ℤ` satisfying `D.IsNormalized` and `coeff 1 D.f = 1`. -/
theorem erratum1_rowPartialSumH_bgf_disproof_int :
    let D := RiordanArray.pascal ℤ
    D.IsNormalized ∧ PowerSeries.coeff 1 D.f = 1 ∧
      PowerSeries.C (PowerSeries.X : ℤ⟦X⟧) * bivariateGF (rowPartialSumH D) ≠
        bivariateGF ((negQuotientArray D)⁻¹).toMatrix - 1 := by
  intro D
  refine ⟨erratum1_standing_hypotheses_witness.1,
    erratum1_standing_hypotheses_witness.2.1, fun h ↦ ?_⟩
  rw [rowPartialSumH_bgf_repaired_of_isNormalized (RiordanArray.isNormalized_pascal ℤ)] at h
  dsimp only [D] at h
  have hc := congrArg (fun S ↦ PowerSeries.coeff 0 (PowerSeries.coeff 0 S)) h
  simp only [map_add, map_sub, PowerSeries.coeff_one, ite_true,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  omega

/-- **Erratum #1 Disproof (`(LaurentSeries ℤ)⟦X⟧`)**: for `D = RiordanArray.pascal ℤ` satisfying
`D.IsNormalized` and `coeff 1 D.f = 1`. -/
theorem erratum1_rowPartialSumH_bgf_disproof_int_laurent :
    let D := RiordanArray.pascal ℤ
    D.IsNormalized ∧ PowerSeries.coeff 1 D.f = 1 ∧
      PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℤ)) *
          (bivariateGF_laurent ((negQuotientArray D)⁻¹).toMatrix - 1) ≠
        bivariateGF_laurent (rowPartialSumH D) := by
  intro D
  refine ⟨erratum1_standing_hypotheses_witness.1,
    erratum1_standing_hypotheses_witness.2.1, fun h ↦ ?_⟩
  have hrep := bivariateGF_laurent_rowPartialSumH_ring D
  have hinv : PowerSeries.coeff 0 (D⁻¹).g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (RiordanArray.isNormalized_iff).mp (RiordanArray.isNormalized_pascal ℤ).inv
  have h1 : PowerSeries.C (HahnSeries.C (1 : ℤ)) = (1 : (LaurentSeries ℤ)⟦X⟧) := by
    ext k d; cases k <;> simp [PowerSeries.coeff_one, HahnSeries.coeff_one]
  rw [hinv, h1] at hrep; rw [hrep] at h
  have hmul : HahnSeries.single (1 : ℤ) (1 : ℤ) * HahnSeries.single (-1 : ℤ) (1 : ℤ) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; ext d; simp [HahnSeries.coeff_one]
  have hc := congrArg (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : ℤ)) * ·) h
  rw [← mul_assoc, ← map_mul PowerSeries.C, hmul, map_one, one_mul,
    ← mul_assoc, ← map_mul PowerSeries.C, hmul, map_one, one_mul] at hc
  have hc0 := congrArg (fun S ↦ (PowerSeries.coeff 0 S).coeff 0) hc
  simp only [map_sub, map_add, PowerSeries.coeff_one, ite_true, HahnSeries.coeff_sub,
    HahnSeries.coeff_add, HahnSeries.coeff_one] at hc0
  omega

end ErratumOne

/-! ### 6. Commutation of Row/Column Partial Sums and Equality of Diagonal Sums -/

section CombinedPartialSums

/-- Proposition (`main.tex:454-455`): `colPartialSum` and `rowPartialSum` commute on any matrix.
-/
theorem colPartialSum_rowPartialSum_eq {R : Type*} [AddCommMonoid R] (M : Matrix ℕ ℕ R) :
    colPartialSum (rowPartialSum M) = rowPartialSum (colPartialSum M) := by
  ext n k; simp only [colPartialSum_apply, rowPartialSum_apply]; exact Finset.sum_comm

/-- Associative product form (`main.tex:457`): `Σ · (D · Σᵀ) = (Σ · D) · Σᵀ`. -/
theorem colPartialSum_rowPartialSum_riordan {R : Type*} [CommRing R] (D : RiordanArray R) :
    colPartialSum (rowPartialSum D.toMatrix) =
        ((sigmaArray R).toMatrix.ltMul D.toMatrix).ltMul (sigmaTranspose R) ∧
      rowPartialSum (colPartialSum D.toMatrix) =
        (sigmaArray R).toMatrix.ltMul (D.toMatrix.ltMul (sigmaTranspose R)) := by
  have hcol := (colPartialSum_eq_sigma_mul D).1
  have h1 : colPartialSum (rowPartialSum D.toMatrix) =
      (sigmaArray R).toMatrix.ltMul (D.toMatrix.ltMul (sigmaTranspose R)) := by
    rw [colPartialSum_rowPartialSum_eq, rowPartialSum_eq_ltMul_sigmaTranspose
      (isLowerTriangular_colPartialSum D.isLowerTriangular_toMatrix), hcol,
      RiordanArray.toMatrix_mul, D.isLowerTriangular_toMatrix.ltMul_assoc]
  have h2 : rowPartialSum (colPartialSum D.toMatrix) =
      ((sigmaArray R).toMatrix.ltMul D.toMatrix).ltMul (sigmaTranspose R) := by
    rw [rowPartialSum_eq_ltMul_sigmaTranspose
      (isLowerTriangular_colPartialSum D.isLowerTriangular_toMatrix), hcol,
      RiordanArray.toMatrix_mul]
  rw [h1, h2, D.isLowerTriangular_toMatrix.ltMul_assoc]; exact ⟨rfl, rfl⟩

/-- Proposition (`main.tex:459-460`) for arbitrary matrices:
`diagonalSum (colPartialSum M) n = diagonalSum (rowPartialSum M) n`. -/
theorem diagonalSum_colPartialSum_eq_rowPartialSum_matrix {R : Type*} [AddCommMonoid R]
    (M : Matrix ℕ ℕ R) (n : ℕ) :
    diagonalSum (colPartialSum M) n = diagonalSum (rowPartialSum M) n := by
  rw [diagonalSum_def, diagonalSum_def]; simp only [colPartialSum_apply, rowPartialSum_apply]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (n - k + 1), M i k =
        ∑ i ∈ Finset.range (n + 1), if i + k ≤ n then M i k else 0 := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  have h2 : ∀ r ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (n - r + 1), M r i =
        ∑ k ∈ Finset.range (n + 1), if r + k ≤ n then M r k else 0 := fun r hr ↦ by
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  calc
    ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), M i k
      = ∑ k ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (n + 1), if i + k ≤ n then M i k else 0 := Finset.sum_congr rfl h1
    _ = ∑ i ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1), if i + k ≤ n then M i k else 0 := Finset.sum_comm
    _ = ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - r + 1), M r i :=
        (Finset.sum_congr rfl h2).symm
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), M (n - k) i := by
        rw [← Finset.sum_range_reflect (fun k ↦ ∑ i ∈ Finset.range (k + 1), M (n - k) i) (n + 1)]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [show n + 1 - 1 - r = n - r by omega, Nat.sub_sub_self hrn]

/-- Generating function of `diagonalSum (rowPartialSum D.toMatrix)` (`main.tex:461-462`). -/
theorem mk_diagonalSum_rowPartialSum {R : Type*} [CommRing R] (D : RiordanArray R) :
    PowerSeries.mk (diagonalSum (rowPartialSum D.toMatrix)) =
        invOneSubX R * PowerSeries.mk (diagonalSum D.toMatrix) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.X * D.f) *
          PowerSeries.mk (diagonalSum (rowPartialSum D.toMatrix)) =
        D.g := by
  have heq : PowerSeries.mk (diagonalSum (rowPartialSum D.toMatrix)) =
      PowerSeries.mk (diagonalSum (colPartialSum D.toMatrix)) := by
    ext n; simp [diagonalSum_colPartialSum_eq_rowPartialSum_matrix D.toMatrix n]
  have h1 : PowerSeries.mk (diagonalSum (rowPartialSum D.toMatrix)) =
      invOneSubX R * PowerSeries.mk (diagonalSum D.toMatrix) := by
    rw [heq]; exact (diagonalSum_colPartialSum D).1
  refine ⟨h1, ?_⟩
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.X * D.f) *
        PowerSeries.mk (diagonalSum (rowPartialSum D.toMatrix))
      = (1 - PowerSeries.X * D.f) *
          (((1 - PowerSeries.X) * invOneSubX R) * PowerSeries.mk (diagonalSum D.toMatrix)) := by
        rw [h1]; ring
    _ = D.g := by rw [one_sub_X_mul_invOneSubX, one_mul, one_sub_X_mul_f_mul_mk_diagonalSum_riordan]

/-- Proposition (`main.tex:459-460`):
`diagonalSum (colPartialSum D.toMatrix) = diagonalSum (rowPartialSum D.toMatrix)`. -/
theorem diagonalSum_colPartialSum_eq_rowPartialSum {R : Type*} [CommRing R] (D : RiordanArray R) :
    diagonalSum (colPartialSum D.toMatrix) = diagonalSum (rowPartialSum D.toMatrix) :=
  funext (diagonalSum_colPartialSum_eq_rowPartialSum_matrix D.toMatrix)

end CombinedPartialSums

end Papers.arxiv_2108_13537
