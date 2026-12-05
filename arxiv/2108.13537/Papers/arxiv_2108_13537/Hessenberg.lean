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
public import Papers.arxiv_2108_13537.RowPartialSum
public import PaperLib.LinearAlgebra.Determinant.LowerHessenberg

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Zhong's Lower-Hessenberg Inversion Theorem and Canonical Riordan Decompositions

This module formalizes Section 4 ("More Hessenberg structure") of `arXiv:2108.13537v1`
(`main.tex`, lines 464–651): Zhong's block plus rank-one inversion
formula for nonsingular lower-Hessenberg matrices with nonzero superdiagonal entries, its
specialization to the finite row-partial-sum inverse `rowPartialSumFinInv D m` via the shifted
quotient Riordan array `zhongRiordanArray D`, the canonical decompositions of the bivariate
generating functions and truncations of `rowPartialSum D.toMatrix` and `D.toMatrix`, and concrete
`6 × 6` witnesses for `barryExArray`. All results are proved under standard Lean axioms.

## Main declarations

- **Zhong's theorem (`main.tex:465-507`)**: `zhongSubmatrix`, `zhongCol`, `zhongRow`, `zhongX`,
  `zhongW`, `zhongBlockMatrix`, `zhongRankOne`, `sum_last_mul_zhongX`,
  `zhong_inv_eq_blockMatrix_add_rankOne`.
- **Riordan specialization (`main.tex:508-516`)**: `zhongRiordanArray`,
  `zhongSubmatrix_rowPartialSumFinInv_succ`, `inv_zhongSubmatrix_rowPartialSumFinInv_succ`.
- **Canonical decompositions (`main.tex:517-523, 620`)**: `rowPartialSum_bivariateGF_decomp`,
  `zhongLowerBlock`, `zhongX_rowPartialSumFinInv`, `zhongW_rowPartialSumFinInv`,
  `zhongRankOne_rowPartialSumFinInv`, `leadPrincipal_rowPartialSum_eq_zhongDecomp`,
  `riordan_bivariateGF_decomp`, `riordanDiffBlock`, `riordanRowSumCol0`,
  `riordan_leadPrincipal_eq_decomp`.
- **Concrete witnesses (`main.tex:524-651`)**: `rowSum_barryExArray_witness`,
  `barryExArray_zhong_five_by_five_witness`, `barryExArray_rowPartialSum_zhong_decomp_witness`,
  `barryExArray_riordan_decomp_witness`.

## Source correspondence

Section 4 of `main.tex` (`arXiv:2108.13537v1`):
- Zhong's block partition and Theorem `\label{eqn}` (`main.tex:465-507`): `zhongSubmatrix`,
  `zhongCol`, `zhongRow`, `zhongX`, `zhongW`, `zhongBlockMatrix`, `zhongRankOne`,
  `sum_last_mul_zhongX`, `zhong_inv_eq_blockMatrix_add_rankOne`.
- Proposition (`main.tex:510`) and Corollary (`main.tex:514`): `zhongRiordanArray`,
  `zhongSubmatrix_rowPartialSumFinInv_succ`, `inv_zhongSubmatrix_rowPartialSumFinInv_succ`.
- Proposition (`main.tex:518-520`) and row-sum/all-ones identification (`main.tex:523`):
  `rowPartialSum_bivariateGF_decomp_poly`, `rowPartialSum_bivariateGF_decomp_cleared`,
  `rowPartialSum_bivariateGF_decomp`, `zhongX_rowPartialSumFinInv`, `zhongW_rowPartialSumFinInv`,
  `zhongRankOne_rowPartialSumFinInv`, `zhongX_rowPartialSumFinInv_of_isNormalized`,
  `zhongW_rowPartialSumFinInv_of_isNormalized`, `leadPrincipal_rowPartialSum_eq_zhongDecomp`.
- Example (`main.tex:524-618`): `rowSum_barryExArray_witness`,
  `barryExArray_zhong_five_by_five_witness`, `barryExArray_rowPartialSum_zhong_decomp_witness`.
- Original Riordan decomposition (`main.tex:620`) and Example (`main.tex:621-651`):
  `riordan_bivariateGF_decomp`, `riordan_leadPrincipal_eq_decomp`,
  `barryExArray_riordan_decomp_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13537

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### 1. Zhong's Lower-Hessenberg Block Partition and Inversion Theorem -/

section ZhongPartition

variable {R : Type*} {m : ℕ}

/-- The `m × m` lower-triangular block `P_{n-1}` obtained from an `(m + 1) × (m + 1)` matrix `H`
by deleting its last row and first column (`main.tex:474-491`). -/
def zhongSubmatrix (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ H i.castSucc j.succ

/-- Unfolding formula for `zhongSubmatrix`. -/
theorem zhongSubmatrix_def (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    zhongSubmatrix H = Matrix.of fun i j ↦ H i.castSucc j.succ := by rfl

/-- Entry evaluation for `zhongSubmatrix`. -/
@[simp, grind =]
theorem zhongSubmatrix_apply (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin m) :
    zhongSubmatrix H i j = H i.castSucc j.succ := by rfl

/-- The first-column vector `C_{n-1}` of length `m` (`main.tex:482`). -/
def zhongCol (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin m → R :=
  fun i ↦ H i.castSucc 0

/-- Unfolding formula for `zhongCol`. -/
theorem zhongCol_def (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    zhongCol H = fun i ↦ H i.castSucc 0 := by rfl

/-- Entry evaluation for `zhongCol`. -/
@[simp, grind =]
theorem zhongCol_apply (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin m) :
    zhongCol H i = H i.castSucc 0 := by rfl

/-- The last-row tail vector `R_{n-1}^T` of length `m` (`main.tex:483`). -/
def zhongRow (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin m → R :=
  fun j ↦ H (Fin.last m) j.succ

/-- Unfolding formula for `zhongRow`. -/
theorem zhongRow_def (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    zhongRow H = fun j ↦ H (Fin.last m) j.succ := by rfl

/-- Entry evaluation for `zhongRow`. -/
@[simp, grind =]
theorem zhongRow_apply (H : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin m) :
    zhongRow H j = H (Fin.last m) j.succ := by rfl

/-- When `H` is lower Hessenberg, `zhongSubmatrix H` is lower triangular. -/
theorem isLowerTriangular_zhongSubmatrix [Zero R]
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hH : H.IsLowerHessenberg) :
    (zhongSubmatrix H).IsLowerTriangular := by
  intro i j hij
  have hlt : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
  rw [zhongSubmatrix_apply]
  exact hH i.castSucc j.succ (by simp [Fin.val_castSucc, Fin.val_succ]; omega)

/-- Determinant of `zhongSubmatrix H` for lower-Hessenberg `H`: product of superdiagonal
entries `H j.castSucc j.succ`. -/
theorem det_zhongSubmatrix [CommRing R] {H : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hH : H.IsLowerHessenberg) :
    (zhongSubmatrix H).det = ∏ j : Fin m, H j.castSucc j.succ := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_zhongSubmatrix hH)]
  exact Finset.prod_congr rfl fun j _ ↦ rfl

/-- When `H` is lower Hessenberg with unit superdiagonal entries, `zhongSubmatrix H` has unit
determinant. -/
theorem isUnit_det_zhongSubmatrix [CommRing R] {H : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, IsUnit (H i.castSucc i.succ)) :
    IsUnit (zhongSubmatrix H).det := by
  rw [det_zhongSubmatrix hH]
  exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun i _ ↦ hα i

end ZhongPartition

section ZhongVectors

variable {K : Type*} [Field K] {m : ℕ}

/-- Right-inverse identity for `zhongSubmatrix H` over a field `K`. -/
theorem zhongSubmatrix_mul_inv {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0) :
    zhongSubmatrix H * (zhongSubmatrix H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Ne.isUnit (by
    rw [det_zhongSubmatrix hH]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i))

/-- Left-inverse identity for `zhongSubmatrix H` over a field `K`. -/
theorem inv_mul_zhongSubmatrix {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0) :
    (zhongSubmatrix H)⁻¹ * zhongSubmatrix H = 1 :=
  Matrix.nonsing_inv_mul _ (Ne.isUnit (by
    rw [det_zhongSubmatrix hH]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i))

/-- Zhong's forward-recursive vector `x = (x_0, ..., x_m)` (`main.tex:500-502`). -/
noncomputable def zhongX (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin (m + 1)) : K :=
  if hi : (i : ℕ) = 0 then 1
  else
    -(∑ j ∈ (Finset.Iio i).attach,
        H ⟨i.1 - 1, by omega⟩ j.1 * zhongX H j.1) /
      H ⟨i.1 - 1, by omega⟩ i
termination_by i.1
decreasing_by
  exact Fin.lt_def.mp (Finset.mem_Iio.mp j.2)

/-- Unfolding formula for `zhongX`. -/
theorem zhongX_def (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin (m + 1)) :
    zhongX H i =
      if (i : ℕ) = 0 then 1
      else
        -(∑ j ∈ Finset.Iio i, H ⟨i.1 - 1, by omega⟩ j * zhongX H j) /
          H ⟨i.1 - 1, by omega⟩ i := by
  conv_lhs => rw [zhongX]
  split_ifs with hi
  · rfl
  · congr 2
    exact Finset.sum_attach (Finset.Iio i) fun j ↦ H ⟨i.1 - 1, by omega⟩ j * zhongX H j

/-- Initial entry `zhongX H 0 = 1`. -/
@[simp]
theorem zhongX_zero (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : zhongX H 0 = 1 := by
  rw [zhongX_def]; simp

/-- Successor recurrence for `zhongX` (`main.tex:502`). -/
theorem zhongX_succ (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin m) :
    zhongX H i.succ =
      -(∑ j ∈ Finset.Iic i.castSucc, H i.castSucc j * zhongX H j) / H i.castSucc i.succ := by
  rw [zhongX_def, ite_eq_right_iff.mpr (by simp [Fin.val_succ])]
  have hrow : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = i.castSucc := by
    ext; simp [Fin.val_succ, Fin.val_castSucc]
  have hIio : Finset.Iio i.succ = Finset.Iic i.castSucc := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [hrow, hIio]

private lemma sum_row_castSucc_eq_add_sum_Iic {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (i : Fin m) (v : Fin (m + 1) → K) :
    ∑ j : Fin (m + 1), H i.castSucc j * v j =
      H i.castSucc i.succ * v i.succ +
        ∑ j ∈ Finset.Iic i.castSucc, H i.castSucc j * v j := by
  have hs :
      ∑ j : Fin (m + 1), H i.castSucc j * v j =
        ∑ j ∈ Finset.Iic i.succ, H i.castSucc j * v j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_Iic, not_le, Fin.lt_def, Fin.val_succ] at hj
    rw [hH i.castSucc j (by simpa [Fin.val_castSucc] using hj), zero_mul]
  have hIic : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  have hnot : i.succ ∉ Finset.Iic i.castSucc := by
    simp [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  rw [hs, hIic, Finset.sum_insert hnot]

/-- For lower-Hessenberg `H` with nonzero superdiagonal entries, `(H *ᵥ zhongX H)` vanishes on
all rows `i.castSucc` (`i : Fin m`). -/
theorem zhongX_mulVec_castSucc {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0) (i : Fin m) :
    ∑ j : Fin (m + 1), H i.castSucc j * zhongX H j = 0 := by
  rw [sum_row_castSucc_eq_add_sum_Iic hH i, zhongX_succ H i, mul_div_cancel₀ _ (hα i)]
  ring

/-- Uniqueness of `zhongX H` from `y 0 = 1` and `(H *ᵥ y) i.castSucc = 0` (`i : Fin m`). -/
theorem eq_zhongX_of_mulVec_zero {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0)
    {y : Fin (m + 1) → K} (hy0 : y 0 = 1)
    (hy : ∀ i : Fin m, ∑ j : Fin (m + 1), H i.castSucc j * y j = 0) :
    y = zhongX H := by
  have hall : ∀ n : ℕ, ∀ hn : n < m + 1, y ⟨n, hn⟩ = zhongX H ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases n with
      | zero => exact hy0.trans (zhongX_zero H).symm
      | succ k =>
        let i : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hn⟩
        have hisucc : (⟨k + 1, hn⟩ : Fin (m + 1)) = i.succ := Fin.ext rfl
        rw [hisucc]
        have h1 := hy i
        have h2 := zhongX_mulVec_castSucc hH hα i
        rw [sum_row_castSucc_eq_add_sum_Iic hH i] at h1 h2
        have hsum :
            ∑ j ∈ Finset.Iic i.castSucc, H i.castSucc j * y j =
              ∑ j ∈ Finset.Iic i.castSucc, H i.castSucc j * zhongX H j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] at hj
          have hj_eq := ih j.1 (by dsimp [i] at hj; omega) j.isLt
          congr 1
        rw [hsum] at h1
        exact mul_left_cancel₀ (hα i) (by linear_combination h1 - h2)
  ext k; exact hall k.1 k.isLt

/-- Determinant relation `H.det = (-1) ^ m * (∑ k, H (Fin.last m) k * zhongX H k) * ∏ j, α j`.
-/
theorem det_eq_neg_one_pow_mul_sum_last_mul_zhongX
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hH : H.IsLowerHessenberg)
    (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0) :
    H.det =
      (-1 : K) ^ m * (∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k) *
        ∏ j : Fin m, H j.castSucc j.succ := by
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j ↦ if j = 0 then zhongX H i else if i = j then 1 else 0
  have hE_lt : E.IsLowerTriangular := fun i j hij ↦ by
    have hlt : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
    simp [E, show j ≠ 0 from fun h ↦ by simp [h] at hlt, Fin.ne_of_lt (Fin.lt_def.mpr hlt)]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hE_lt]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = 0 <;> simp [E, hi]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := H * E
  have hM_col0 : ∀ i : Fin (m + 1), M i 0 = ∑ k : Fin (m + 1), H i k * zhongX H k := fun i ↦ by
    dsimp [M]; rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [E]
  have hM_sub : M.submatrix (Fin.last m).succAbove Fin.succ = zhongSubmatrix H := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last, zhongSubmatrix_apply]
    dsimp [M]
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [E, Fin.succ_ne_zero]
    · intro k _ hk; simp [E, Fin.succ_ne_zero j, hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hM_det : M.det = H.det := by
    rw [← mul_one H.det, ← hE_det, ← Matrix.det_mul]
  rw [← hM_det, Matrix.det_succ_column_zero M, Finset.sum_eq_single (Fin.last m)]
  · rw [Fin.val_last, hM_col0, hM_sub, det_zhongSubmatrix hH]
  · intro i _ hi
    have hilt : (i : ℕ) < m := by
      have := Fin.val_ne_of_ne hi; rw [Fin.val_last] at this; omega
    have hcast : i = (⟨i.1, hilt⟩ : Fin m).castSucc := Fin.ext rfl
    rw [hcast, hM_col0, zhongX_mulVec_castSucc hH hα, mul_zero, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Note (`main.tex:507`): `∑ k, H (Fin.last m) k * zhongX H k = (-1)^m * H.det / ∏ j, α j`. -/
theorem sum_last_mul_zhongX {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0) :
    ∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k =
      (-1 : K) ^ m * H.det / ∏ j : Fin m, H j.castSucc j.succ := by
  have hdet := det_eq_neg_one_pow_mul_sum_last_mul_zhongX hH hα
  have hprod_ne : (∏ j : Fin m, H j.castSucc j.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hα j
  have hneg_sq : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [eq_div_iff hprod_ne]
  calc
    (∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k) * ∏ j : Fin m, H j.castSucc j.succ
      = ((-1 : K) ^ m * (-1 : K) ^ m) *
          ((∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k) *
            ∏ j : Fin m, H j.castSucc j.succ) := by rw [hneg_sq, one_mul]
    _ = (-1 : K) ^ m * H.det := by rw [hdet]; ring

/-- Under the hypotheses of Zhong's theorem, `∑ k, H (Fin.last m) k * zhongX H k ≠ 0`. -/
theorem sum_last_mul_zhongX_ne_zero {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0)
    (hdet : H.det ≠ 0) :
    ∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k ≠ 0 := by
  rw [sum_last_mul_zhongX hH hα]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) hdet)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hα j)

/-- Zhong's backward-recursive vector `w = (w_0, ..., w_m)` (`main.tex:503-505`). -/
noncomputable def zhongW (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin (m + 1)) : K :=
  if hi : (i : ℕ) = m then
    (∑ j : Fin (m + 1), H (Fin.last m) j * zhongX H j)⁻¹
  else
    -(∑ j ∈ (Finset.Ioi i).attach,
        H j.1 ⟨i.1 + 1, by omega⟩ * zhongW H j.1) /
      H i ⟨i.1 + 1, by omega⟩
termination_by m - i.1
decreasing_by
  exact Nat.sub_lt_sub_left
    (Nat.lt_of_lt_of_le (Fin.lt_def.mp (Finset.mem_Ioi.mp j.2)) (Nat.lt_succ_iff.mp j.1.isLt))
    (Fin.lt_def.mp (Finset.mem_Ioi.mp j.2))

/-- Unfolding formula for `zhongW`. -/
theorem zhongW_def (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin (m + 1)) :
    zhongW H i =
      if hi : (i : ℕ) = m then
        (∑ j : Fin (m + 1), H (Fin.last m) j * zhongX H j)⁻¹
      else
        -(∑ j ∈ Finset.Ioi i, H j ⟨i.1 + 1, by omega⟩ * zhongW H j) /
          H i ⟨i.1 + 1, by omega⟩ := by
  conv_lhs => rw [zhongW]
  split_ifs with hi
  · rfl
  · congr 2
    exact Finset.sum_attach (Finset.Ioi i) fun j ↦ H j ⟨i.1 + 1, by omega⟩ * zhongW H j

/-- Last entry `zhongW H (Fin.last m)` (`main.tex:504`). -/
theorem zhongW_last (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    zhongW H (Fin.last m) = (∑ j : Fin (m + 1), H (Fin.last m) j * zhongX H j)⁻¹ := by
  rw [zhongW_def]; simp [Fin.val_last]

/-- Backward recurrence for `zhongW` (`main.tex:505`). -/
theorem zhongW_castSucc (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin m) :
    zhongW H i.castSucc =
      -(∑ j ∈ Finset.Ioi i.castSucc, H j i.succ * zhongW H j) / H i.castSucc i.succ := by
  rw [zhongW_def]
  have hne : (i.castSucc : ℕ) ≠ m := by simp [Fin.val_castSucc]; omega
  split_ifs with h
  · exact absurd h hne
  · have hcol : (⟨(i.castSucc : ℕ) + 1, by omega⟩ : Fin (m + 1)) = i.succ :=
      Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
    rw [hcol]

/-- The `(m + 1) × (m + 1)` block matrix `[[0, 0], [(zhongSubmatrix H)⁻¹, 0]]` in Zhong's theorem
(`main.tex:494-499`). -/
noncomputable def zhongBlockMatrix (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    if hi : 0 < (i : ℕ) then
      if hj : (j : ℕ) < m then (zhongSubmatrix H)⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0
    else 0

/-- Unfolding formula for `zhongBlockMatrix`. -/
theorem zhongBlockMatrix_def (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    zhongBlockMatrix H =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        if hi : 0 < (i : ℕ) then
          if hj : (j : ℕ) < m then (zhongSubmatrix H)⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0
        else 0 := by rfl

/-- Entry evaluation for `zhongBlockMatrix`. -/
@[simp, grind =]
theorem zhongBlockMatrix_apply (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : Fin (m + 1)) :
    zhongBlockMatrix H i j =
      if hi : 0 < (i : ℕ) then
        if hj : (j : ℕ) < m then (zhongSubmatrix H)⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0
      else 0 := by rfl

/-- Row `0` of `zhongBlockMatrix H` is `0`. -/
theorem zhongBlockMatrix_zero_row (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (j : Fin (m + 1)) :
    zhongBlockMatrix H 0 j = 0 := by simp

/-- Last column of `zhongBlockMatrix H` is `0`. -/
theorem zhongBlockMatrix_col_last (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin (m + 1)) :
    zhongBlockMatrix H i (Fin.last m) = 0 := by simp [Fin.val_last]

/-- Lower-left `m × m` block evaluation of `zhongBlockMatrix H`. -/
theorem zhongBlockMatrix_succ_castSucc (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (i j : Fin m) :
    zhongBlockMatrix H i.succ j.castSucc = (zhongSubmatrix H)⁻¹ i j := by
  simp [Fin.val_succ, Fin.val_castSucc]

/-- The rank-one outer product `zhongX H * (zhongW H)ᵀ` in Zhong's theorem (`main.tex:499`). -/
noncomputable def zhongRankOne (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j ↦ zhongX H i * zhongW H j

/-- Unfolding formula for `zhongRankOne`. -/
theorem zhongRankOne_def (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    zhongRankOne H = Matrix.of fun i j ↦ zhongX H i * zhongW H j := by rfl

/-- Entry evaluation for `zhongRankOne`. -/
@[simp, grind =]
theorem zhongRankOne_apply (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : Fin (m + 1)) :
    zhongRankOne H i j = zhongX H i * zhongW H j := by rfl

/-- Right-inverse product identity `H * (zhongBlockMatrix H + zhongRankOne H) = 1`. -/
theorem mul_zhongBlockMatrix_add_zhongRankOne {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0)
    (hdet : H.det ≠ 0) :
    H * (zhongBlockMatrix H + zhongRankOne H) = 1 := by
  have hd_ne : (∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k) ≠ 0 :=
    sum_last_mul_zhongX_ne_zero hH hα hdet
  have hP_right : zhongSubmatrix H * (zhongSubmatrix H)⁻¹ = 1 :=
    zhongSubmatrix_mul_inv hH hα
  have hP_left : (zhongSubmatrix H)⁻¹ * zhongSubmatrix H = 1 :=
    inv_mul_zhongSubmatrix hH hα
  have hlast_row : ∀ l : Fin m,
      (H * (zhongBlockMatrix H + zhongRankOne H)) (Fin.last m) l.castSucc = 0 := by
    let v : Fin m → K := fun l ↦
      (H * (zhongBlockMatrix H + zhongRankOne H)) (Fin.last m) l.castSucc
    have hvP : ∀ i : Fin m, ∑ l : Fin m, v l * zhongSubmatrix H l i = 0 := fun i ↦ by
      have hv_eq : ∀ l : Fin m,
          v l = (∑ k' : Fin m, H (Fin.last m) k'.succ * (zhongSubmatrix H)⁻¹ k' l) +
            (∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k) * zhongW H l.castSucc := fun l ↦ by
        dsimp [v]
        rw [Matrix.mul_apply]
        simp_rw [Matrix.add_apply, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Fin.sum_univ_succ, zhongBlockMatrix_zero_row, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun k' _ ↦ by rw [zhongBlockMatrix_succ_castSucc]
        · simp_rw [zhongRankOne_apply, ← mul_assoc, ← Finset.sum_mul]
      simp_rw [hv_eq, add_mul, Finset.sum_add_distrib]
      have hterm1 :
          ∑ l : Fin m,
              (∑ k' : Fin m, H (Fin.last m) k'.succ * (zhongSubmatrix H)⁻¹ k' l) *
                zhongSubmatrix H l i = H (Fin.last m) i.succ := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        have hinner :
            ∑ k' : Fin m, ∑ l : Fin m,
                H (Fin.last m) k'.succ * ((zhongSubmatrix H)⁻¹ k' l * zhongSubmatrix H l i) =
              ∑ k' : Fin m, H (Fin.last m) k'.succ * (1 : Matrix (Fin m) (Fin m) K) k' i := by
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [← Finset.mul_sum, ← Matrix.mul_apply, hP_left]
        rw [hinner, Finset.sum_eq_single i]
        · simp
        · intro k' _ hki; simp [hki]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hterm2 :
          ∑ l : Fin m,
              (∑ k : Fin (m + 1), H (Fin.last m) k * zhongX H k) *
                zhongW H l.castSucc * zhongSubmatrix H l i = -H (Fin.last m) i.succ := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hzero_lt :
            ∑ l : Fin m, zhongW H l.castSucc * zhongSubmatrix H l i =
              zhongW H i.castSucc * H i.castSucc i.succ +
                ∑ l ∈ Finset.Ioi i, zhongW H l.castSucc * H l.castSucc i.succ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), zhongSubmatrix_apply]
          congr 1
          have hsub_eq :
              ∑ l ∈ Finset.Ioi i, zhongW H l.castSucc * H l.castSucc i.succ =
                ∑ l ∈ Finset.univ.erase i, zhongW H l.castSucc * zhongSubmatrix H l i := by
            refine Finset.sum_subset (fun l hl ↦
              Finset.mem_erase.mpr ⟨Fin.ne_of_gt (Finset.mem_Ioi.mp hl), Finset.mem_univ l⟩)
              fun l hl1 hl2 ↦ ?_
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
              not_lt] at hl1 hl2
            have hlt : (l : ℕ) < i := lt_of_le_of_ne hl2 (Fin.val_ne_of_ne hl1)
            rw [hH l.castSucc i.succ (by simp [Fin.val_castSucc, Fin.val_succ]; omega), mul_zero]
          exact hsub_eq.symm
        have hIoi :
            ∑ j ∈ Finset.Ioi i.castSucc, H j i.succ * zhongW H j =
              H (Fin.last m) i.succ * zhongW H (Fin.last m) +
                ∑ l ∈ Finset.Ioi i, zhongW H l.castSucc * H l.castSucc i.succ := by
          have hset : Finset.Ioi i.castSucc =
              insert (Fin.last m) ((Finset.Ioi i).image Fin.castSucc) := by
            ext j
            simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image, Fin.lt_def,
              Fin.val_castSucc]
            constructor
            · intro hj
              by_cases hj_last : j = Fin.last m
              · exact Or.inl hj_last
              · have hj_lt : (j : ℕ) < m := by
                  have := Fin.val_ne_of_ne hj_last; rw [Fin.val_last] at this; omega
                exact Or.inr ⟨⟨j.1, hj_lt⟩, hj, Fin.ext rfl⟩
            · rintro (rfl | ⟨l, hl, rfl⟩)
              · rw [Fin.val_last]; exact i.isLt
              · exact hl
          have hnot : Fin.last m ∉ (Finset.Ioi i).image Fin.castSucc := by
            simp only [Finset.mem_image, Finset.mem_Ioi, not_exists, not_and]
            intro l _ hlm
            have := congrArg Fin.val hlm
            simp [Fin.val_castSucc, Fin.val_last] at this
            omega
          rw [hset, Finset.sum_insert hnot, Finset.sum_image (by
            intro a _ b _ hab; exact Fin.castSucc_injective m hab)]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
        rw [zhongW_castSucc H i, div_mul_cancel₀ _ (hα i), hIoi] at hzero_lt
        have hlin : ∑ l : Fin m, zhongW H l.castSucc * zhongSubmatrix H l i =
            -(H (Fin.last m) i.succ * zhongW H (Fin.last m)) := by
          linear_combination hzero_lt
        rw [hlin, mul_neg, ← mul_assoc, mul_comm _ (H (Fin.last m) i.succ), mul_assoc,
          zhongW_last, mul_inv_cancel₀ hd_ne, mul_one]
      rw [hterm1, hterm2, add_neg_cancel]
    intro l
    change v l = 0
    calc
      v l = ∑ r : Fin m, v r * (1 : Matrix (Fin m) (Fin m) K) r l := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro r _ hrl; simp [hrl]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      _ = ∑ r : Fin m, v r * (zhongSubmatrix H * (zhongSubmatrix H)⁻¹) r l := by rw [hP_right]
      _ = ∑ i : Fin m, (∑ r : Fin m, v r * zhongSubmatrix H r i) * (zhongSubmatrix H)⁻¹ i l := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hvP i, zero_mul]
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · refine Fin.lastCases ?_ (fun l ↦ ?_) b
    · rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp_rw [Matrix.add_apply, zhongBlockMatrix_col_last, zero_add, zhongRankOne_apply,
        ← mul_assoc, ← Finset.sum_mul]
      rw [zhongW_last, mul_inv_cancel₀ hd_ne]
    · rw [hlast_row l, Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ by
        have := congrArg Fin.val h; simp [Fin.val_last, Fin.val_castSucc] at this; omega)]
  · rw [Matrix.mul_apply]
    simp_rw [Matrix.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have hrank : ∑ k : Fin (m + 1), H i.castSucc k * zhongRankOne H k b = 0 := by
      simp_rw [zhongRankOne_apply, ← mul_assoc, ← Finset.sum_mul]
      rw [zhongX_mulVec_castSucc hH hα i, zero_mul]
    rw [hrank, add_zero, Fin.sum_univ_succ, zhongBlockMatrix_zero_row, mul_zero, zero_add]
    refine Fin.lastCases ?_ (fun l ↦ ?_) b
    · have hz :
          ∑ k' : Fin m, H i.castSucc k'.succ * zhongBlockMatrix H k'.succ (Fin.last m) = 0 :=
        Finset.sum_eq_zero fun k' _ ↦ by simp
      rw [hz, Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ by
        have := congrArg Fin.val h; simp [Fin.val_last, Fin.val_castSucc] at this; omega)]
    · have hmul :
          ∑ k' : Fin m, H i.castSucc k'.succ * zhongBlockMatrix H k'.succ l.castSucc =
            (zhongSubmatrix H * (zhongSubmatrix H)⁻¹) i l := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k' _ ↦ by
          rw [zhongSubmatrix_apply, zhongBlockMatrix_succ_castSucc]
      rw [hmul, hP_right, Matrix.one_apply, Matrix.one_apply]
      simp [Fin.ext_iff, Fin.val_castSucc]

/-- Left-inverse product identity `(zhongBlockMatrix H + zhongRankOne H) * H = 1`. -/
theorem zhongBlockMatrix_add_zhongRankOne_mul {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0)
    (hdet : H.det ≠ 0) :
    (zhongBlockMatrix H + zhongRankOne H) * H = 1 :=
  mul_eq_one_comm.mp (mul_zhongBlockMatrix_add_zhongRankOne hH hα hdet)

/-- **Zhong's Lower-Hessenberg Inversion Theorem (`main.tex:493-506`, Theorem `\label{eqn}`)**.
If `H` is a nonsingular `(m + 1) × (m + 1)` lower-Hessenberg matrix over a field `K` with all
superdiagonal entries `H i.castSucc i.succ` nonzero, then
`H⁻¹ = zhongBlockMatrix H + zhongRankOne H`. -/
theorem zhong_inv_eq_blockMatrix_add_rankOne {H : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hH : H.IsLowerHessenberg) (hα : ∀ i : Fin m, H i.castSucc i.succ ≠ 0)
    (hdet : H.det ≠ 0) :
    H⁻¹ = zhongBlockMatrix H + zhongRankOne H :=
  Matrix.inv_eq_right_inv (mul_zhongBlockMatrix_add_zhongRankOne hH hα hdet)

end ZhongVectors

/-! ### 2. Riordan Specialization of `zhongSubmatrix` (`main.tex:508-516`) -/

section RiordanSpecialization

variable {R : Type*} [CommRing R]

/-- Unit constant coefficient of the first generating series of `zhongRiordanArray D`. -/
theorem isUnit_constantCoeff_zhongRiordan (D : RiordanArray R) :
    IsUnit (PowerSeries.constantCoeff
      (-D.g * PowerSeries.shift D.f * PowerSeries.invOfUnit (1 - D.f) 1)) := by
  rw [map_mul, map_mul, map_neg, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one,
    mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.shift D.f),
    PowerSeries.coeff_shift, zero_add]
  exact D.isUnit_constantCoeff_g.neg.mul D.isUnit_coeff_one_f

/-- The shifted quotient Riordan array `(-g * (f / x) / (1 - f), f)` appearing in Proposition
`main.tex:510` and Corollary `main.tex:514`. -/
noncomputable def zhongRiordanArray (D : RiordanArray R) : RiordanArray R where
  g := -D.g * PowerSeries.shift D.f * PowerSeries.invOfUnit (1 - D.f) 1
  f := D.f
  isUnit_constantCoeff_g := isUnit_constantCoeff_zhongRiordan D
  constantCoeff_f := D.constantCoeff_f
  isUnit_coeff_one_f := D.isUnit_coeff_one_f

/-- Unfolding formula for `zhongRiordanArray`. -/
theorem zhongRiordanArray_def (D : RiordanArray R) :
    zhongRiordanArray D =
      ⟨-D.g * PowerSeries.shift D.f * PowerSeries.invOfUnit (1 - D.f) 1, D.f,
        isUnit_constantCoeff_zhongRiordan D, D.constantCoeff_f, D.isUnit_coeff_one_f⟩ := by rfl

/-- First generating series of `zhongRiordanArray D`. -/
@[simp]
theorem zhongRiordanArray_g (D : RiordanArray R) :
    (zhongRiordanArray D).g =
      -D.g * PowerSeries.shift D.f * PowerSeries.invOfUnit (1 - D.f) 1 := by rfl

/-- Second generating series of `zhongRiordanArray D`. -/
@[simp]
theorem zhongRiordanArray_f (D : RiordanArray R) : (zhongRiordanArray D).f = D.f := by rfl

private lemma X_mul_zhongRiordanArray_g (D : RiordanArray R) :
    PowerSeries.X * (zhongRiordanArray D).g = (negQuotientArray D).g * D.f := by
  rw [zhongRiordanArray_g, negQuotientArray_g]
  have hxf : PowerSeries.X * PowerSeries.shift D.f = D.f :=
    PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f
  calc
    PowerSeries.X * (-D.g * PowerSeries.shift D.f * PowerSeries.invOfUnit (1 - D.f) 1)
      = -D.g * (PowerSeries.X * PowerSeries.shift D.f) * PowerSeries.invOfUnit (1 - D.f) 1 := by
        ring
    _ = -D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1 := by rw [hxf]
    _ = -D.g * PowerSeries.invOfUnit (1 - D.f) 1 * D.f := by ring

/-- Entry relation between `(zhongRiordanArray D)⁻¹` and `(negQuotientArray D)⁻¹`:
`((zhongRiordanArray D)⁻¹).entry i j = ((negQuotientArray D)⁻¹).entry (i + 1) (j + 1)`. -/
theorem inv_zhongRiordanArray_entry (D : RiordanArray R) (i j : ℕ) :
    ((zhongRiordanArray D)⁻¹).entry i j = ((negQuotientArray D)⁻¹).entry (i + 1) (j + 1) := by
  let b : R⟦X⟧ := (D⁻¹).f
  have hzf : ((zhongRiordanArray D)⁻¹).f = b := rfl
  have hqf : ((negQuotientArray D)⁻¹).f = b := inv_negQuotientArray_f D
  have hb_subst : PowerSeries.HasSubst b := (D⁻¹).hasSubst_f
  have hsub := congrArg (PowerSeries.subst b) (X_mul_zhongRiordanArray_g D)
  rw [PowerSeries.subst_mul hb_subst, PowerSeries.subst_mul hb_subst,
    PowerSeries.subst_X hb_subst] at hsub
  have hdf : D.f.subst b = PowerSeries.X := by
    have h0 : D.f.subst (D⁻¹).f = PowerSeries.X := by
      rw [RiordanArray.inv_f, PowerSeries.subst_substInvOfIsUnit_right D.f D.constantCoeff_f
        D.isUnit_coeff_one_f]
    exact h0
  rw [hdf] at hsub
  have hzg : ((zhongRiordanArray D)⁻¹).g * (zhongRiordanArray D).g.subst b = 1 :=
    (zhongRiordanArray D).inv_g_mul_subst_inv
  have hqg : ((negQuotientArray D)⁻¹).g * (negQuotientArray D).g.subst b = 1 := by
    rw [← hqf]; exact (negQuotientArray D).inv_g_mul_subst_inv
  have hmul :
      PowerSeries.X * ((zhongRiordanArray D)⁻¹).g = ((negQuotientArray D)⁻¹).g * b := by
    calc
      PowerSeries.X * ((zhongRiordanArray D)⁻¹).g
        = ((zhongRiordanArray D)⁻¹).g *
            (((negQuotientArray D)⁻¹).g * (negQuotientArray D).g.subst b) *
            PowerSeries.X := by rw [hqg, mul_one]; ring
      _ = ((zhongRiordanArray D)⁻¹).g * ((negQuotientArray D)⁻¹).g *
            ((negQuotientArray D).g.subst b * PowerSeries.X) := by ring
      _ = ((zhongRiordanArray D)⁻¹).g * ((negQuotientArray D)⁻¹).g *
            (b * (zhongRiordanArray D).g.subst b) := by rw [← hsub]
      _ = (((zhongRiordanArray D)⁻¹).g * (zhongRiordanArray D).g.subst b) *
            (((negQuotientArray D)⁻¹).g * b) := by ring
      _ = ((negQuotientArray D)⁻¹).g * b := by rw [hzg, one_mul]
  have hpow :
      PowerSeries.X * (((zhongRiordanArray D)⁻¹).g * b ^ j) =
        ((negQuotientArray D)⁻¹).g * b ^ (j + 1) := by
    calc
      PowerSeries.X * (((zhongRiordanArray D)⁻¹).g * b ^ j)
        = (PowerSeries.X * ((zhongRiordanArray D)⁻¹).g) * b ^ j := by ring
      _ = (((negQuotientArray D)⁻¹).g * b) * b ^ j := by rw [hmul]
      _ = ((negQuotientArray D)⁻¹).g * b ^ (j + 1) := by rw [pow_succ', mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff (i + 1)) hpow
  rw [PowerSeries.coeff_succ_X_mul] at hcoeff
  rw [RiordanArray.entry_def, RiordanArray.entry_def, hzf, hqf, hcoeff]

/-- Base case `m = 0` (`n = 1`): `zhongSubmatrix` of a `1 × 1` matrix is the empty `0 × 0`
identity matrix. -/
theorem zhongSubmatrix_rowPartialSumFinInv_zero (D : RiordanArray R) :
    zhongSubmatrix (rowPartialSumFinInv D 0) = 1 :=
  Subsingleton.elim _ _

/-- Proposition (`main.tex:510`): for `m = k + 1`, the `(k + 1) × (k + 1)` submatrix `P_{n-1}` of
`rowPartialSumFinInv D (k + 1)` equals `((zhongRiordanArray D)⁻¹).leadPrincipal k`. -/
theorem zhongSubmatrix_rowPartialSumFinInv_succ (D : RiordanArray R) (k : ℕ) :
    zhongSubmatrix (rowPartialSumFinInv D (k + 1)) =
      ((zhongRiordanArray D)⁻¹).leadPrincipal k := by
  ext i j
  rw [zhongSubmatrix_apply, rowPartialSumFinInv_apply_lt D (by simpa using i.isLt),
    rowPartialSumH_apply, RiordanArray.leadPrincipal_apply, Fin.val_castSucc, Fin.val_succ,
    inv_zhongRiordanArray_entry]

/-- Right inverse relation for `zhongSubmatrix (rowPartialSumFinInv D (k + 1))`. -/
theorem zhongSubmatrix_rowPartialSumFinInv_mul_leadPrincipal (D : RiordanArray R) (k : ℕ) :
    zhongSubmatrix (rowPartialSumFinInv D (k + 1)) *
        (zhongRiordanArray D).leadPrincipal k = 1 := by
  rw [zhongSubmatrix_rowPartialSumFinInv_succ, ← RiordanArray.leadPrincipal_mul, inv_mul_cancel,
    RiordanArray.leadPrincipal_one]

/-- Left inverse relation for `zhongSubmatrix (rowPartialSumFinInv D (k + 1))`. -/
theorem leadPrincipal_mul_zhongSubmatrix_rowPartialSumFinInv (D : RiordanArray R) (k : ℕ) :
    (zhongRiordanArray D).leadPrincipal k *
        zhongSubmatrix (rowPartialSumFinInv D (k + 1)) = 1 := by
  rw [zhongSubmatrix_rowPartialSumFinInv_succ, ← RiordanArray.leadPrincipal_mul, mul_inv_cancel,
    RiordanArray.leadPrincipal_one]

/-- Corollary (`main.tex:514`): `(zhongSubmatrix (rowPartialSumFinInv D (k + 1)))⁻¹ =
(zhongRiordanArray D).leadPrincipal k`. -/
theorem inv_zhongSubmatrix_rowPartialSumFinInv_succ (D : RiordanArray R) (k : ℕ) :
    (zhongSubmatrix (rowPartialSumFinInv D (k + 1)))⁻¹ =
      (zhongRiordanArray D).leadPrincipal k :=
  Matrix.inv_eq_right_inv (zhongSubmatrix_rowPartialSumFinInv_mul_leadPrincipal D k)

end RiordanSpecialization

/-! ### 3. Canonical Decompositions (`main.tex:517-523, 620`) -/

section CanonicalDecomposition

section CommRingDecomp

variable {R : Type*} [CommRing R]

/-- Polynomial-cleared form (`main.tex:518-520`) in `(R⟦X⟧)⟦X⟧`, cleared of
`(1 - Y) * (1 - Y * C D.f) * C (1 - D.f)`. -/
theorem rowPartialSum_bivariateGF_decomp_poly (D : RiordanArray R) :
    (1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f) * PowerSeries.C (1 - D.f) *
        bivariateGF (rowPartialSum D.toMatrix) =
      (1 - PowerSeries.X) * PowerSeries.C (-D.g * D.f) +
        (1 - PowerSeries.X * PowerSeries.C D.f) * PowerSeries.C D.g := by
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f) * PowerSeries.C (1 - D.f) *
        bivariateGF (rowPartialSum D.toMatrix)
      = PowerSeries.C (1 - D.f) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f) *
            bivariateGF (rowPartialSum D.toMatrix)) := by ring
    _ = PowerSeries.C ((1 - D.f) * D.g) := by
        rw [one_sub_y_mul_one_sub_y_f_mul_bivariateGF_rowPartialSum, map_mul]
    _ = (1 - PowerSeries.X) * PowerSeries.C (-D.g * D.f) +
          (1 - PowerSeries.X * PowerSeries.C D.f) * PowerSeries.C D.g := by
        simp only [map_sub, map_mul, map_neg, map_one]; ring

/-- Cleared-`C (1 - D.f)` form of Proposition (`main.tex:518-520`). -/
theorem rowPartialSum_bivariateGF_decomp_cleared (D : RiordanArray R) :
    PowerSeries.C (1 - D.f) * bivariateGF (rowPartialSum D.toMatrix) =
      PowerSeries.C (-D.g * D.f) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
        PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * PowerSeries.C D.g := by
  have hunit : IsUnit ((1 - PowerSeries.X : (R⟦X⟧)⟦X⟧) *
      (1 - PowerSeries.X * PowerSeries.C D.f)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  refine hunit.mul_left_cancel ?_
  have hmul1 :
      (1 - PowerSeries.X * PowerSeries.C D.f) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hmul2 :
      (1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X : (R⟦X⟧)⟦X⟧) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  calc
    ((1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f)) *
        (PowerSeries.C (1 - D.f) * bivariateGF (rowPartialSum D.toMatrix))
      = (1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f) * PowerSeries.C (1 - D.f) *
          bivariateGF (rowPartialSum D.toMatrix) := by ring
    _ = (1 - PowerSeries.X) * PowerSeries.C (-D.g * D.f) +
          (1 - PowerSeries.X * PowerSeries.C D.f) * PowerSeries.C D.g :=
        rowPartialSum_bivariateGF_decomp_poly D
    _ = (1 - PowerSeries.X) * PowerSeries.C (-D.g * D.f) *
            ((1 - PowerSeries.X * PowerSeries.C D.f) *
              PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1) +
          (1 - PowerSeries.X * PowerSeries.C D.f) *
            ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) *
            PowerSeries.C D.g := by rw [hmul1, hmul2, mul_one, mul_one]
    _ = ((1 - PowerSeries.X) * (1 - PowerSeries.X * PowerSeries.C D.f)) *
          (PowerSeries.C (-D.g * D.f) *
              PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
            PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * PowerSeries.C D.g) := by ring

/-- Proposition (`main.tex:518-520`): canonical partial-fraction decomposition of the bivariate
generating function of `rowPartialSum D.toMatrix` in `(R⟦X⟧)⟦X⟧`. -/
theorem rowPartialSum_bivariateGF_decomp (D : RiordanArray R) :
    bivariateGF (rowPartialSum D.toMatrix) =
      PowerSeries.C (-D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
        PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
          PowerSeries.C (D.g * PowerSeries.invOfUnit (1 - D.f) 1) := by
  have hc : PowerSeries.constantCoeff (1 - D.f) = ((1 : Rˣ) : R) := by
    simp [D.constantCoeff_f]
  have h1 :
      PowerSeries.C (PowerSeries.invOfUnit (1 - D.f) 1) * PowerSeries.C (1 - D.f) =
        (1 : (R⟦X⟧)⟦X⟧) := by
    rw [← map_mul, PowerSeries.invOfUnit_mul _ 1 hc, map_one]
  calc
    bivariateGF (rowPartialSum D.toMatrix)
      = PowerSeries.C (PowerSeries.invOfUnit (1 - D.f) 1) *
          (PowerSeries.C (1 - D.f) * bivariateGF (rowPartialSum D.toMatrix)) := by
        rw [← mul_assoc, h1, one_mul]
    _ = PowerSeries.C (PowerSeries.invOfUnit (1 - D.f) 1) *
          (PowerSeries.C (-D.g * D.f) *
              PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
            PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * PowerSeries.C D.g) := by
        rw [rowPartialSum_bivariateGF_decomp_cleared]
    _ = PowerSeries.C (-D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
          PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
            PowerSeries.C (D.g * PowerSeries.invOfUnit (1 - D.f) 1) := by
        rw [mul_add, ← mul_assoc, ← map_mul,
          mul_comm (PowerSeries.invOfUnit (1 - D.f) 1) (-D.g * D.f)]
        congr 1
        rw [mul_left_comm, ← map_mul, mul_comm (PowerSeries.invOfUnit (1 - D.f) 1) D.g]

/-- The `(m + 1) × (m + 1)` lower-left block matrix placing `(zhongRiordanArray D).leadPrincipal`
below row `0` and left of column `m` (`main.tex:576-616`). -/
noncomputable def zhongLowerBlock (D : RiordanArray R) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    if 0 < (i : ℕ) then
      if (j : ℕ) < m then (zhongRiordanArray D).entry (i.1 - 1) j.1 else 0
    else 0

/-- Unfolding formula for `zhongLowerBlock`. -/
theorem zhongLowerBlock_def (D : RiordanArray R) (m : ℕ) :
    zhongLowerBlock D m =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        if 0 < (i : ℕ) then
          if (j : ℕ) < m then (zhongRiordanArray D).entry (i.1 - 1) j.1 else 0
        else 0 := by rfl

/-- Entry evaluation for `zhongLowerBlock`. -/
@[simp, grind =]
theorem zhongLowerBlock_apply (D : RiordanArray R) (m : ℕ) (i j : Fin (m + 1)) :
    zhongLowerBlock D m i j =
      if 0 < (i : ℕ) then
        if (j : ℕ) < m then (zhongRiordanArray D).entry (i.1 - 1) j.1 else 0
      else 0 := by rfl

private lemma coeff_coeff_rowPartialSum_first_term (D : RiordanArray R) (i j : ℕ) :
    PowerSeries.coeff i
        (PowerSeries.coeff j
          (PowerSeries.C (-D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1) *
            PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1)) =
      if 0 < i then (zhongRiordanArray D).entry (i - 1) j else 0 := by
  rw [invOfUnit_one_sub_X_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hx :
      -D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1 * D.f ^ j =
        PowerSeries.X * ((zhongRiordanArray D).g * D.f ^ j) := by
    rw [zhongRiordanArray_g]
    have hxf : PowerSeries.X * PowerSeries.shift D.f = D.f :=
      PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f
    calc
      -D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1 * D.f ^ j
        = -D.g * (PowerSeries.X * PowerSeries.shift D.f) *
            PowerSeries.invOfUnit (1 - D.f) 1 * D.f ^ j := by rw [hxf]
      _ = PowerSeries.X *
            (-D.g * PowerSeries.shift D.f * PowerSeries.invOfUnit (1 - D.f) 1 * D.f ^ j) := by
          ring
  rw [hx]
  cases i with
  | zero => rw [PowerSeries.coeff_zero_X_mul]; simp
  | succ i' =>
    rw [PowerSeries.coeff_succ_X_mul, ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel,
      RiordanArray.entry_def, zhongRiordanArray_f]

private lemma coeff_coeff_rowPartialSum_second_term (D : RiordanArray R) (i j : ℕ) :
    PowerSeries.coeff i
        (PowerSeries.coeff j
          (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
            PowerSeries.C (D.g * PowerSeries.invOfUnit (1 - D.f) 1))) =
      rowSum D.toMatrix i := by
  have hinv : PowerSeries.invOfUnit (1 - PowerSeries.X : (R⟦X⟧)⟦X⟧) 1 =
      PowerSeries.mk fun _ ↦ (1 : R⟦X⟧) := by
    simpa only [map_one, mul_one, one_pow] using invOfUnit_one_sub_X_mul_C (1 : R⟦X⟧)
  rw [hinv, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_one,
    ← mk_rowSum_riordan_eq_invOfUnit, PowerSeries.coeff_mk]

/-- Canonical finite matrix decomposition of `(rowPartialSum D.toMatrix).leadPrincipal m` over
any commutative ring (`main.tex:518-523, 576-616`). -/
theorem leadPrincipal_rowPartialSum_eq_zhongLowerBlock_add (D : RiordanArray R) (m : ℕ) :
    (rowPartialSum D.toMatrix).leadPrincipal m =
      zhongLowerBlock D m + Matrix.of fun i _ ↦ rowSum D.toMatrix i.1 := by
  ext i j
  have hgf := congrArg (fun S ↦ PowerSeries.coeff i.1 (PowerSeries.coeff j.1 S))
    (rowPartialSum_bivariateGF_decomp D)
  rw [coeff_coeff_bivariateGF, map_add, map_add, coeff_coeff_rowPartialSum_first_term,
    coeff_coeff_rowPartialSum_second_term] at hgf
  rw [Matrix.leadPrincipal_apply, Matrix.add_apply, zhongLowerBlock_apply, Matrix.of_apply, hgf]
  congr 1
  by_cases hi : 0 < (i : ℕ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    by_cases hj : (j : ℕ) < m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    · have hj_last : (j : ℕ) = m := by have := j.isLt; omega
      have hlt : i.1 - 1 < j.1 := by rw [hj_last]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        (zhongRiordanArray D).entry_eq_zero_of_lt hlt]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]

/-- Original Riordan array bivariate decomposition (`main.tex:620`):
`bivariateGF D.toMatrix = C (-D.g * D.f * invOfUnit (1 - D.f) 1) * (1 - Y) *
invOfUnit (1 - Y * C D.f) 1 + C (D.g * invOfUnit (1 - D.f) 1)`. -/
theorem riordan_bivariateGF_decomp (D : RiordanArray R) :
    bivariateGF D.toMatrix =
      PowerSeries.C (-D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1) *
          (1 - PowerSeries.X) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
        PowerSeries.C (D.g * PowerSeries.invOfUnit (1 - D.f) 1) := by
  have hmul : (1 - PowerSeries.X : (R⟦X⟧)⟦X⟧) *
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  calc
    bivariateGF D.toMatrix
      = (1 - PowerSeries.X) * bivariateGF (rowPartialSum D.toMatrix) :=
        (one_sub_y_mul_bivariateGF_rowPartialSum D.toMatrix).symm
    _ = PowerSeries.C (-D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1) *
          (1 - PowerSeries.X) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
          ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) *
            PowerSeries.C (D.g * PowerSeries.invOfUnit (1 - D.f) 1) := by
        rw [rowPartialSum_bivariateGF_decomp]; ring
    _ = PowerSeries.C (-D.g * D.f * PowerSeries.invOfUnit (1 - D.f) 1) *
          (1 - PowerSeries.X) *
          PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 +
        PowerSeries.C (D.g * PowerSeries.invOfUnit (1 - D.f) 1) := by rw [hmul, one_mul]

/-- First matrix in the canonical decomposition of `D.leadPrincipal m` (`main.tex:620-650`),
replacing column `0` with `(0, (zhongRiordanArray D).entry 0 0, ...)`. -/
noncomputable def riordanDiffBlock (D : RiordanArray R) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    if (j : ℕ) = 0 then
      if 0 < (i : ℕ) then (zhongRiordanArray D).entry (i.1 - 1) 0 else 0
    else D.entry i.1 j.1

/-- Unfolding formula for `riordanDiffBlock`. -/
theorem riordanDiffBlock_def (D : RiordanArray R) (m : ℕ) :
    riordanDiffBlock D m =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        if (j : ℕ) = 0 then
          if 0 < (i : ℕ) then (zhongRiordanArray D).entry (i.1 - 1) 0 else 0
        else D.entry i.1 j.1 := by rfl

/-- Entry evaluation for `riordanDiffBlock`. -/
@[simp, grind =]
theorem riordanDiffBlock_apply (D : RiordanArray R) (m : ℕ) (i j : Fin (m + 1)) :
    riordanDiffBlock D m i j =
      if (j : ℕ) = 0 then
        if 0 < (i : ℕ) then (zhongRiordanArray D).entry (i.1 - 1) 0 else 0
      else D.entry i.1 j.1 := by rfl

/-- Second matrix in the canonical decomposition of `D.leadPrincipal m` (`main.tex:620-650`),
placing `rowSum D.toMatrix` in column `0` and `0` in columns `j ≥ 1`. -/
noncomputable def riordanRowSumCol0 (D : RiordanArray R) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun (i j : Fin (m + 1)) ↦ if (j : ℕ) = 0 then rowSum D.toMatrix i.1 else 0

/-- Unfolding formula for `riordanRowSumCol0`. -/
theorem riordanRowSumCol0_def (D : RiordanArray R) (m : ℕ) :
    riordanRowSumCol0 D m =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        if (j : ℕ) = 0 then rowSum D.toMatrix i.1 else 0 := by rfl

/-- Entry evaluation for `riordanRowSumCol0`. -/
@[simp, grind =]
theorem riordanRowSumCol0_apply (D : RiordanArray R) (m : ℕ) (i j : Fin (m + 1)) :
    riordanRowSumCol0 D m i j = if (j : ℕ) = 0 then rowSum D.toMatrix i.1 else 0 := by rfl

/-- Finite canonical matrix decomposition of `D.leadPrincipal m` (`main.tex:620-650`). -/
theorem riordan_leadPrincipal_eq_decomp (D : RiordanArray R) (m : ℕ) :
    D.leadPrincipal m = riordanDiffBlock D m + riordanRowSumCol0 D m := by
  ext i j
  rw [RiordanArray.leadPrincipal_apply, Matrix.add_apply, riordanDiffBlock_apply,
    riordanRowSumCol0_apply]
  by_cases hj : (j : ℕ) = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    simp only [Fin.val_zero, ↓reduceIte]
    have h0 := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) R ↦ M i 0)
      (leadPrincipal_rowPartialSum_eq_zhongLowerBlock_add D m)
    rw [Matrix.leadPrincipal_apply, rowPartialSum_apply, Fin.val_zero, zero_add,
      Finset.sum_range_one, RiordanArray.toMatrix_apply, Matrix.add_apply, zhongLowerBlock_apply,
      Matrix.of_apply] at h0
    cases m with
    | zero =>
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi0
      simpa using h0
    | succ m' => simpa using h0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj), add_zero]

end CommRingDecomp

section FieldDecomp

variable {K : Type*} [Field K]

/-- Every superdiagonal entry of `rowPartialSumFinInv D m` is nonzero over a field `K`. -/
theorem rowPartialSumFinInv_superdiag_ne_zero (D : RiordanArray K) (m : ℕ) (i : Fin m) :
    rowPartialSumFinInv D m i.castSucc i.succ ≠ 0 := by
  rw [rowPartialSumFinInv_apply_lt D (by simp [Fin.val_castSucc]), rowPartialSumH_eq_sub,
    (D⁻¹).entry_eq_zero_of_lt (by simp [Fin.val_castSucc, Fin.val_succ]), zero_sub, neg_ne_zero]
  exact ((D⁻¹).isUnit_entry_diag (i.1 + 1)).ne_zero

/-- The finite inverse `rowPartialSumFinInv D m` is nonsingular (`det ≠ 0`) over a field `K`. -/
theorem det_rowPartialSumFinInv_ne_zero (D : RiordanArray K) (m : ℕ) :
    (rowPartialSumFinInv D m).det ≠ 0 := by
  have hmul := congrArg Matrix.det (finInv_mul_leadPrincipal_rowPartialSum D m)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact left_ne_zero_of_mul_eq_one hmul

/-- Identification of `zhongX (rowPartialSumFinInv D m)` (`main.tex:523`) for an arbitrary
(not necessarily normalized) Riordan array `D`:
`zhongX (rowPartialSumFinInv D m) i = (constantCoeff D.g)⁻¹ * rowSum D.toMatrix i.1`. -/
theorem zhongX_rowPartialSumFinInv (D : RiordanArray K) (m : ℕ) (i : Fin (m + 1)) :
    zhongX (rowPartialSumFinInv D m) i =
      (PowerSeries.constantCoeff D.g)⁻¹ * rowSum D.toMatrix i.1 := by
  let y : Fin (m + 1) → K := fun k ↦ (PowerSeries.constantCoeff D.g)⁻¹ * rowSum D.toMatrix k.1
  have hS_last : ∀ k : Fin (m + 1),
      (rowPartialSum D.toMatrix).leadPrincipal m k (Fin.last m) = rowSum D.toMatrix k.1 := by
    intro k
    rw [Matrix.leadPrincipal_apply, rowPartialSum_apply, Fin.val_last, rowSum_def]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.isLt)))
      fun r _ hr ↦ ?_
    simp only [Finset.mem_range, not_lt] at hr
    rw [RiordanArray.toMatrix_apply, D.entry_eq_zero_of_lt (Nat.lt_of_succ_le hr)]
  have hy0 : y 0 = 1 := by
    dsimp [y]
    rw [rowSum_def, Finset.sum_range_one, RiordanArray.toMatrix_apply, RiordanArray.entry_def,
      pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact inv_mul_cancel₀ D.isUnit_constantCoeff_g.ne_zero
  have hy_rec : ∀ r : Fin m,
      ∑ k : Fin (m + 1), rowPartialSumFinInv D m r.castSucc k * y k = 0 := fun r ↦ by
    have hmul := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) K ↦
      M r.castSucc (Fin.last m)) (finInv_mul_leadPrincipal_rowPartialSum D m)
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right_iff.mpr (by
      intro h; have := congrArg Fin.val h; simp [Fin.val_castSucc, Fin.val_last] at this; omega)]
      at hmul
    simp_rw [hS_last] at hmul
    dsimp [y]
    calc
      ∑ k : Fin (m + 1), rowPartialSumFinInv D m r.castSucc k *
          ((PowerSeries.constantCoeff D.g)⁻¹ * rowSum D.toMatrix k.1)
        = (PowerSeries.constantCoeff D.g)⁻¹ *
            ∑ k : Fin (m + 1), rowPartialSumFinInv D m r.castSucc k * rowSum D.toMatrix k.1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hmul, mul_zero]
  have heq : y = zhongX (rowPartialSumFinInv D m) :=
    eq_zhongX_of_mulVec_zero (isLowerHessenberg_rowPartialSumFinInv D m)
      (rowPartialSumFinInv_superdiag_ne_zero D m) hy0 hy_rec
  exact (congrFun heq i).symm

/-- Normalized corollary (`main.tex:523`): when `D.IsNormalized`,
`zhongX (rowPartialSumFinInv D m) i = rowSum D.toMatrix i.1`. -/
theorem zhongX_rowPartialSumFinInv_of_isNormalized {D : RiordanArray K} (hD : D.IsNormalized)
    (m : ℕ) (i : Fin (m + 1)) :
    zhongX (rowPartialSumFinInv D m) i = rowSum D.toMatrix i.1 := by
  rw [zhongX_rowPartialSumFinInv, (RiordanArray.isNormalized_iff).mp hD, inv_one, one_mul]

/-- Identification of `zhongBlockMatrix (rowPartialSumFinInv D m)` with `zhongLowerBlock D m`. -/
theorem zhongBlockMatrix_rowPartialSumFinInv (D : RiordanArray K) (m : ℕ) :
    zhongBlockMatrix (rowPartialSumFinInv D m) = zhongLowerBlock D m := by
  cases m with
  | zero =>
    ext i j
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi; simp
  | succ k =>
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [Fin.val_last]
      · rw [zhongBlockMatrix_succ_castSucc, inv_zhongSubmatrix_rowPartialSumFinInv_succ,
          RiordanArray.leadPrincipal_apply, zhongLowerBlock_apply]
        simp [Fin.val_succ, Fin.val_castSucc, j'.isLt]

/-- Identification of `zhongW (rowPartialSumFinInv D m)` (`main.tex:523`) for an arbitrary Riordan
array `D`: `zhongW (rowPartialSumFinInv D m) j = constantCoeff D.g`. -/
theorem zhongW_rowPartialSumFinInv (D : RiordanArray K) (m : ℕ) (j : Fin (m + 1)) :
    zhongW (rowPartialSumFinInv D m) j = PowerSeries.constantCoeff D.g := by
  have hinv_eq : (rowPartialSumFinInv D m)⁻¹ = (rowPartialSum D.toMatrix).leadPrincipal m :=
    Matrix.inv_eq_right_inv (finInv_mul_leadPrincipal_rowPartialSum D m)
  have hzhong := zhong_inv_eq_blockMatrix_add_rankOne (isLowerHessenberg_rowPartialSumFinInv D m)
    (rowPartialSumFinInv_superdiag_ne_zero D m) (det_rowPartialSumFinInv_ne_zero D m)
  have h0j := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) K ↦ M 0 j)
    (hinv_eq.symm.trans hzhong)
  rw [Matrix.add_apply, zhongBlockMatrix_zero_row, zero_add, zhongRankOne_apply, zhongX_zero,
    one_mul] at h0j
  have hS0j : (rowPartialSum D.toMatrix).leadPrincipal m 0 j = PowerSeries.constantCoeff D.g := by
    rw [Matrix.leadPrincipal_apply, rowPartialSum_apply, Fin.val_zero, Finset.sum_range_succ',
      RiordanArray.toMatrix_apply, RiordanArray.entry_def, pow_zero, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hrest : ∑ r ∈ Finset.range j.1, D.toMatrix 0 (r + 1) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ D.entry_eq_zero_of_lt (Nat.zero_lt_succ r)
    rw [hrest, zero_add]
  exact h0j.symm.trans hS0j

/-- Normalized corollary (`main.tex:523`): when `D.IsNormalized`,
`zhongW (rowPartialSumFinInv D m) j = 1`. -/
theorem zhongW_rowPartialSumFinInv_of_isNormalized {D : RiordanArray K} (hD : D.IsNormalized)
    (m : ℕ) (j : Fin (m + 1)) :
    zhongW (rowPartialSumFinInv D m) j = 1 := by
  rw [zhongW_rowPartialSumFinInv, (RiordanArray.isNormalized_iff).mp hD]

/-- Rank-one matrix `zhongRankOne (rowPartialSumFinInv D m)` has `(i, j)`-entry
`rowSum D.toMatrix i.1 * 1` (`= rowSum D.toMatrix i.1`, `main.tex:523, 576-616`). -/
theorem zhongRankOne_rowPartialSumFinInv (D : RiordanArray K) (m : ℕ) (i j : Fin (m + 1)) :
    zhongRankOne (rowPartialSumFinInv D m) i j = rowSum D.toMatrix i.1 := by
  rw [zhongRankOne_apply, zhongX_rowPartialSumFinInv, zhongW_rowPartialSumFinInv,
    mul_comm (PowerSeries.constantCoeff D.g)⁻¹ _, mul_assoc,
    inv_mul_cancel₀ D.isUnit_constantCoeff_g.ne_zero, mul_one]

/-- Zhong's matrix decomposition (`main.tex:523, 576-616`) of
`(rowPartialSum D.toMatrix).leadPrincipal m` over any field `K`. -/
theorem leadPrincipal_rowPartialSum_eq_zhongDecomp (D : RiordanArray K) (m : ℕ) :
    (rowPartialSum D.toMatrix).leadPrincipal m =
      zhongBlockMatrix (rowPartialSumFinInv D m) +
        zhongRankOne (rowPartialSumFinInv D m) := by
  have hinv := Matrix.inv_eq_right_inv (finInv_mul_leadPrincipal_rowPartialSum D m)
  exact hinv.symm.trans (zhong_inv_eq_blockMatrix_add_rankOne
    (isLowerHessenberg_rowPartialSumFinInv D m) (rowPartialSumFinInv_superdiag_ne_zero D m)
    (det_rowPartialSumFinInv_ne_zero D m))

end FieldDecomp

end CanonicalDecomposition

/-! ### 4. Concrete `6 × 6` Examples (`main.tex:524-651`) -/

section ConcreteExamples

private lemma barryEx_g_mul_poly :
    (1 - 2 * PowerSeries.X : ℤ⟦X⟧) * (barryExArray ℤ).g = 1 + PowerSeries.X := by
  rw [barryExArray_g, mul_left_comm,
    PowerSeries.mul_invOfUnit (1 - 2 * PowerSeries.X) 1 (by simp), mul_one]

private lemma barryEx_f_mul_poly :
    (1 - 3 * PowerSeries.X : ℤ⟦X⟧) * (barryExArray ℤ).f =
      PowerSeries.X * (1 - PowerSeries.X) := by
  have hmul :
      (1 - 3 * PowerSeries.X : ℤ⟦X⟧) *
          (PowerSeries.X * ((1 - PowerSeries.X) *
            PowerSeries.invOfUnit (1 - 3 * PowerSeries.X) 1)) =
        PowerSeries.X * (1 - PowerSeries.X) *
          ((1 - 3 * PowerSeries.X) * PowerSeries.invOfUnit (1 - 3 * PowerSeries.X) 1) := by ring
  rw [barryExArray_f, hmul,
    PowerSeries.mul_invOfUnit (1 - 3 * PowerSeries.X : ℤ⟦X⟧) 1 (by simp), mul_one]

private lemma coeff_barryEx_rowSum_recurrence (n : ℕ) :
    PowerSeries.coeff (n + 3)
        ((1 - 6 * PowerSeries.X + 9 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
          PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix)) = 0 := by
  have h1 := one_sub_f_mul_mk_rowSum_riordan (barryExArray ℤ)
  have hmul :
      ((1 - 3 * PowerSeries.X) * (1 - 2 * PowerSeries.X)) *
          ((1 - (barryExArray ℤ).f) * PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix)) =
        (1 - 3 * PowerSeries.X) * ((1 - 2 * PowerSeries.X) * (barryExArray ℤ).g) := by
    rw [h1]; ring
  have hpoly1 :
      (1 - 3 * PowerSeries.X : ℤ⟦X⟧) * (1 - (barryExArray ℤ).f) =
        1 - 4 * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [mul_sub, mul_one, barryEx_f_mul_poly]; ring
  have hlhs :
      ((1 - 3 * PowerSeries.X) * (1 - 2 * PowerSeries.X)) *
          ((1 - (barryExArray ℤ).f) * PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix)) =
        (1 - 6 * PowerSeries.X + 9 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
          PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix) := by
    calc
      ((1 - 3 * PowerSeries.X) * (1 - 2 * PowerSeries.X)) *
          ((1 - (barryExArray ℤ).f) * PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix))
        = ((1 - 3 * PowerSeries.X) * (1 - (barryExArray ℤ).f)) * (1 - 2 * PowerSeries.X) *
            PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix) := by ring
      _ = (1 - 6 * PowerSeries.X + 9 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
            PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix) := by rw [hpoly1]; ring
  have hrhs :
      (1 - 3 * PowerSeries.X : ℤ⟦X⟧) * ((1 - 2 * PowerSeries.X) * (barryExArray ℤ).g) =
        1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 := by
    rw [barryEx_g_mul_poly]; ring
  rw [hlhs, hrhs] at hmul
  have hcoeff := congrArg (PowerSeries.coeff (n + 3)) hmul
  simpa [PowerSeries.coeff_X, PowerSeries.coeff_X_pow] using hcoeff

/-- Section 4 Example (`main.tex:535-536`): the row sums of `barryExArray ℤ` begin
`1, 4, 12, 38, 128, 450, 1624`. -/
theorem rowSum_barryExArray_witness :
    rowSum (barryExArray ℤ).toMatrix 0 = 1 ∧
      rowSum (barryExArray ℤ).toMatrix 1 = 4 ∧
      rowSum (barryExArray ℤ).toMatrix 2 = 12 ∧
      rowSum (barryExArray ℤ).toMatrix 3 = 38 ∧
      rowSum (barryExArray ℤ).toMatrix 4 = 128 ∧
      rowSum (barryExArray ℤ).toMatrix 5 = 450 ∧
      rowSum (barryExArray ℤ).toMatrix 6 = 1624 := by
  have hS := (barryExArray_six_by_six_witness).2.2.1
  have hrow_eq : ∀ i : Fin 6,
      rowSum (barryExArray ℤ).toMatrix i.1 =
        (rowPartialSum (barryExArray ℤ).toMatrix).leadPrincipal 5 i (Fin.last 5) := fun i ↦ by
    rw [Matrix.leadPrincipal_apply, rowPartialSum_apply, Fin.val_last, rowSum_def]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega : i.1 ≤ 5)))
      fun r _ hr ↦ ?_
    simp only [Finset.mem_range, not_lt] at hr
    rw [RiordanArray.toMatrix_apply, (barryExArray ℤ).entry_eq_zero_of_lt (by omega)]
  have hr0 : rowSum (barryExArray ℤ).toMatrix 0 = 1 := by
    change rowSum (barryExArray ℤ).toMatrix (0 : Fin 6).1 = 1
    rw [hrow_eq 0, hS]; decide
  have hr1 : rowSum (barryExArray ℤ).toMatrix 1 = 4 := by
    change rowSum (barryExArray ℤ).toMatrix (1 : Fin 6).1 = 4
    rw [hrow_eq 1, hS]; decide
  have hr2 : rowSum (barryExArray ℤ).toMatrix 2 = 12 := by
    change rowSum (barryExArray ℤ).toMatrix (2 : Fin 6).1 = 12
    rw [hrow_eq 2, hS]; decide
  have hr3 : rowSum (barryExArray ℤ).toMatrix 3 = 38 := by
    change rowSum (barryExArray ℤ).toMatrix (3 : Fin 6).1 = 38
    rw [hrow_eq 3, hS]; decide
  have hr4 : rowSum (barryExArray ℤ).toMatrix 4 = 128 := by
    change rowSum (barryExArray ℤ).toMatrix (4 : Fin 6).1 = 128
    rw [hrow_eq 4, hS]; decide
  have hr5 : rowSum (barryExArray ℤ).toMatrix 5 = 450 := by
    change rowSum (barryExArray ℤ).toMatrix (5 : Fin 6).1 = 450
    rw [hrow_eq 5, hS]; decide
  have hr6 : rowSum (barryExArray ℤ).toMatrix 6 = 1624 := by
    have hrec := coeff_barryEx_rowSum_recurrence 3
    have hexp :
        (1 - 6 * PowerSeries.X + 9 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 : ℤ⟦X⟧) *
          PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix) =
        PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix) -
          PowerSeries.C 6 * (PowerSeries.X * PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix)) +
          PowerSeries.C 9 *
            (PowerSeries.X ^ 2 * PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix)) -
          PowerSeries.C 2 *
            (PowerSeries.X ^ 3 * PowerSeries.mk (rowSum (barryExArray ℤ).toMatrix)) := by
      simp only [map_ofNat]; ring
    rw [hexp] at hrec
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk] at hrec
    norm_num [hr3, hr4, hr5] at hrec
    linarith
  exact ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩

private lemma barryEx_entry_map_cast {S : Type*} [CommRing S] (φ : ℤ →+* S) (n k : ℕ) :
    φ ((barryExArray ℤ).entry n k) = (barryExArray S).entry n k := by
  have hinv_map : ∀ c : ℤ,
      PowerSeries.map φ (PowerSeries.invOfUnit (1 - PowerSeries.C c * PowerSeries.X) 1) =
        PowerSeries.invOfUnit (1 - PowerSeries.C (φ c) * PowerSeries.X) 1 := fun c ↦ by
    have hu : IsUnit (1 - PowerSeries.C (φ c) * PowerSeries.X : S⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    refine hu.mul_left_cancel ?_
    have h0 := congrArg (PowerSeries.map φ)
      (PowerSeries.mul_invOfUnit (1 - PowerSeries.C c * PowerSeries.X) 1 (by simp))
    rw [PowerSeries.mul_invOfUnit (1 - PowerSeries.C (φ c) * PowerSeries.X) 1 (by simp)]
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C] using h0
  have hg : PowerSeries.map φ (barryExArray ℤ).g = (barryExArray S).g := by
    rw [barryExArray_g, barryExArray_g, map_mul, map_add, map_one, PowerSeries.map_X,
      show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by simp only [map_ofNat],
      show (2 : S⟦X⟧) = PowerSeries.C (φ 2) by simp only [map_ofNat], hinv_map 2]
  have hf : PowerSeries.map φ (barryExArray ℤ).f = (barryExArray S).f := by
    rw [barryExArray_f, barryExArray_f, map_mul, map_mul, map_sub, map_one, PowerSeries.map_X,
      show (3 : ℤ⟦X⟧) = PowerSeries.C 3 by simp only [map_ofNat],
      show (3 : S⟦X⟧) = PowerSeries.C (φ 3) by simp only [map_ofNat], hinv_map 3]
  rw [RiordanArray.entry_def, RiordanArray.entry_def, ← PowerSeries.coeff_map (f := φ), map_mul,
    map_pow, hg, hf]

/-- Section 4 Example (`main.tex:558-574`): `5 × 5` submatrix `P₅` of `rowPartialSumFinInv
(barryExArray ℤ) 5` and its inverse `P₅⁻¹ = (zhongRiordanArray (barryExArray ℤ)).leadPrincipal 4`.
-/
theorem barryExArray_zhong_five_by_five_witness :
    let P₅ : Matrix (Fin 5) (Fin 5) ℤ :=
      !![-1, 0, 0, 0, 0;
         6, -1, 0, 0, 0;
         -22, 8, -1, 0, 0;
         60, -36, 10, -1, 0;
         -126, 114, -54, 12, -1]
    let Q₅ : Matrix (Fin 5) (Fin 5) ℤ :=
      !![-1, 0, 0, 0, 0;
         -6, -1, 0, 0, 0;
         -26, -8, -1, 0, 0;
         -104, -44, -10, -1, 0;
         -402, -210, -66, -12, -1]
    zhongSubmatrix (rowPartialSumFinInv (barryExArray ℤ) 5) = P₅ ∧
      (zhongSubmatrix (rowPartialSumFinInv (barryExArray ℤ) 5))⁻¹ = Q₅ ∧
      (zhongRiordanArray (barryExArray ℤ)).leadPrincipal 4 = Q₅ := by
  intro P₅ Q₅
  have hH := (barryExArray_six_by_six_witness).2.2.2.1
  have hP : zhongSubmatrix (rowPartialSumFinInv (barryExArray ℤ) 5) = P₅ := by
    ext i j; rw [zhongSubmatrix_apply, hH]; fin_cases i <;> fin_cases j <;> decide
  have hPQ : P₅ * Q₅ = 1 := by decide
  have hinv : (zhongSubmatrix (rowPartialSumFinInv (barryExArray ℤ) 5))⁻¹ = Q₅ := by
    rw [hP]; exact Matrix.inv_eq_right_inv hPQ
  exact ⟨hP, hinv, by rw [← inv_zhongSubmatrix_rowPartialSumFinInv_succ, hinv]⟩

/-- Section 4 Example (`main.tex:576-616`): concrete `6 × 6` Zhong decomposition of
`rowPartialSum (barryExArray ℤ).toMatrix` and `rowPartialSum (barryExArray ℚ).toMatrix`. -/
theorem barryExArray_rowPartialSum_zhong_decomp_witness :
    let S₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 1, 1, 1, 1, 1; 3, 4, 4, 4, 4, 4; 6, 11, 12, 12, 12, 12;
         12, 30, 37, 38, 38, 38; 24, 84, 118, 127, 128, 128; 48, 240, 384, 438, 449, 450]
    let B₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; -6, -1, 0, 0, 0, 0;
         -26, -8, -1, 0, 0, 0; -104, -44, -10, -1, 0, 0; -402, -210, -66, -12, -1, 0]
    let R₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 1, 1, 1, 1, 1; 4, 4, 4, 4, 4, 4; 12, 12, 12, 12, 12, 12;
         38, 38, 38, 38, 38, 38; 128, 128, 128, 128, 128, 128; 450, 450, 450, 450, 450, 450]
    let H := rowPartialSumFinInv (barryExArray ℚ) 5
    zhongLowerBlock (barryExArray ℤ) 5 = B₆ ∧
      (rowPartialSum (barryExArray ℤ).toMatrix).leadPrincipal 5 = B₆ + R₆ ∧
      S₆ = B₆ + R₆ ∧
      zhongX H = ![1, 4, 12, 38, 128, 450] ∧
      zhongW H = ![1, 1, 1, 1, 1, 1] ∧
      zhongBlockMatrix H = B₆.map (Int.castRingHom ℚ) ∧
      zhongRankOne H = R₆.map (Int.castRingHom ℚ) := by
  intro S₆ B₆ R₆ H
  have hQ := (barryExArray_zhong_five_by_five_witness).2.2
  have hS := (barryExArray_six_by_six_witness).2.2.1
  have hB : zhongLowerBlock (barryExArray ℤ) 5 = B₆ := by
    ext i j
    rw [zhongLowerBlock_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        lt_self_iff_false, ↓reduceIte]
      fin_cases j <;> decide
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [Nat.reduceAdd, Fin.val_succ, lt_add_iff_pos_left, Order.lt_add_one_iff,
          zero_le, ↓reduceIte, Fin.reduceLast, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
          lt_self_iff_false, Fin.isValue]
        fin_cases i' <;> decide
      · have hq := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ ↦ M i' j') hQ
        rw [RiordanArray.leadPrincipal_apply] at hq
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.zero_lt_succ, ↓reduceIte, j'.isLt,
          Nat.add_sub_cancel, hq]
        fin_cases i' <;> fin_cases j' <;> decide
  have hr := rowSum_barryExArray_witness
  have hsum_rows : (Matrix.of fun (i _ : Fin 6) ↦ rowSum (barryExArray ℤ).toMatrix i.1) = R₆ := by
    ext i j
    dsimp only [R₆]
    fin_cases i <;> fin_cases j <;>
      simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1]
  have hZ_decomp : (rowPartialSum (barryExArray ℤ).toMatrix).leadPrincipal 5 = B₆ + R₆ := by
    rw [leadPrincipal_rowPartialSum_eq_zhongLowerBlock_add, hB, hsum_rows]
  have hS_eq : S₆ = B₆ + R₆ := by decide
  have hS_Q :
      (rowPartialSum (barryExArray ℚ).toMatrix).leadPrincipal 5 =
        S₆.map (Int.castRingHom ℚ) := by
    dsimp only [S₆]; rw [← hS]
    ext i j
    simp only [Matrix.map_apply, Matrix.leadPrincipal_apply, rowPartialSum_apply,
      RiordanArray.toMatrix_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (barryEx_entry_map_cast (Int.castRingHom ℚ) i.1 r).symm
  have hnorm : (barryExArray ℚ).IsNormalized := by
    rw [RiordanArray.isNormalized_iff, barryExArray_g, map_mul,
      PowerSeries.constantCoeff_invOfUnit]
    simp
  have hrow_Q : ∀ n : ℕ,
      rowSum (barryExArray ℚ).toMatrix n =
        (Int.castRingHom ℚ) (rowSum (barryExArray ℤ).toMatrix n) := fun n ↦ by
    simp only [rowSum_def, RiordanArray.toMatrix_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (barryEx_entry_map_cast (Int.castRingHom ℚ) n r).symm
  have hX_Q : zhongX H = ![1, 4, 12, 38, 128, 450] := by
    ext i
    rw [zhongX_rowPartialSumFinInv_of_isNormalized hnorm, hrow_Q]
    fin_cases i <;> simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1]
  have hW_Q : zhongW H = ![1, 1, 1, 1, 1, 1] := by
    ext j; rw [zhongW_rowPartialSumFinInv_of_isNormalized hnorm]; fin_cases j <;> rfl
  have hR_Q : zhongRankOne H = R₆.map (Int.castRingHom ℚ) := by
    ext i j
    rw [zhongRankOne_rowPartialSumFinInv, hrow_Q, Matrix.map_apply, ← hsum_rows, Matrix.of_apply]
  have hB_Q : zhongBlockMatrix H = B₆.map (Int.castRingHom ℚ) := by
    have hsub := congrArg (· - zhongRankOne H)
      (leadPrincipal_rowPartialSum_eq_zhongDecomp (barryExArray ℚ) 5)
    rw [add_sub_cancel_right] at hsub
    rw [← hsub, hS_Q, hR_Q, hS_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, map_add,
      add_sub_cancel_right]
  exact ⟨hB, hZ_decomp, hS_eq, hX_Q, hW_Q, hB_Q, hR_Q⟩

/-- Section 4 Example (`main.tex:621-651`): concrete `6 × 6` canonical decomposition of
`barryExArray ℤ`. -/
theorem barryExArray_riordan_decomp_witness :
    let M₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 0, 0, 0, 0, 0; 3, 1, 0, 0, 0, 0; 6, 5, 1, 0, 0, 0;
         12, 18, 7, 1, 0, 0; 24, 60, 34, 9, 1, 0; 48, 192, 144, 54, 11, 1]
    let A₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![0, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0; -6, 5, 1, 0, 0, 0;
         -26, 18, 7, 1, 0, 0; -104, 60, 34, 9, 1, 0; -402, 192, 144, 54, 11, 1]
    let C₆ : Matrix (Fin 6) (Fin 6) ℤ :=
      !![1, 0, 0, 0, 0, 0; 4, 0, 0, 0, 0, 0; 12, 0, 0, 0, 0, 0;
         38, 0, 0, 0, 0, 0; 128, 0, 0, 0, 0, 0; 450, 0, 0, 0, 0, 0]
    (barryExArray ℤ).leadPrincipal 5 = M₆ ∧
      riordanDiffBlock (barryExArray ℤ) 5 = A₆ ∧
      riordanRowSumCol0 (barryExArray ℤ) 5 = C₆ ∧
      M₆ = A₆ + C₆ := by
  intro M₆ A₆ C₆
  have hM := (barryExArray_six_by_six_witness).1
  have hr := rowSum_barryExArray_witness
  have hC : riordanRowSumCol0 (barryExArray ℤ) 5 = C₆ := by
    ext i j
    rw [riordanRowSumCol0_apply]
    dsimp only [C₆]
    fin_cases i <;> fin_cases j <;>
      simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1]
  have hMC : M₆ = A₆ + C₆ := by decide
  have hA : riordanDiffBlock (barryExArray ℤ) 5 = A₆ := by
    have hdec := congrArg (· - riordanRowSumCol0 (barryExArray ℤ) 5)
      (riordan_leadPrincipal_eq_decomp (barryExArray ℤ) 5)
    rw [add_sub_cancel_right] at hdec
    dsimp only [M₆] at hMC
    rw [← hdec, hM, hC, hMC, add_sub_cancel_right]
  exact ⟨hM, hA, hC, hMC⟩

end ConcreteExamples

end Papers.arxiv_2108_13537
