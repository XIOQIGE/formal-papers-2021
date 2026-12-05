module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Papers.arxiv_2112_05995.Defs

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tensor Product Coordinates, Centralization Rank Bounds, and Empirical CDF Perturbation

This module establishes the multilinear coordinate bridge between `PiTensorProduct` and
`tensorVec`, the weighted Gram factorization and positive-semidefiniteness of
`tensorSampleMatrix`, the spectral-measure moment identity for `normalizedTrace`, the telescoping
centralization decomposition of `k`-fold tensor columns with its `n^{k-1}` and `k n^{k-1}` matrix
rank bounds, the sharp weighted Gram rank inequality of Bai--Silverstein, and the resulting `k / n`
uniform cumulative distribution function bound for centralizing `k`-fold tensor sample covariance
matrices under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.piTensorProduct_repr_tprod_eq_tensorVec`: coordinate identification
  between `(Basis.piTensorProduct ...).repr (PiTensorProduct.tprod ℂ v)` and `tensorVec v`.
* `Papers.arxiv_2112_05995.tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose`,
  `Papers.arxiv_2112_05995.posSemidef_tensorSampleMatrix_of_nonneg`,
  `Papers.arxiv_2112_05995.normalizedTrace_eq_integral_pow_spectralMeasure`: weighted Gram
  factorization, positive semidefiniteness, real trace powers, and spectral moment identity.
* `Papers.arxiv_2112_05995.centralizationTerm`,
  `Papers.arxiv_2112_05995.centralizationTermMatrix`,
  `Papers.arxiv_2112_05995.tensorVec_sub_centralized_eq_sum`,
  `Papers.arxiv_2112_05995.rank_centralizationTermMatrix_le`,
  `Papers.arxiv_2112_05995.rank_tensorColumnMatrix_sub_centralized_le`: telescoping hybrid
  tensor centralization identity and matrix rank bounds `n ^ (k - 1)` and `k * n ^ (k - 1)`.
* `Papers.arxiv_2112_05995.abs_spectralMeasure_weighted_gram_Iic_sub_le_rank_div_card`,
  `Papers.arxiv_2112_05995.centralization_spectralMeasure_cdf_diff_le`,
  `Papers.arxiv_2112_05995.centralization_spectralMeasure_cdf_sSup_le`: sharp rank perturbation
  inequality for weighted Gram matrices `X * T * Xᴴ` via common kernel compression interlacing,
  and the `k / n` empirical spectral distribution bound for tensor centralization.

## Source correspondence

* `LSD-1211.tex`, lines 71--75:
  `piTensorProduct_repr_tprod_apply_eq_tensorVec`, `piTensorProduct_repr_tprod_eq_tensorVec`,
  `tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose`, `tensorSampleMatrix_const_one`,
  `posSemidef_tensorSampleMatrix_of_nonneg`, `posSemidef_tensorSampleMatrix_const_one`,
  `im_trace_pow_tensorSampleMatrix`, `trace_pow_tensorSampleMatrix_eq_re`,
  `normalizedTrace_eq_integral_pow_spectralMeasure` (`arXiv:2112.05995`).
* `LSD-1211.tex`, lines 158--169 (Remark 2.1, and cited
  Bai--Silverstein [2010, Theorem A.44]): `centralizationTerm`,
  `tensorVec_sub_centralized_eq_sum`, `centralizationTermMatrix`,
  `tensorColumnMatrix_sub_centralized_eq_sum`, `rank_centralizationTermMatrix_le`,
  `rank_tensorColumnMatrix_sub_centralized_le`,
  `abs_spectralMeasure_weighted_gram_Iic_sub_le_rank_div_card`,
  `sSup_abs_spectralMeasure_weighted_gram_Iic_sub_le_rank_div_card`,
  `centralization_spectralMeasure_cdf_diff_le`, `centralization_spectralMeasure_cdf_sSup_le`
  (`arXiv:2112.05995`).

## Formalization Notes

See `README.md#formalization-notes` for documented statement discrepancies in
`LSD-1211.tex` (`arXiv:2112.05995`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_05995

open MeasureTheory ProbabilityTheory Matrix BigOperators Finset
open scoped ComplexOrder InnerProductSpace

/-! ### Multilinear `PiTensorProduct` coordinates and sample matrix properties -/

/-- Evaluating the coordinate representation of a pure `k`-fold tensor `tprod ℂ v` in the standard
product basis of `⨂[ℂ] _ : Fin k, (Fin n → ℂ)` at a multi-index `idx` yields `tensorVec v idx`. -/
theorem piTensorProduct_repr_tprod_apply_eq_tensorVec {n k : ℕ}
    (v : Fin k → Fin n → ℂ) (idx : Fin k → Fin n) :
    (Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℂ (Fin n))).repr
        (PiTensorProduct.tprod ℂ v) idx =
      tensorVec v idx := by
  simp [tensorVec_apply]

/-- As functions on multi-indices `Fin k → Fin n`, the coordinate representation of `tprod ℂ v` in
the standard `k`-fold tensor basis agrees with `tensorVec v`. -/
theorem piTensorProduct_repr_tprod_eq_tensorVec {n k : ℕ} (v : Fin k → Fin n → ℂ) :
    ⇑((Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℂ (Fin n))).repr
        (PiTensorProduct.tprod ℂ v)) =
      tensorVec v := by
  ext idx
  exact piTensorProduct_repr_tprod_apply_eq_tensorVec v idx

/-- Weighted Gram matrix factorization `M_{n,k,m} = Y * diag(τ_1, ..., τ_m) * Yᴴ` of
`tensorSampleMatrix` in terms of the `n^k × m` column matrix `tensorColumnMatrix y`. -/
theorem tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ) :
    tensorSampleMatrix y τ =
      tensorColumnMatrix y * Matrix.diagonal (fun α : Fin m ↦ (τ α.val : ℂ)) *
        (tensorColumnMatrix y)ᴴ := by
  ext idx₁ idx₂
  rw [tensorSampleMatrix_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, tensorColumnMatrix_apply,
    tensorColumnMatrix_apply]
  ring

/-- For unit weights `τ ≡ 1`, `tensorSampleMatrix` reduces to the unweighted Gram matrix `Y * Yᴴ`
of `tensorColumnMatrix y`. -/
theorem tensorSampleMatrix_const_one {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ) :
    tensorSampleMatrix y (fun _ ↦ 1) = tensorColumnMatrix y * (tensorColumnMatrix y)ᴴ := by
  rw [tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose]
  simp

/-- When the first `m` weights of `τ` are nonnegative, `tensorSampleMatrix y τ` is positive
semidefinite. -/
theorem posSemidef_tensorSampleMatrix_of_nonneg {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) {τ : ℕ → ℝ} (hτ : ∀ α : Fin m, 0 ≤ τ α.val) :
    (tensorSampleMatrix y τ).PosSemidef := by
  rw [tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose]
  have hd : (0 : Fin m → ℂ) ≤ fun α : Fin m ↦ (τ α.val : ℂ) := fun α ↦
    RCLike.ofReal_nonneg.mpr (hτ α)
  exact (Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same (tensorColumnMatrix y)

/-- For unit weights `τ ≡ 1`, `tensorSampleMatrix` is positive semidefinite. -/
theorem posSemidef_tensorSampleMatrix_const_one {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) :
    (tensorSampleMatrix y (fun _ ↦ 1)).PosSemidef :=
  posSemidef_tensorSampleMatrix_of_nonneg y (fun _ ↦ zero_le_one)

/-- Every natural power of `tensorSampleMatrix y τ` has real trace (zero imaginary part). -/
@[simp]
theorem im_trace_pow_tensorSampleMatrix {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ) (p : ℕ) :
    ((tensorSampleMatrix y τ) ^ p).trace.im = 0 := by
  have hH : ((tensorSampleMatrix y τ) ^ p).IsHermitian :=
    (isHermitian_tensorSampleMatrix y τ).pow p
  have hconj : star ((tensorSampleMatrix y τ) ^ p).trace =
      ((tensorSampleMatrix y τ) ^ p).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The complex trace of `(tensorSampleMatrix y τ) ^ p` equals the coercion of its real part. -/
theorem trace_pow_tensorSampleMatrix_eq_re {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ) (p : ℕ) :
    ((tensorSampleMatrix y τ) ^ p).trace =
      ((((tensorSampleMatrix y τ) ^ p).trace.re : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · simp

/-- For `n ≠ 0`, the normalized real trace `normalizedTrace M p` of any `n^k × n^k` Hermitian
matrix `M` equals the `p`-th moment of its empirical spectral measure. -/
theorem normalizedTrace_eq_integral_pow_spectralMeasure {n k : ℕ} [NeZero n]
    (M : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ) (hM : M.IsHermitian) (p : ℕ) :
    normalizedTrace M p = ∫ x, x ^ p ∂(M.spectralMeasure hM : Measure ℝ) := by
  rw [Matrix.integral_pow_spectralMeasure M hM p, normalizedTrace_def]
  have hcard : Fintype.card (Fin k → Fin n) = n ^ k := by
    simp
  rw [hcard, Nat.cast_pow]

/-! ### Telescoping centralization decomposition and matrix rank bounds -/

/-- The `l`-th hybrid tensor vector in the telescoping centralization identity, placing `y j` in
factors `j < l`, `μ l` in factor `l`, and `y j - μ j` in factors `l < j`. -/
def centralizationTerm {n k : ℕ} (y μ : Fin k → Fin n → ℂ) (l : Fin k) :
    (Fin k → Fin n) → ℂ :=
  tensorVec (fun j ↦ if j < l then y j else if j = l then μ j else fun i ↦ y j i - μ j i)

/-- Unapplied definitional unfolding of `centralizationTerm`. -/
theorem centralizationTerm_def {n k : ℕ} (y μ : Fin k → Fin n → ℂ) (l : Fin k) :
    centralizationTerm y μ l =
      tensorVec (fun j ↦
        if j < l then y j else if j = l then μ j else fun i ↦ y j i - μ j i) := by
  rfl

@[simp]
theorem centralizationTerm_apply {n k : ℕ} (y μ : Fin k → Fin n → ℂ) (l : Fin k)
    (idx : Fin k → Fin n) :
    centralizationTerm y μ l idx =
      ∏ j : Fin k,
        (if j < l then y j (idx j)
         else if j = l then μ j (idx j)
         else y j (idx j) - μ j (idx j)) := by
  simp only [centralizationTerm, tensorVec_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- Telescoping multilinear centralization identity decomposing the difference between a `k`-fold
tensor product `tensorVec y` and its factorwise centralized counterpart `tensorVec (y - μ)` into `k`
hybrid tensor terms. -/
theorem tensorVec_sub_centralized_eq_sum {n k : ℕ} (y μ : Fin k → Fin n → ℂ) :
    tensorVec y - tensorVec (fun j i ↦ y j i - μ j i) =
      ∑ l : Fin k, centralizationTerm y μ l := by
  ext idx
  simp only [Pi.sub_apply, Finset.sum_apply]
  let H : ℕ → ℂ := fun r ↦
    ∏ j : Fin k, (if j.val < r then y j (idx j) else y j (idx j) - μ j (idx j))
  have hHk : H k = tensorVec y idx := by
    simp only [H, tensorVec_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  have hH0 : H 0 = tensorVec (fun j i ↦ y j i - μ j i) idx := by
    simp [H, tensorVec_apply]
  have hstep : ∀ l : Fin k, H (l.val + 1) - H l.val = centralizationTerm y μ l idx := by
    intro l
    have h1 := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin k ↦ if j.val < l.val + 1 then y j (idx j) else y j (idx j) - μ j (idx j))
      (Finset.mem_univ l)).symm
    have h2 := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin k ↦ if j.val < l.val then y j (idx j) else y j (idx j) - μ j (idx j))
      (Finset.mem_univ l)).symm
    have h3 := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin k ↦
        if j < l then y j (idx j) else if j = l then μ j (idx j) else y j (idx j) - μ j (idx j))
      (Finset.mem_univ l)).symm
    have hrest1 :
        (∏ j ∈ Finset.univ.erase l,
          (if j.val < l.val + 1 then y j (idx j) else y j (idx j) - μ j (idx j))) =
        ∏ j ∈ Finset.univ.erase l,
          (if j < l then y j (idx j) else y j (idx j) - μ j (idx j)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ l.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
      have hlt_iff : (j.val < l.val + 1) ↔ (j < l) := by
        rw [Fin.lt_def]
        omega
      simp only [hlt_iff]
    have hrest3 :
        (∏ j ∈ Finset.univ.erase l,
          (if j < l then y j (idx j)
           else if j = l then μ j (idx j)
           else y j (idx j) - μ j (idx j))) =
        ∏ j ∈ Finset.univ.erase l,
          (if j < l then y j (idx j) else y j (idx j) - μ j (idx j)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ l := Finset.ne_of_mem_erase hj
      simp [hne]
    dsimp only [H]
    rw [centralizationTerm_apply, h1, h2, h3, hrest1, hrest3]
    have hlt_succ : l.val < l.val + 1 := Nat.lt_succ_self l.val
    have hnlt : ¬ (l.val < l.val) := Nat.lt_irrefl l.val
    have hnlt_fin : ¬ (l < l) := lt_irrefl l
    simp only [hlt_succ, hnlt, hnlt_fin, ↓reduceIte, Fin.lt_def]
    ring
  rw [← hHk, ← hH0, ← Finset.sum_range_sub H k, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun l _ ↦ hstep l

/-- The `n^k × m` matrix whose `α`-th column is the `l`-th hybrid tensor vector
`centralizationTerm (y α) μ l`. -/
def centralizationTermMatrix {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ)
    (μ : Fin k → Fin n → ℂ) (l : Fin k) : Matrix (Fin k → Fin n) (Fin m) ℂ :=
  Matrix.of fun idx α ↦ centralizationTerm (y α) μ l idx

/-- Unapplied definitional unfolding of `centralizationTermMatrix`. -/
theorem centralizationTermMatrix_def {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ)
    (μ : Fin k → Fin n → ℂ) (l : Fin k) :
    centralizationTermMatrix y μ l =
      Matrix.of fun idx α ↦ centralizationTerm (y α) μ l idx := by
  rfl

@[simp]
theorem centralizationTermMatrix_apply {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ)
    (μ : Fin k → Fin n → ℂ) (l : Fin k) (idx : Fin k → Fin n) (α : Fin m) :
    centralizationTermMatrix y μ l idx α = centralizationTerm (y α) μ l idx := by
  rfl

/-- Matrix-column form of the telescoping tensor centralization identity. -/
theorem tensorColumnMatrix_sub_centralized_eq_sum {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) (μ : Fin k → Fin n → ℂ) :
    tensorColumnMatrix y - tensorColumnMatrix (fun α j i ↦ y α j i - μ j i) =
      ∑ l : Fin k, centralizationTermMatrix y μ l := by
  ext idx α
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [tensorColumnMatrix_def, Matrix.of_apply, centralizationTermMatrix_apply]
  simpa only [Pi.sub_apply, Finset.sum_apply] using
    congr_fun (tensorVec_sub_centralized_eq_sum (y α) μ) idx

/-- Each hybrid column matrix `centralizationTermMatrix y μ l` has rank at most `n ^ (k - 1)`,
because its `l`-th tensor factor is fixed to the deterministic vector `μ l` independent of the
sample column index `α`. -/
theorem rank_centralizationTermMatrix_le {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) (μ : Fin k → Fin n → ℂ) (l : Fin k) :
    (centralizationTermMatrix y μ l).rank ≤ n ^ (k - 1) := by
  let P : Matrix (Fin k → Fin n) ({j : Fin k // j ≠ l} → Fin n) ℂ :=
    Matrix.of fun idx subIdx ↦
      if (fun j : {j : Fin k // j ≠ l} ↦ idx j.1) = subIdx then μ l (idx l) else 0
  let Q : Matrix ({j : Fin k // j ≠ l} → Fin n) (Fin m) ℂ :=
    Matrix.of fun subIdx α ↦
      ∏ j : {j : Fin k // j ≠ l},
        (if j.1 < l then y α j.1 (subIdx j) else y α j.1 (subIdx j) - μ j.1 (subIdx j))
  have hfac : centralizationTermMatrix y μ l = P * Q := by
    ext idx α
    rw [centralizationTermMatrix_apply, centralizationTerm_apply, Matrix.mul_apply]
    simp only [P, Q, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hnlt : ¬ (l < l) := lt_irrefl l
    simp only [hnlt, ↓reduceIte]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase l) (p := fun j : Fin k ↦ j ≠ l) (fun j ↦ by simp)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [j.2]
  have hcard : Fintype.card ({j : Fin k // j ≠ l} → Fin n) = n ^ (k - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hsub : Fintype.card {j : Fin k // j ≠ l} = Fintype.card (Fin k) - 1 := by
      simp [Fintype.card_subtype_compl (fun j : Fin k ↦ j = l)]
    simp [hsub]
  rw [hfac]
  exact (Matrix.rank_mul_le_left P Q).trans ((Matrix.rank_le_card_width P).trans hcard.le)

private theorem rank_sum_le {ι row col : Type*} [Fintype col]
    (s : Finset ι) (A : ι → Matrix row col ℂ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The difference between the `n^k × m` tensor column matrix and its factorwise centralized
counterpart has rank at most `k * n ^ (k - 1)`. -/
theorem rank_tensorColumnMatrix_sub_centralized_le {n k m : ℕ}
    (y : Fin m → Fin k → Fin n → ℂ) (μ : Fin k → Fin n → ℂ) :
    (tensorColumnMatrix y - tensorColumnMatrix (fun α j i ↦ y α j i - μ j i)).rank ≤
      k * n ^ (k - 1) := by
  rw [tensorColumnMatrix_sub_centralized_eq_sum]
  calc (∑ l : Fin k, centralizationTermMatrix y μ l).rank
      ≤ ∑ l : Fin k, (centralizationTermMatrix y μ l).rank := rank_sum_le _ _
    _ ≤ ∑ _l : Fin k, n ^ (k - 1) :=
        Finset.sum_le_sum fun l _ ↦ rank_centralizationTermMatrix_le y μ l
    _ = k * n ^ (k - 1) := by simp

/-! ### Sharp weighted Gram rank inequality and empirical CDF centralization bound -/

private theorem card_eigenvalues₀_eq_card_eigenvaluesInc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    #{i : Fin (Fintype.card ι) | hA.eigenvalues₀ i ≤ t} =
      #{i : Fin (Fintype.card ι) | hA.eigenvaluesInc i ≤ t} := by
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
    (fun _ _ _ _ hEq ↦ Fin.rev_injective hEq) (fun i hi ↦ ⟨i.rev, ?_, Fin.rev_rev i⟩)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _,
      by simpa only [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] using hi.2⟩
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by simpa only [IsHermitian.eigenvaluesInc_def] using hi.2⟩

private theorem card_eigenvaluesInc_le_of_interlaces {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {C : Matrix m m ℂ} {A : Matrix n n ℂ}
    {hC : C.IsHermitian} {hA : A.IsHermitian} (h : Matrix.Interlaces hC hA) (t : ℝ) :
    #{j : Fin (Fintype.card m) | hC.eigenvaluesInc j ≤ t} ≤
      #{i : Fin (Fintype.card n) | hA.eigenvaluesInc i ≤ t} := by
  refine Finset.card_le_card_of_injOn (Fin.castLE h.card_le) (fun j hj ↦ ?_)
    (fun _ _ _ _ hEq ↦ Fin.castLE_injective h.card_le hEq)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact (h.le_eigenvaluesInc j).trans hj

private theorem card_eigenvaluesInc_le_add_sub_of_interlaces {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {C : Matrix m m ℂ} {A : Matrix n n ℂ}
    {hC : C.IsHermitian} {hA : A.IsHermitian} (h : Matrix.Interlaces hC hA) (t : ℝ) :
    #{i : Fin (Fintype.card n) | hA.eigenvaluesInc i ≤ t} ≤
      #{j : Fin (Fintype.card m) | hC.eigenvaluesInc j ≤ t} +
        (Fintype.card n - Fintype.card m) := by
  have hcard_le := h.card_le
  calc #{i : Fin (Fintype.card n) | hA.eigenvaluesInc i ≤ t}
      = #(({i : Fin (Fintype.card n) | hA.eigenvaluesInc i ≤ t} : Finset _).image Fin.val) :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ #((({j : Fin (Fintype.card m) | hC.eigenvaluesInc j ≤ t} : Finset _).image
            fun j : Fin (Fintype.card m) ↦ j.val + (Fintype.card n - Fintype.card m)) ∪
          Finset.range (Fintype.card n - Fintype.card m)) := by
        refine Finset.card_le_card fun x hx ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter_univ] at hi
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_range]
        by_cases hlt : i.val < Fintype.card n - Fintype.card m
        · exact Or.inr hlt
        · have hj_lt : i.val - (Fintype.card n - Fintype.card m) < Fintype.card m := by
            have := i.2; omega
          refine Or.inl ⟨⟨i.val - (Fintype.card n - Fintype.card m), hj_lt⟩, ?_,
            by dsimp only; omega⟩
          rw [Finset.mem_filter_univ]
          have hle := h.eigenvaluesInc_le ⟨i.val - (Fintype.card n - Fintype.card m), hj_lt⟩
          refine hle.trans ?_
          have hidx : (⟨(i.val - (Fintype.card n - Fintype.card m)) +
              (Fintype.card n - Fintype.card m), by omega⟩ : Fin (Fintype.card n)) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx]
    _ ≤ #{j : Fin (Fintype.card m) | hC.eigenvaluesInc j ≤ t} +
          (Fintype.card n - Fintype.card m) := by
        refine (Finset.card_union_le _ _).trans ?_
        have hinj : Function.Injective (fun j : Fin (Fintype.card m) ↦
            j.val + (Fintype.card n - Fintype.card m)) :=
          fun j₁ j₂ hEq ↦ Fin.ext (Nat.add_right_cancel hEq)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

private theorem common_compression_interlaces_weighted_gram
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X Y : Matrix ι κ ℂ) (T : Matrix κ κ ℂ)
    (hX : (X * T * Xᴴ).IsHermitian) (hY : (Y * T * Yᴴ).IsHermitian) :
    ∃ (d : ℕ) (C : Matrix (Fin d) (Fin d) ℂ) (hC : C.IsHermitian),
      Fintype.card ι - d = (X - Y).rank ∧
        Matrix.Interlaces hC hX ∧ Matrix.Interlaces hC hY := by
  let D : Matrix κ ι ℂ := (X - Y)ᴴ
  let f : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ := Matrix.toEuclideanLin D
  let V : Submodule ℂ (EuclideanSpace ℂ ι) := LinearMap.ker f
  have hdim : Fintype.card ι - Module.finrank ℂ V = (X - Y).rank := by
    have hrn : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ V =
        Module.finrank ℂ (EuclideanSpace ℂ ι) := LinearMap.finrank_range_add_finrank_ker f
    rw [finrank_euclideanSpace, ← Matrix.rank_eq_finrank_range_toEuclideanLin D,
      Matrix.rank_conjTranspose (X - Y)] at hrn
    omega
  let b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  let ι_V : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let U : Matrix ι (Fin (Module.finrank ℂ V)) ℂ := Matrix.toEuclideanLin.symm ι_V.toLinearMap
  have hU_lin : Matrix.toEuclideanLin U = ι_V.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hU : Uᴴ * U = 1 := by
    apply Matrix.toEuclideanLin.injective
    ext1 x
    apply ext_inner_right ℂ
    intro y
    have hmul : (Uᴴ * U).toEuclideanLin = Uᴴ.toEuclideanLin ∘ₗ U.toEuclideanLin := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hone : (1 : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ).toEuclideanLin
        = LinearMap.id := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hmul, hone, LinearMap.comp_apply, LinearMap.id_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hU_lin]
    exact ι_V.inner_map_map x y
  have hDU : D * U = 0 := by
    apply Matrix.toEuclideanLin.injective
    ext1 x
    have hmul : (D * U).toEuclideanLin = f ∘ₗ U.toEuclideanLin := by
      simp [f, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [map_zero, LinearMap.zero_apply, hmul, LinearMap.comp_apply, hU_lin]
    have hmem : ι_V x ∈ V := (b.repr.symm x).2
    exact LinearMap.mem_ker.mp hmem
  have hXHU : Xᴴ * U = Yᴴ * U := by
    have hsub : (Xᴴ - Yᴴ) * U = 0 := by
      simpa only [D, Matrix.conjTranspose_sub] using hDU
    rw [Matrix.sub_mul] at hsub
    exact sub_eq_zero.mp hsub
  have hCU : Uᴴ * (X * T * Xᴴ) * U = Uᴴ * (Y * T * Yᴴ) * U := by
    calc Uᴴ * (X * T * Xᴴ) * U
        = (Xᴴ * U)ᴴ * T * (Xᴴ * U) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (Yᴴ * U)ᴴ * T * (Yᴴ * U) := by rw [hXHU]
      _ = Uᴴ * (Y * T * Yᴴ) * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
  refine ⟨Module.finrank ℂ V, Uᴴ * (X * T * Xᴴ) * U,
    Matrix.isHermitian_conjTranspose_mul_mul U hX, hdim,
    Matrix.Interlaces.conjTranspose_mul_mul hX hU, ?_⟩
  have hinterY : Matrix.Interlaces (Matrix.isHermitian_conjTranspose_mul_mul U hY) hY :=
    Matrix.Interlaces.conjTranspose_mul_mul hY hU
  convert hinterY using 1

/-- **Weighted Gram rank perturbation inequality**: for any complex matrices `X, Y : Matrix ι κ ℂ`
and any matrix `T : Matrix κ κ ℂ` such that `X * T * Xᴴ` and `Y * T * Yᴴ` are Hermitian, the
cumulative distribution functions of their empirical spectral measures differ at every `t : ℝ` by
at most `rank (X - Y) / card ι`. -/
theorem abs_spectralMeasure_weighted_gram_Iic_sub_le_rank_div_card
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    (X Y : Matrix ι κ ℂ) (T : Matrix κ κ ℂ)
    (hX : (X * T * Xᴴ).IsHermitian) (hY : (Y * T * Yᴴ).IsHermitian) (t : ℝ) :
    |((X * T * Xᴴ).spectralMeasure hX : Measure ℝ).real (Set.Iic t) -
        ((Y * T * Yᴴ).spectralMeasure hY : Measure ℝ).real (Set.Iic t)| ≤
      ((X - Y).rank : ℝ) / Fintype.card ι := by
  obtain ⟨d, C, hC, hdim, hCX, hCY⟩ :=
    common_compression_interlaces_weighted_gram X Y T hX hY
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [hX.spectralMeasure_real_Iic, hY.spectralMeasure_real_Iic, ← sub_div, abs_div,
    abs_of_pos hpos]
  gcongr
  rw [card_eigenvalues₀_eq_card_eigenvaluesInc hX t,
    card_eigenvalues₀_eq_card_eigenvaluesInc hY t]
  have hX_lo := card_eigenvaluesInc_le_of_interlaces hCX t
  have hX_hi := card_eigenvaluesInc_le_add_sub_of_interlaces hCX t
  have hY_lo := card_eigenvaluesInc_le_of_interlaces hCY t
  have hY_hi := card_eigenvaluesInc_le_add_sub_of_interlaces hCY t
  have hr : Fintype.card ι - Fintype.card (Fin d) = (X - Y).rank := by
    rw [Fintype.card_fin]
    exact hdim
  rw [hr] at hX_hi hY_hi
  have hX_lo_r : (#{j : Fin (Fintype.card (Fin d)) | hC.eigenvaluesInc j ≤ t} : ℝ) ≤
      (#{i : Fin (Fintype.card ι) | hX.eigenvaluesInc i ≤ t} : ℝ) := by exact_mod_cast hX_lo
  have hX_hi_r : (#{i : Fin (Fintype.card ι) | hX.eigenvaluesInc i ≤ t} : ℝ) ≤
      (#{j : Fin (Fintype.card (Fin d)) | hC.eigenvaluesInc j ≤ t} : ℝ) + (X - Y).rank := by
    exact_mod_cast hX_hi
  have hY_lo_r : (#{j : Fin (Fintype.card (Fin d)) | hC.eigenvaluesInc j ≤ t} : ℝ) ≤
      (#{i : Fin (Fintype.card ι) | hY.eigenvaluesInc i ≤ t} : ℝ) := by exact_mod_cast hY_lo
  have hY_hi_r : (#{i : Fin (Fintype.card ι) | hY.eigenvaluesInc i ≤ t} : ℝ) ≤
      (#{j : Fin (Fintype.card (Fin d)) | hC.eigenvaluesInc j ≤ t} : ℝ) + (X - Y).rank := by
    exact_mod_cast hY_hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform supremum form of the weighted Gram rank perturbation inequality for Hermitian `T`: the
supremum over `t : ℝ` of the empirical spectral distribution difference between `X * T * Xᴴ` and
`Y * T * Yᴴ` is at most `rank (X - Y) / card ι`. -/
theorem sSup_abs_spectralMeasure_weighted_gram_Iic_sub_le_rank_div_card
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    (X Y : Matrix ι κ ℂ) {T : Matrix κ κ ℂ} (hT : T.IsHermitian) :
    sSup (Set.range fun t : ℝ ↦
      |((X * T * Xᴴ).spectralMeasure
            (Matrix.isHermitian_mul_mul_conjTranspose X hT) : Measure ℝ).real (Set.Iic t) -
          ((Y * T * Yᴴ).spectralMeasure
            (Matrix.isHermitian_mul_mul_conjTranspose Y hT) : Measure ℝ).real (Set.Iic t)|) ≤
      ((X - Y).rank : ℝ) / Fintype.card ι := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact abs_spectralMeasure_weighted_gram_Iic_sub_le_rank_div_card X Y T
    (Matrix.isHermitian_mul_mul_conjTranspose X hT)
    (Matrix.isHermitian_mul_mul_conjTranspose Y hT) t

/-- Pointwise empirical cumulative distribution function bound for centralizing `k`-fold tensor
sample covariance matrices: replacing each base factor `y α j` by `y α j - μ j` shifts the
empirical spectral distribution function of `tensorSampleMatrix` at every threshold `t : ℝ` by at
most `k / n`. -/
theorem centralization_spectralMeasure_cdf_diff_le {n k m : ℕ} [NeZero n] (hk : 1 ≤ k)
    (y : Fin m → Fin k → Fin n → ℂ) (μ : Fin k → Fin n → ℂ) (τ : ℕ → ℝ) (t : ℝ) :
    |((tensorSampleMatrix y τ).spectralMeasure
          (isHermitian_tensorSampleMatrix y τ) : Measure ℝ).real (Set.Iic t) -
        ((tensorSampleMatrix (fun α j i ↦ y α j i - μ j i) τ).spectralMeasure
          (isHermitian_tensorSampleMatrix _ τ) : Measure ℝ).real (Set.Iic t)| ≤
      (k : ℝ) / (n : ℝ) := by
  let yCent : Fin m → Fin k → Fin n → ℂ := fun α j i ↦ y α j i - μ j i
  let X : Matrix (Fin k → Fin n) (Fin m) ℂ := tensorColumnMatrix y
  let Y : Matrix (Fin k → Fin n) (Fin m) ℂ := tensorColumnMatrix yCent
  let T : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun α : Fin m ↦ (τ α.val : ℂ))
  have hT : T.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun α ↦ Complex.conj_ofReal (τ α.val)
  have hX_eq : tensorSampleMatrix y τ = X * T * Xᴴ :=
    tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose y τ
  have hY_eq : tensorSampleMatrix yCent τ = Y * T * Yᴴ :=
    tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose yCent τ
  have hspecX :
      (tensorSampleMatrix y τ).spectralMeasure (isHermitian_tensorSampleMatrix y τ) =
        (X * T * Xᴴ).spectralMeasure (Matrix.isHermitian_mul_mul_conjTranspose X hT) :=
    Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hX_eq)
  have hspecY :
      (tensorSampleMatrix yCent τ).spectralMeasure (isHermitian_tensorSampleMatrix yCent τ) =
        (Y * T * Yᴴ).spectralMeasure (Matrix.isHermitian_mul_mul_conjTranspose Y hT) :=
    Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hY_eq)
  rw [hspecX, hspecY]
  refine (abs_spectralMeasure_weighted_gram_Iic_sub_le_rank_div_card X Y T _ _ t).trans ?_
  have hcard : Fintype.card (Fin k → Fin n) = n ^ k := by simp
  have hrank : (X - Y).rank ≤ k * n ^ (k - 1) :=
    rank_tensorColumnMatrix_sub_centralized_le y μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hn_ne
  have hk_pow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  calc ((X - Y).rank : ℝ) / (Fintype.card (Fin k → Fin n) : ℝ)
      ≤ ((k * n ^ (k - 1) : ℕ) : ℝ) / ((n ^ k : ℕ) : ℝ) := by
        rw [hcard]
        gcongr
    _ = ((k : ℝ) * (n : ℝ) ^ (k - 1)) / ((n : ℝ) ^ (k - 1) * (n : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hk_pow]
    _ = (k : ℝ) / (n : ℝ) := by
        rw [mul_comm (k : ℝ), mul_div_mul_left _ _ hpow_ne]

/-- Supremum norm bound for the empirical cumulative distribution function difference in the
factorwise centralization of `tensorSampleMatrix`: the supremum over `t : ℝ` does not exceed
`k / n`. -/
theorem centralization_spectralMeasure_cdf_sSup_le {n k m : ℕ} [NeZero n] (hk : 1 ≤ k)
    (y : Fin m → Fin k → Fin n → ℂ) (μ : Fin k → Fin n → ℂ) (τ : ℕ → ℝ) :
    sSup (Set.range fun t : ℝ ↦
      |((tensorSampleMatrix y τ).spectralMeasure
            (isHermitian_tensorSampleMatrix y τ) : Measure ℝ).real (Set.Iic t) -
          ((tensorSampleMatrix (fun α j i ↦ y α j i - μ j i) τ).spectralMeasure
            (isHermitian_tensorSampleMatrix _ τ) : Measure ℝ).real (Set.Iic t)|) ≤
      (k : ℝ) / (n : ℝ) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact centralization_spectralMeasure_cdf_diff_le hk y μ τ t

end Papers.arxiv_2112_05995

end
