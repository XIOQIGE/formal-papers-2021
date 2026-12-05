module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11708.FSDA
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import PaperLib.Probability.Queueing.HypoexponentialRate

import Mathlib.Tactic.Abel

/-!
# Partial Truncation and Compression (PTC) for Deflated FSDA Factors and Kernels

Formalization of Section 4 (`HrGH.tex`, lines 790--964) in `namespace Papers.arxiv_2107_11708`:
operator-norm helpers for block matrices and telescoping bounds, three-part / two-part deflated
factor structures (`DeflatedFactors`, `AsymDeflatedFactors`) with assembly and reconstruction APIs,
partial truncation and compression (PTC) of the exponentially growing middle blocks via
rank-revealing column-pivoted QR (`Matrix.exists_thin_cpqr_factorization` from `PaperLib`),
exact zero-error reconstruction and symmetry preservation, and general `O(τ_g + τ_h)` operator-norm
truncation error bounds. Next-step `(k + 1)` deflation preservation, drop-threshold monitoring, and
non-degenerate `Fin 4` rank-deficient witnesses are formalized in
`Papers/arxiv_2107_11708/PTCNext.lean`.

## Main declarations

* `AsymDeflatedFactors`, `DeflatedFactors`: three-part (`G`, `H`) and two-part (`A`) deflated
  FSDA factor-kernel bundles with asymmetric (`m2G`, `m2H`) or equal (`m2`) middle widths,
  assembly maps (`toLGd`, `toLHd`, `toL1Ad`, `toL2Ad`), reconstruction maps (`reconstructG`,
  `reconstructH`, `reconstructA`), and `toBandedLRState`.
* `ptcLGdt`, `ptcLHdt`, `ptcL1Adt`, `ptcL2Adt`, `ptcUGHat`, `ptcUHHat`, `ptcUA1Hat`, `ptcUA2Hat`,
  `ptcKGdt`, `ptcKHdt`, `ptcKAdt`, `ptcToAsym`: PTC compressed factors and kernels.
* `ptc_exact_reconstruction`, `ptcKGdt_isSymm`, `ptcKHdt_isSymm`, `ptc_exists_exact_cpqr`:
  exact PTC reconstruction, kernel symmetry preservation, and canonical zero-error CPQR compression.
* `ptcG_l1OpNorm_error_le`, `ptcH_l1OpNorm_error_le`, `ptcA_l1OpNorm_error_le`,
  `ptcG_l1OpNorm_error_le_of_tol`, `ptcH_l1OpNorm_error_le_of_tol`,
  `ptcA_l1OpNorm_error_le_of_tol`, `ptc_qr_l1OpNorm_error_le_of_tol`: general `O(τ_g + τ_h)`
  operator-norm truncation error bounds across asymmetric middle widths `(m2G, m2H)`.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 4:
* Lines 802--863, 888--902: `DeflatedFactors`, `AsymDeflatedFactors`.
* Eq. (23)--Eq. (25) (lines 864--910): `ptcLGdt`, `ptcLHdt`, `ptcL1Adt`,
  `ptcL2Adt`, `ptc_exists_exact_cpqr`.
* Eq. (27) (lines 948--964): `ptcUGHat`, `ptcUHHat`, `ptcUA1Hat`, `ptcUA2Hat`, `ptcKGdt`,
  `ptcKHdt`, `ptcKAdt`, `ptc_exact_reconstruction`.

## Formalization Notes

* In `HrGH.tex` line 961 (Eq. (27)), $K^{Adt}_k$ is printed as
  $\widehat{U}^A_{1,k} K^{Hd}_k (\widehat{U}^A_{2,k})^\top \in \mathbb{R}^{m^g_k \times m^h_k}$;
  this module uses the dimensionally conformable kernel $K^{Ad}_k$ (`df.kAd`), yielding
  `ptcKAdt` of size `(rg + ma) × (rh + ma)`.
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. Operator-Norm Helpers for Block Matrices and Telescoping Bounds -/

section OpNormHelpers

private theorem isSymm_cong {r c : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm)
    (L : Matrix (Fin c) (Fin r) ℝ) : (L * M * Lᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

private theorem l1OpNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).l1OpNorm ≤ A.l1OpNorm + B.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum]
  norm_cast
  refine Finset.sup_le fun j _ ↦ ?_
  calc ∑ i : Fin m, ‖(A + B) i j‖₊
      ≤ ∑ i : Fin m, (‖A i j‖₊ + ‖B i j‖₊) :=
        Finset.sum_le_sum fun i _ ↦ nnNorm_add_le (A i j) (B i j)
    _ = (∑ i : Fin m, ‖A i j‖₊) + ∑ i : Fin m, ‖B i j‖₊ := Finset.sum_add_distrib
    _ ≤ (Finset.univ.sup fun c : Fin n ↦ ∑ i : Fin m, ‖A i c‖₊) +
          (Finset.univ.sup fun c : Fin n ↦ ∑ i : Fin m, ‖B i c‖₊) :=
        add_le_add
          (Finset.le_sup (f := fun c : Fin n ↦ ∑ i : Fin m, ‖A i c‖₊) (Finset.mem_univ j))
          (Finset.le_sup (f := fun c : Fin n ↦ ∑ i : Fin m, ‖B i c‖₊) (Finset.mem_univ j))

private theorem l1OpNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (-A).l1OpNorm = A.l1OpNorm := by
  simp only [Matrix.l1OpNorm_eq_sup_sum, Matrix.neg_apply, nnNorm_neg]

private theorem l1OpNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).l1OpNorm ≤ A.l1OpNorm + B.l1OpNorm := by
  rw [sub_eq_add_neg]
  exact (l1OpNorm_add_le A (-B)).trans_eq (by rw [l1OpNorm_neg])

private theorem linftyOpNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).linftyOpNorm ≤ A.linftyOpNorm + B.linftyOpNorm := by
  rw [← Matrix.l1OpNorm_transpose, Matrix.transpose_add]
  exact l1OpNorm_add_le Aᵀ Bᵀ

private theorem linftyOpNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (-A).linftyOpNorm = A.linftyOpNorm := by
  rw [← Matrix.l1OpNorm_transpose, Matrix.transpose_neg, l1OpNorm_neg, Matrix.l1OpNorm_transpose]

private theorem linftyOpNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).linftyOpNorm ≤ A.linftyOpNorm + B.linftyOpNorm := by
  rw [sub_eq_add_neg]
  exact (linftyOpNorm_add_le A (-B)).trans_eq (by rw [linftyOpNorm_neg])

private theorem abs_apply_le_l1OpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ M.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have h1 : ‖M i j‖₊ ≤ ∑ i' : Fin m, ‖M i' j‖₊ :=
    Finset.single_le_sum (f := fun i' : Fin m ↦ ‖M i' j‖₊)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have h2 : (∑ i' : Fin m, ‖M i' j‖₊) ≤
      Finset.univ.sup fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊ :=
    Finset.le_sup (f := fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊) (Finset.mem_univ j)
  simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (h1.trans h2)

/-- For any `m × n` real matrix `M`, `M.linftyOpNorm ≤ (n : ℝ) * M.l1OpNorm`. -/
theorem linftyOpNorm_le_mul_l1OpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.linftyOpNorm ≤ (n : ℝ) * M.l1OpNorm := by
  rw [Matrix.linftyOpNorm_def]
  have hrow : ∀ i : Fin m, ((∑ j : Fin n, ‖M i j‖₊ : NNReal) : ℝ) ≤ (n : ℝ) * M.l1OpNorm := by
    intro i
    rw [NNReal.coe_sum]
    calc ∑ j : Fin n, (‖M i j‖₊ : ℝ)
        = ∑ j : Fin n, |M i j| := by simp only [coe_nnNorm, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin n, M.l1OpNorm := Finset.sum_le_sum fun j _ ↦ abs_apply_le_l1OpNorm M i j
      _ = (n : ℝ) * M.l1OpNorm := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [mul_nonneg (Nat.cast_nonneg n) (Matrix.l1OpNorm_nonneg M)]
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m)) hne
      (fun i : Fin m ↦ ∑ j : Fin n, ‖M i j‖₊)
    rw [hi₀]
    exact hrow i₀

/-- For any `m × n` real matrix `M`, `M.l1OpNorm ≤ (m : ℝ) * M.linftyOpNorm`. -/
theorem l1OpNorm_le_mul_linftyOpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.l1OpNorm ≤ (m : ℝ) * M.linftyOpNorm := by
  rw [Matrix.l1OpNorm_def]
  simpa only [Matrix.l1OpNorm_transpose] using linftyOpNorm_le_mul_l1OpNorm Mᵀ

private theorem sum_abs_finFromCols_col {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) (j : Fin (c₁ + c₂)) :
    (∑ i : Fin r, ‖finFromCols A B i j‖₊) =
      Sum.elim (fun j₁ ↦ ∑ i : Fin r, ‖A i j₁‖₊) (fun j₂ ↦ ∑ i : Fin r, ‖B i j₂‖₊)
        (finSumFinEquiv.symm j) := by
  rcases h : finSumFinEquiv.symm j with j₁ | j₂
  · simp only [Sum.elim_inl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [finFromCols_def, Matrix.reindex_apply, h]
  · simp only [Sum.elim_inr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [finFromCols_def, Matrix.reindex_apply, h]

/-- Column-norm identity `(finFromCols A B).l1OpNorm = max A.l1OpNorm B.l1OpNorm`. -/
theorem l1OpNorm_finFromCols_eq {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) :
    (finFromCols A B).l1OpNorm = max A.l1OpNorm B.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum]
  norm_cast
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    rw [sum_abs_finFromCols_col]
    rcases finSumFinEquiv.symm j with j₁ | j₂
    · exact (Finset.le_sup (f := fun c : Fin c₁ ↦ ∑ i : Fin r, ‖A i c‖₊)
        (Finset.mem_univ j₁)).trans (le_max_left _ _)
    · exact (Finset.le_sup (f := fun c : Fin c₂ ↦ ∑ i : Fin r, ‖B i c‖₊)
        (Finset.mem_univ j₂)).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup_le fun j₁ _ ↦ ?_
      have hj := Finset.le_sup (f := fun j : Fin (c₁ + c₂) ↦ ∑ i : Fin r, ‖finFromCols A B i j‖₊)
        (Finset.mem_univ (finSumFinEquiv (Sum.inl j₁)))
      rw [sum_abs_finFromCols_col, Equiv.symm_apply_apply] at hj
      exact hj
    · refine Finset.sup_le fun j₂ _ ↦ ?_
      have hj := Finset.le_sup (f := fun j : Fin (c₁ + c₂) ↦ ∑ i : Fin r, ‖finFromCols A B i j‖₊)
        (Finset.mem_univ (finSumFinEquiv (Sum.inr j₂)))
      rw [sum_abs_finFromCols_col, Equiv.symm_apply_apply] at hj
      exact hj

@[simp] theorem l1OpNorm_finFromCols_zero_left {r c₁ c₂ : ℕ} (B : Matrix (Fin r) (Fin c₂) ℝ) :
    (finFromCols (0 : Matrix (Fin r) (Fin c₁) ℝ) B).l1OpNorm = B.l1OpNorm := by
  rw [l1OpNorm_finFromCols_eq]
  have hz : (0 : Matrix (Fin r) (Fin c₁) ℝ).l1OpNorm = 0 := by
    simp [Matrix.l1OpNorm_eq_sup_sum]
  rw [hz]
  exact max_eq_right (Matrix.l1OpNorm_nonneg B)

@[simp] theorem l1OpNorm_finFromCols_zero_right {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ) :
    (finFromCols A (0 : Matrix (Fin r) (Fin c₂) ℝ)).l1OpNorm = A.l1OpNorm := by
  rw [l1OpNorm_finFromCols_eq]
  have hz : (0 : Matrix (Fin r) (Fin c₂) ℝ).l1OpNorm = 0 := by
    simp [Matrix.l1OpNorm_eq_sup_sum]
  rw [hz]
  exact max_eq_left (Matrix.l1OpNorm_nonneg A)

private theorem sum_abs_finFromCols_row {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) (i : Fin r) :
    (∑ j : Fin (c₁ + c₂), ‖finFromCols A B i j‖₊) =
      (∑ j₁ : Fin c₁, ‖A i j₁‖₊) + ∑ j₂ : Fin c₂, ‖B i j₂‖₊ := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun j _ ↦ ?_
  · simp [finFromCols_def]
  · simp [finFromCols_def]

/-- Row-norm bound `(finFromCols A B).linftyOpNorm ≤ A.linftyOpNorm + B.linftyOpNorm`. -/
theorem linftyOpNorm_finFromCols_le {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) :
    (finFromCols A B).linftyOpNorm ≤ A.linftyOpNorm + B.linftyOpNorm := by
  rw [Matrix.linftyOpNorm_def, Matrix.linftyOpNorm_def, Matrix.linftyOpNorm_def]
  norm_cast
  refine Finset.sup_le fun i _ ↦ ?_
  rw [sum_abs_finFromCols_row]
  exact add_le_add
    (Finset.le_sup (f := fun x : Fin r ↦ ∑ j₁ : Fin c₁, ‖A x j₁‖₊) (Finset.mem_univ i))
    (Finset.le_sup (f := fun x : Fin r ↦ ∑ j₂ : Fin c₂, ‖B x j₂‖₊) (Finset.mem_univ i))

@[simp] theorem linftyOpNorm_finFromCols_zero_left {r c₁ c₂ : ℕ} (B : Matrix (Fin r) (Fin c₂) ℝ) :
    (finFromCols (0 : Matrix (Fin r) (Fin c₁) ℝ) B).linftyOpNorm = B.linftyOpNorm := by
  rw [Matrix.linftyOpNorm_def, Matrix.linftyOpNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [sum_abs_finFromCols_row]
  simp

@[simp] theorem linftyOpNorm_finFromCols_zero_right {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ) :
    (finFromCols A (0 : Matrix (Fin r) (Fin c₂) ℝ)).linftyOpNorm = A.linftyOpNorm := by
  rw [Matrix.linftyOpNorm_def, Matrix.linftyOpNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [sum_abs_finFromCols_row]
  simp

private theorem asym_quad_sub_eq {N m₁ m₂ : ℕ} (L₁ L₁' : Matrix (Fin N) (Fin m₁) ℝ)
    (K : Matrix (Fin m₁) (Fin m₂) ℝ) (L₂ L₂' : Matrix (Fin N) (Fin m₂) ℝ) :
    L₁ * K * L₂ᵀ - L₁' * K * L₂'ᵀ =
      (L₁ - L₁') * K * L₂ᵀ + L₁' * K * (L₂ - L₂')ᵀ := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
  abel

private theorem symm_quad_sub_eq {N m : ℕ} (L L' : Matrix (Fin N) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) :
    L * K * Lᵀ - L' * K * L'ᵀ =
      (L - L') * K * Lᵀ + L' * K * (L - L')ᵀ :=
  asym_quad_sub_eq L L' K L L'

/-- General $\ell^1$ operator-norm bound on `L₁ K L₂ᵀ - L₁' K L₂'ᵀ`. -/
theorem l1OpNorm_asym_quad_sub_le {N m₁ m₂ : ℕ} (L₁ L₁' : Matrix (Fin N) (Fin m₁) ℝ)
    (K : Matrix (Fin m₁) (Fin m₂) ℝ) (L₂ L₂' : Matrix (Fin N) (Fin m₂) ℝ) :
    (L₁ * K * L₂ᵀ - L₁' * K * L₂'ᵀ).l1OpNorm ≤
      (L₁ - L₁').l1OpNorm * K.l1OpNorm * L₂.linftyOpNorm +
        L₁'.l1OpNorm * K.l1OpNorm * (L₂ - L₂').linftyOpNorm := by
  rw [asym_quad_sub_eq]
  refine (l1OpNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.l1OpNorm_mul_le _ _).trans ?_
    rw [Matrix.l1OpNorm_transpose]
    exact mul_le_mul_of_nonneg_right (Matrix.l1OpNorm_mul_le _ _) (Matrix.linftyOpNorm_nonneg _)
  · refine (Matrix.l1OpNorm_mul_le _ _).trans ?_
    rw [Matrix.l1OpNorm_transpose]
    exact mul_le_mul_of_nonneg_right (Matrix.l1OpNorm_mul_le _ _) (Matrix.linftyOpNorm_nonneg _)

/-- General $\ell^\infty$ operator-norm bound on `L₁ K L₂ᵀ - L₁' K L₂'ᵀ`. -/
theorem linftyOpNorm_asym_quad_sub_le {N m₁ m₂ : ℕ} (L₁ L₁' : Matrix (Fin N) (Fin m₁) ℝ)
    (K : Matrix (Fin m₁) (Fin m₂) ℝ) (L₂ L₂' : Matrix (Fin N) (Fin m₂) ℝ) :
    (L₁ * K * L₂ᵀ - L₁' * K * L₂'ᵀ).linftyOpNorm ≤
      (L₁ - L₁').linftyOpNorm * K.linftyOpNorm * L₂.l1OpNorm +
        L₁'.linftyOpNorm * K.linftyOpNorm * (L₂ - L₂').l1OpNorm := by
  rw [asym_quad_sub_eq]
  refine (linftyOpNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.linftyOpNorm_mul_le _ _).trans ?_
    rw [Matrix.linftyOpNorm_transpose]
    exact mul_le_mul_of_nonneg_right (Matrix.linftyOpNorm_mul_le _ _) (Matrix.l1OpNorm_nonneg _)
  · refine (Matrix.linftyOpNorm_mul_le _ _).trans ?_
    rw [Matrix.linftyOpNorm_transpose]
    exact mul_le_mul_of_nonneg_right (Matrix.linftyOpNorm_mul_le _ _) (Matrix.l1OpNorm_nonneg _)

end OpNormHelpers

/-! ### 2. Three-Part / Two-Part Deflated Factor Structures -/

section DeflatedStructures

/-- Three-part (`L^{Gd} = [lG1, lG2, lG3]`, `L^{Hd} = [lH1, lH2, lH3]`) and two-part
(`L^{Ad}_1 = [lG2, lA12]`, `L^{Ad}_2 = [lH2, lA22]`) deflated FSDA factor-kernel state allowing
distinct middle widths `m2G` and `m2H`, linear prefix width `nlin`, and trailing width `ma`. -/
@[ext]
structure AsymDeflatedFactors (N nlin m2G m2H ma : ℕ) where
  /-- Linearly growing prefix `L^{Gd}_k(1)` of `L^{Gd}_k`. -/
  lG1 : Matrix (Fin N) (Fin nlin) ℝ
  /-- Middle block `L^{Gd}_k(2) = L^{Ad}_{1,k}(1)` of width `m2G`. -/
  lG2 : Matrix (Fin N) (Fin m2G) ℝ
  /-- Trailing block `L^{Gd}_k(3)` of `L^{Gd}_k`. -/
  lG3 : Matrix (Fin N) (Fin ma) ℝ
  /-- Linearly growing prefix `L^{Hd}_k(1)` of `L^{Hd}_k`. -/
  lH1 : Matrix (Fin N) (Fin nlin) ℝ
  /-- Middle block `L^{Hd}_k(2) = L^{Ad}_{2,k}(1)` of width `m2H`. -/
  lH2 : Matrix (Fin N) (Fin m2H) ℝ
  /-- Trailing block `L^{Hd}_k(3)` of `L^{Hd}_k`. -/
  lH3 : Matrix (Fin N) (Fin ma) ℝ
  /-- Trailing block `L^{Ad}_{1,k}(2)` of `L^{Ad}_{1,k}`. -/
  lA12 : Matrix (Fin N) (Fin ma) ℝ
  /-- Trailing block `L^{Ad}_{2,k}(2)` of `L^{Ad}_{2,k}`. -/
  lA22 : Matrix (Fin N) (Fin ma) ℝ
  /-- Deflated kernel `K^{Gd}_k`. -/
  kGd : Matrix (Fin (nlin + m2G + ma)) (Fin (nlin + m2G + ma)) ℝ
  /-- Deflated kernel `K^{Hd}_k`. -/
  kHd : Matrix (Fin (nlin + m2H + ma)) (Fin (nlin + m2H + ma)) ℝ
  /-- Deflated kernel `K^{Ad}_k`. -/
  kAd : Matrix (Fin (m2G + ma)) (Fin (m2H + ma)) ℝ

/-- Symmetric-width specialization `m2G = m2H = m2` of `AsymDeflatedFactors`. -/
abbrev DeflatedFactors (N nlin m2 ma : ℕ) := AsymDeflatedFactors N nlin m2 m2 ma

section AsymDeflatedOps

variable {N nlin m2G m2H ma : ℕ}

/-- Assembled three-part factor `L^{Gd}_k = [lG1, lG2, lG3]` of `AsymDeflatedFactors`. -/
def AsymDeflatedFactors.toLGd (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    Matrix (Fin N) (Fin (nlin + m2G + ma)) ℝ := finFromCols (finFromCols df.lG1 df.lG2) df.lG3
/-- Definitional unfolding of `AsymDeflatedFactors.toLGd`. -/
theorem AsymDeflatedFactors.toLGd_def (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toLGd = finFromCols (finFromCols df.lG1 df.lG2) df.lG3 := rfl
@[simp, grind =] theorem AsymDeflatedFactors.toLGd_apply
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toLGd = finFromCols (finFromCols df.lG1 df.lG2) df.lG3 := rfl

/-- Assembled three-part factor `L^{Hd}_k = [lH1, lH2, lH3]` of `AsymDeflatedFactors`. -/
def AsymDeflatedFactors.toLHd (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    Matrix (Fin N) (Fin (nlin + m2H + ma)) ℝ := finFromCols (finFromCols df.lH1 df.lH2) df.lH3
/-- Definitional unfolding of `AsymDeflatedFactors.toLHd`. -/
theorem AsymDeflatedFactors.toLHd_def (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toLHd = finFromCols (finFromCols df.lH1 df.lH2) df.lH3 := rfl
@[simp, grind =] theorem AsymDeflatedFactors.toLHd_apply
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toLHd = finFromCols (finFromCols df.lH1 df.lH2) df.lH3 := rfl

/-- Assembled two-part left factor `L^{Ad}_{1,k} = [lG2, lA12]` of `AsymDeflatedFactors`. -/
def AsymDeflatedFactors.toL1Ad (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    Matrix (Fin N) (Fin (m2G + ma)) ℝ := finFromCols df.lG2 df.lA12
/-- Definitional unfolding of `AsymDeflatedFactors.toL1Ad`. -/
theorem AsymDeflatedFactors.toL1Ad_def (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toL1Ad = finFromCols df.lG2 df.lA12 := rfl
@[simp, grind =] theorem AsymDeflatedFactors.toL1Ad_apply
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toL1Ad = finFromCols df.lG2 df.lA12 := rfl

/-- Assembled two-part right factor `L^{Ad}_{2,k} = [lH2, lA22]` of `AsymDeflatedFactors`. -/
def AsymDeflatedFactors.toL2Ad (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    Matrix (Fin N) (Fin (m2H + ma)) ℝ := finFromCols df.lH2 df.lA22
/-- Definitional unfolding of `AsymDeflatedFactors.toL2Ad`. -/
theorem AsymDeflatedFactors.toL2Ad_def (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toL2Ad = finFromCols df.lH2 df.lA22 := rfl
@[simp, grind =] theorem AsymDeflatedFactors.toL2Ad_apply
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.toL2Ad = finFromCols df.lH2 df.lA22 := rfl

/-- Low-rank `G`-contribution `L^{Gd}_k * K^{Gd}_k * (L^{Gd}_k)ᵀ` of `AsymDeflatedFactors`. -/
def AsymDeflatedFactors.reconstructG (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    Matrix (Fin N) (Fin N) ℝ := df.toLGd * df.kGd * df.toLGdᵀ
/-- Definitional unfolding of `AsymDeflatedFactors.reconstructG`. -/
theorem AsymDeflatedFactors.reconstructG_def (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.reconstructG = df.toLGd * df.kGd * df.toLGdᵀ := rfl
@[simp, grind =] theorem AsymDeflatedFactors.reconstructG_apply
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.reconstructG = df.toLGd * df.kGd * df.toLGdᵀ := rfl

/-- Low-rank `H`-contribution `L^{Hd}_k * K^{Hd}_k * (L^{Hd}_k)ᵀ` of `AsymDeflatedFactors`. -/
def AsymDeflatedFactors.reconstructH (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    Matrix (Fin N) (Fin N) ℝ := df.toLHd * df.kHd * df.toLHdᵀ
/-- Definitional unfolding of `AsymDeflatedFactors.reconstructH`. -/
theorem AsymDeflatedFactors.reconstructH_def (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.reconstructH = df.toLHd * df.kHd * df.toLHdᵀ := rfl
@[simp, grind =] theorem AsymDeflatedFactors.reconstructH_apply
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.reconstructH = df.toLHd * df.kHd * df.toLHdᵀ := rfl

/-- Low-rank `A`-contribution `L^{Ad}_{1,k} * K^{Ad}_k * (L^{Ad}_{2,k})ᵀ` of
`AsymDeflatedFactors`. -/
def AsymDeflatedFactors.reconstructA (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    Matrix (Fin N) (Fin N) ℝ := df.toL1Ad * df.kAd * df.toL2Adᵀ
/-- Definitional unfolding of `AsymDeflatedFactors.reconstructA`. -/
theorem AsymDeflatedFactors.reconstructA_def (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.reconstructA = df.toL1Ad * df.kAd * df.toL2Adᵀ := rfl
@[simp, grind =] theorem AsymDeflatedFactors.reconstructA_apply
    (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    df.reconstructA = df.toL1Ad * df.kAd * df.toL2Adᵀ := rfl

/-- Embed `df : AsymDeflatedFactors N nlin m2G m2H ma` with banded parts `(dA, dG, dH)` into
`BandedLRState`. -/
def AsymDeflatedFactors.toBandedLRState (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    BandedLRState N (m2G + ma) (m2H + ma) (nlin + m2G + ma) (nlin + m2H + ma) where
  dA := dA; l1A := df.toL1Ad; l2A := df.toL2Ad; kA := df.kAd
  dG := dG; lG := df.toLGd; kG := df.kGd; dH := dH; lH := df.toLHd; kH := df.kHd

@[simp] theorem AsymDeflatedFactors.toBandedLRState_dA (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) : (df.toBandedLRState dA dG dH).dA = dA := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_dG (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) : (df.toBandedLRState dA dG dH).dG = dG := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_dH (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) : (df.toBandedLRState dA dG dH).dH = dH := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_l1A (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    (df.toBandedLRState dA dG dH).l1A = df.toL1Ad := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_l2A (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    (df.toBandedLRState dA dG dH).l2A = df.toL2Ad := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_lG (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    (df.toBandedLRState dA dG dH).lG = df.toLGd := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_lH (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    (df.toBandedLRState dA dG dH).lH = df.toLHd := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_kA (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    (df.toBandedLRState dA dG dH).kA = df.kAd := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_kG (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    (df.toBandedLRState dA dG dH).kG = df.kGd := rfl
@[simp] theorem AsymDeflatedFactors.toBandedLRState_kH (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    (df.toBandedLRState dA dG dH).kH = df.kHd := rfl

end AsymDeflatedOps

end DeflatedStructures

/-! ### 3. PTC Compressed Factors, Kernels, Exact Reconstruction, and CPQR -/

section PTCCompression

variable {N nlin m2G m2H ma rg rh : ℕ}

/-- PTC-compressed factor `L^{Gdt}_k = [lG1, QG, lG3]`. -/
def ptcLGdt (df : AsymDeflatedFactors N nlin m2G m2H ma) (QG : Matrix (Fin N) (Fin rg) ℝ) :
    Matrix (Fin N) (Fin (nlin + rg + ma)) ℝ :=
  finFromCols (finFromCols df.lG1 QG) df.lG3
/-- Definitional unfolding of `ptcLGdt`. -/
theorem ptcLGdt_def (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) :
    ptcLGdt df QG = finFromCols (finFromCols df.lG1 QG) df.lG3 := rfl
@[simp, grind =] theorem ptcLGdt_apply (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) :
    ptcLGdt df QG = finFromCols (finFromCols df.lG1 QG) df.lG3 := rfl

/-- PTC-compressed factor `L^{Hdt}_k = [lH1, QH, lH3]`. -/
def ptcLHdt (df : AsymDeflatedFactors N nlin m2G m2H ma) (QH : Matrix (Fin N) (Fin rh) ℝ) :
    Matrix (Fin N) (Fin (nlin + rh + ma)) ℝ :=
  finFromCols (finFromCols df.lH1 QH) df.lH3
/-- Definitional unfolding of `ptcLHdt`. -/
theorem ptcLHdt_def (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QH : Matrix (Fin N) (Fin rh) ℝ) :
    ptcLHdt df QH = finFromCols (finFromCols df.lH1 QH) df.lH3 := rfl
@[simp, grind =] theorem ptcLHdt_apply (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QH : Matrix (Fin N) (Fin rh) ℝ) :
    ptcLHdt df QH = finFromCols (finFromCols df.lH1 QH) df.lH3 := rfl

/-- PTC-compressed left factor `L^{Adt}_{1,k} = [QG, lA12]`. -/
def ptcL1Adt (df : AsymDeflatedFactors N nlin m2G m2H ma) (QG : Matrix (Fin N) (Fin rg) ℝ) :
    Matrix (Fin N) (Fin (rg + ma)) ℝ := finFromCols QG df.lA12
/-- Definitional unfolding of `ptcL1Adt`. -/
theorem ptcL1Adt_def (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) :
    ptcL1Adt df QG = finFromCols QG df.lA12 := rfl
@[simp, grind =] theorem ptcL1Adt_apply (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) : ptcL1Adt df QG = finFromCols QG df.lA12 := rfl

/-- PTC-compressed right factor `L^{Adt}_{2,k} = [QH, lA22]`. -/
def ptcL2Adt (df : AsymDeflatedFactors N nlin m2G m2H ma) (QH : Matrix (Fin N) (Fin rh) ℝ) :
    Matrix (Fin N) (Fin (rh + ma)) ℝ := finFromCols QH df.lA22
/-- Definitional unfolding of `ptcL2Adt`. -/
theorem ptcL2Adt_def (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QH : Matrix (Fin N) (Fin rh) ℝ) :
    ptcL2Adt df QH = finFromCols QH df.lA22 := rfl
@[simp, grind =] theorem ptcL2Adt_apply (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QH : Matrix (Fin N) (Fin rh) ℝ) : ptcL2Adt df QH = finFromCols QH df.lA22 := rfl

/-- Block compression matrix `\widehat{U}^G_k = I_{nlin} ⊕ U^G_k ⊕ I_{ma}`. -/
def ptcUGHat (nlin ma : ℕ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    Matrix (Fin (nlin + rg + ma)) (Fin (nlin + m2G + ma)) ℝ :=
  finFromBlocks (finFromBlocks (1 : Matrix (Fin nlin) (Fin nlin) ℝ) 0 0 UG) 0 0
    (1 : Matrix (Fin ma) (Fin ma) ℝ)
/-- Definitional unfolding of `ptcUGHat`. -/
theorem ptcUGHat_def (nlin ma : ℕ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcUGHat nlin ma UG = finFromBlocks (finFromBlocks
      (1 : Matrix (Fin nlin) (Fin nlin) ℝ) 0 0 UG) 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl
@[simp, grind =] theorem ptcUGHat_apply (nlin ma : ℕ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcUGHat nlin ma UG = finFromBlocks (finFromBlocks
      (1 : Matrix (Fin nlin) (Fin nlin) ℝ) 0 0 UG) 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl

/-- Block compression matrix `\widehat{U}^H_k = I_{nlin} ⊕ U^H_k ⊕ I_{ma}`. -/
def ptcUHHat (nlin ma : ℕ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    Matrix (Fin (nlin + rh + ma)) (Fin (nlin + m2H + ma)) ℝ :=
  finFromBlocks (finFromBlocks (1 : Matrix (Fin nlin) (Fin nlin) ℝ) 0 0 UH) 0 0
    (1 : Matrix (Fin ma) (Fin ma) ℝ)
/-- Definitional unfolding of `ptcUHHat`. -/
theorem ptcUHHat_def (nlin ma : ℕ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcUHHat nlin ma UH = finFromBlocks (finFromBlocks
      (1 : Matrix (Fin nlin) (Fin nlin) ℝ) 0 0 UH) 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl
@[simp, grind =] theorem ptcUHHat_apply (nlin ma : ℕ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcUHHat nlin ma UH = finFromBlocks (finFromBlocks
      (1 : Matrix (Fin nlin) (Fin nlin) ℝ) 0 0 UH) 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl

/-- Block compression matrix `\widehat{U}^A_{1,k} = U^G_k ⊕ I_{ma}`. -/
def ptcUA1Hat (ma : ℕ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    Matrix (Fin (rg + ma)) (Fin (m2G + ma)) ℝ :=
  finFromBlocks UG 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ)
/-- Definitional unfolding of `ptcUA1Hat`. -/
theorem ptcUA1Hat_def (ma : ℕ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcUA1Hat ma UG = finFromBlocks UG 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl
@[simp, grind =] theorem ptcUA1Hat_apply (ma : ℕ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcUA1Hat ma UG = finFromBlocks UG 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl

/-- Block compression matrix `\widehat{U}^A_{2,k} = U^H_k ⊕ I_{ma}`. -/
def ptcUA2Hat (ma : ℕ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    Matrix (Fin (rh + ma)) (Fin (m2H + ma)) ℝ :=
  finFromBlocks UH 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ)
/-- Definitional unfolding of `ptcUA2Hat`. -/
theorem ptcUA2Hat_def (ma : ℕ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcUA2Hat ma UH = finFromBlocks UH 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl
@[simp, grind =] theorem ptcUA2Hat_apply (ma : ℕ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcUA2Hat ma UH = finFromBlocks UH 0 0 (1 : Matrix (Fin ma) (Fin ma) ℝ) := rfl

/-- Compressed kernel `K^{Gdt}_k = \widehat{U}^G_k K^{Gd}_k (\widehat{U}^G_k)ᵀ`. -/
def ptcKGdt (df : AsymDeflatedFactors N nlin m2G m2H ma) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    Matrix (Fin (nlin + rg + ma)) (Fin (nlin + rg + ma)) ℝ :=
  ptcUGHat nlin ma UG * df.kGd * (ptcUGHat nlin ma UG)ᵀ
/-- Definitional unfolding of `ptcKGdt`. -/
theorem ptcKGdt_def (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcKGdt df UG = ptcUGHat nlin ma UG * df.kGd * (ptcUGHat nlin ma UG)ᵀ := rfl
@[simp, grind =] theorem ptcKGdt_apply (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcKGdt df UG = ptcUGHat nlin ma UG * df.kGd * (ptcUGHat nlin ma UG)ᵀ := rfl

/-- Compressed kernel `K^{Hdt}_k = \widehat{U}^H_k K^{Hd}_k (\widehat{U}^H_k)ᵀ`. -/
def ptcKHdt (df : AsymDeflatedFactors N nlin m2G m2H ma) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    Matrix (Fin (nlin + rh + ma)) (Fin (nlin + rh + ma)) ℝ :=
  ptcUHHat nlin ma UH * df.kHd * (ptcUHHat nlin ma UH)ᵀ
/-- Definitional unfolding of `ptcKHdt`. -/
theorem ptcKHdt_def (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcKHdt df UH = ptcUHHat nlin ma UH * df.kHd * (ptcUHHat nlin ma UH)ᵀ := rfl
@[simp, grind =] theorem ptcKHdt_apply (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcKHdt df UH = ptcUHHat nlin ma UH * df.kHd * (ptcUHHat nlin ma UH)ᵀ := rfl

/-- Repaired compressed kernel `K^{Adt}_k = \widehat{U}^A_{1,k} K^{Ad}_k (\widehat{U}^A_{2,k})ᵀ`.
-/
def ptcKAdt (df : AsymDeflatedFactors N nlin m2G m2H ma) (UG : Matrix (Fin rg) (Fin m2G) ℝ)
    (UH : Matrix (Fin rh) (Fin m2H) ℝ) : Matrix (Fin (rg + ma)) (Fin (rh + ma)) ℝ :=
  ptcUA1Hat ma UG * df.kAd * (ptcUA2Hat ma UH)ᵀ
/-- Definitional unfolding of `ptcKAdt`. -/
theorem ptcKAdt_def (df : AsymDeflatedFactors N nlin m2G m2H ma) (UG : Matrix (Fin rg) (Fin m2G) ℝ)
    (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcKAdt df UG UH = ptcUA1Hat ma UG * df.kAd * (ptcUA2Hat ma UH)ᵀ := rfl
@[simp, grind =] theorem ptcKAdt_apply (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (UG : Matrix (Fin rg) (Fin m2G) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcKAdt df UG UH = ptcUA1Hat ma UG * df.kAd * (ptcUA2Hat ma UH)ᵀ := rfl

/-- Package the PTC-compressed factors and kernels into `AsymDeflatedFactors N nlin rg rh ma`. -/
def ptcToAsym (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) (UG : Matrix (Fin rg) (Fin m2G) ℝ)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    AsymDeflatedFactors N nlin rg rh ma where
  lG1 := df.lG1; lG2 := QG; lG3 := df.lG3
  lH1 := df.lH1; lH2 := QH; lH3 := df.lH3
  lA12 := df.lA12; lA22 := df.lA22
  kGd := ptcKGdt df UG; kHd := ptcKHdt df UH; kAd := ptcKAdt df UG UH

/-- Identification of `(ptcToAsym df QG UG QH UH).toLGd` with `ptcLGdt df QG`. -/
theorem ptcToAsym_toLGd (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) (UG : Matrix (Fin rg) (Fin m2G) ℝ)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    (ptcToAsym df QG UG QH UH).toLGd = ptcLGdt df QG := rfl
/-- Identification of `(ptcToAsym df QG UG QH UH).toLHd` with `ptcLHdt df QH`. -/
theorem ptcToAsym_toLHd (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) (UG : Matrix (Fin rg) (Fin m2G) ℝ)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    (ptcToAsym df QG UG QH UH).toLHd = ptcLHdt df QH := rfl
/-- Identification of `(ptcToAsym df QG UG QH UH).toL1Ad` with `ptcL1Adt df QG`. -/
theorem ptcToAsym_toL1Ad (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) (UG : Matrix (Fin rg) (Fin m2G) ℝ)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    (ptcToAsym df QG UG QH UH).toL1Ad = ptcL1Adt df QG := rfl
/-- Identification of `(ptcToAsym df QG UG QH UH).toL2Ad` with `ptcL2Adt df QH`. -/
theorem ptcToAsym_toL2Ad (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) (UG : Matrix (Fin rg) (Fin m2G) ℝ)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    (ptcToAsym df QG UG QH UH).toL2Ad = ptcL2Adt df QH := rfl

/-- Exact identity `ptcLGdt df QG * ptcUGHat nlin ma UG = [lG1, QG*UG, lG3]`. -/
theorem ptcLGdt_mul_ptcUGHat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcLGdt df QG * ptcUGHat nlin ma UG =
      finFromCols (finFromCols df.lG1 (QG * UG)) df.lG3 := by simp

/-- Exact identity `ptcLHdt df QH * ptcUHHat nlin ma UH = [lH1, QH*UH, lH3]`. -/
theorem ptcLHdt_mul_ptcUHHat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcLHdt df QH * ptcUHHat nlin ma UH =
      finFromCols (finFromCols df.lH1 (QH * UH)) df.lH3 := by simp

/-- Exact factor multiplication identity `ptcL1Adt df QG * ptcUA1Hat ma UG = [QG*UG, lA12]`. -/
theorem ptcL1Adt_mul_ptcUA1Hat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QG : Matrix (Fin N) (Fin rg) ℝ) (UG : Matrix (Fin rg) (Fin m2G) ℝ) :
    ptcL1Adt df QG * ptcUA1Hat ma UG = finFromCols (QG * UG) df.lA12 := by simp

/-- Exact factor multiplication identity `ptcL2Adt df QH * ptcUA2Hat ma UH = [QH*UH, lA22]`. -/
theorem ptcL2Adt_mul_ptcUA2Hat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (QH : Matrix (Fin N) (Fin rh) ℝ) (UH : Matrix (Fin rh) (Fin m2H) ℝ) :
    ptcL2Adt df QH * ptcUA2Hat ma UH = finFromCols (QH * UH) df.lA22 := by simp

/-- Symmetry preservation for `ptcKGdt`. -/
theorem ptcKGdt_isSymm (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (UG : Matrix (Fin rg) (Fin m2G) ℝ) (hkG : df.kGd.IsSymm) :
    (ptcKGdt df UG).IsSymm :=
  isSymm_cong hkG (ptcUGHat nlin ma UG)

/-- Symmetry preservation for `ptcKHdt`. -/
theorem ptcKHdt_isSymm (df : AsymDeflatedFactors N nlin m2G m2H ma)
    (UH : Matrix (Fin rh) (Fin m2H) ℝ) (hkH : df.kHd.IsSymm) :
    (ptcKHdt df UH).IsSymm :=
  isSymm_cong hkH (ptcUHHat nlin ma UH)

/-- **Exact PTC reconstruction theorem**: whenever `df.lG2 = QG * UG` and `df.lH2 = QH * UH`,
all three low-rank products `G`, `H`, and `A` are preserved identically after PTC compression. -/
theorem ptc_exact_reconstruction (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    (hG : df.lG2 = QG * UG) (hH : df.lH2 = QH * UH) :
    ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ = df.reconstructG ∧
      ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ = df.reconstructH ∧
      ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ = df.reconstructA := by
  refine ⟨?_, ?_, ?_⟩
  · calc ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ
        = (ptcLGdt df QG * ptcUGHat nlin ma UG) * df.kGd *
            (ptcLGdt df QG * ptcUGHat nlin ma UG)ᵀ := by
          rw [ptcKGdt_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = df.reconstructG := by rw [ptcLGdt_mul_ptcUGHat, ← hG]; rfl
  · calc ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ
        = (ptcLHdt df QH * ptcUHHat nlin ma UH) * df.kHd *
            (ptcLHdt df QH * ptcUHHat nlin ma UH)ᵀ := by
          rw [ptcKHdt_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = df.reconstructH := by rw [ptcLHdt_mul_ptcUHHat, ← hH]; rfl
  · calc ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ
        = (ptcL1Adt df QG * ptcUA1Hat ma UG) * df.kAd *
            (ptcL2Adt df QH * ptcUA2Hat ma UH)ᵀ := by
          rw [ptcKAdt_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = df.reconstructA := by
          rw [ptcL1Adt_mul_ptcUA1Hat, ptcL2Adt_mul_ptcUA2Hat, ← hG, ← hH]; rfl

/-- **Canonical zero-error CPQR compression theorem**: for any
`df : AsymDeflatedFactors N nlin m2G m2H ma`, `Matrix.exists_thin_cpqr_factorization` produces
unitary-column bases `QG : Matrix (Fin N) (Fin rg) ℝ` and `QH : Matrix (Fin N) (Fin rh) ℝ`
(`rg := df.lG2.rank ≤ m2G`, `rh := df.lH2.rank ≤ m2H`) with exact factorizations
`df.lG2 = QG * UG`, `df.lH2 = QH * UH`, zero reconstruction error on `G`, `H`, `A`, and kernel
symmetry preservation. -/
theorem ptc_exists_exact_cpqr (df : AsymDeflatedFactors N nlin m2G m2H ma) :
    ∃ (QG : Matrix (Fin N) (Fin df.lG2.rank) ℝ) (UG : Matrix (Fin df.lG2.rank) (Fin m2G) ℝ)
      (QH : Matrix (Fin N) (Fin df.lH2.rank) ℝ) (UH : Matrix (Fin df.lH2.rank) (Fin m2H) ℝ),
      QG.IsUnitaryCols ∧ QH.IsUnitaryCols ∧
      df.lG2 = QG * UG ∧ df.lH2 = QH * UH ∧
      df.lG2.rank ≤ m2G ∧ df.lH2.rank ≤ m2H ∧
      ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ = df.reconstructG ∧
      ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ = df.reconstructH ∧
      ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ = df.reconstructA ∧
      (df.kGd.IsSymm → (ptcKGdt df UG).IsSymm) ∧
      (df.kHd.IsSymm → (ptcKHdt df UH).IsSymm) := by
  obtain ⟨QG, RG, πG, hQG_unit, _, _, _, _, hG_eq, _, _, _⟩ :=
    Matrix.exists_thin_cpqr_factorization df.lG2
  obtain ⟨QH, RH, πH, hQH_unit, _, _, _, _, hH_eq, _, _, _⟩ :=
    Matrix.exists_thin_cpqr_factorization df.lH2
  let UG : Matrix (Fin df.lG2.rank) (Fin m2G) ℝ := RG * (πG.permMatrix ℝ)ᴴ
  let UH : Matrix (Fin df.lH2.rank) (Fin m2H) ℝ := RH * (πH.permMatrix ℝ)ᴴ
  have hG : df.lG2 = QG * UG := hG_eq.trans (Matrix.mul_assoc _ _ _)
  have hH : df.lH2 = QH * UH := hH_eq.trans (Matrix.mul_assoc _ _ _)
  obtain ⟨hrecG, hrecH, hrecA⟩ := ptc_exact_reconstruction df hG hH
  exact ⟨QG, UG, QH, UH, hQG_unit, hQH_unit, hG, hH, df.lG2.rank_le_width, df.lH2.rank_le_width,
    hrecG, hrecH, hrecA, fun hkG ↦ ptcKGdt_isSymm df UG hkG, fun hkH ↦ ptcKHdt_isSymm df UH hkH⟩

end PTCCompression

/-! ### 4. General `O(τ_g + τ_h)` Operator-Norm Truncation Error Bounds -/

section PTCErrorBounds

variable {N nlin m2G m2H ma rg rh : ℕ}

/-- Residual factor identity `toLGd - ptcLGdt * ptcUGHat = [0, dLG, 0]`. -/
theorem toLGd_sub_ptcLGdt_mul_ptcUGHat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {dLG : Matrix (Fin N) (Fin m2G) ℝ} (hG : df.lG2 = QG * UG + dLG) :
    df.toLGd - ptcLGdt df QG * ptcUGHat nlin ma UG =
      finFromCols (finFromCols (0 : Matrix (Fin N) (Fin nlin) ℝ) dLG)
        (0 : Matrix (Fin N) (Fin ma) ℝ) := by
  rw [AsymDeflatedFactors.toLGd_apply, ptcLGdt_mul_ptcUGHat, finFromCols_sub, finFromCols_sub, hG]
  simp

/-- Residual factor identity `toLHd - ptcLHdt * ptcUHHat = [0, dLH, 0]`. -/
theorem toLHd_sub_ptcLHdt_mul_ptcUHHat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    {dLH : Matrix (Fin N) (Fin m2H) ℝ} (hH : df.lH2 = QH * UH + dLH) :
    df.toLHd - ptcLHdt df QH * ptcUHHat nlin ma UH =
      finFromCols (finFromCols (0 : Matrix (Fin N) (Fin nlin) ℝ) dLH)
        (0 : Matrix (Fin N) (Fin ma) ℝ) := by
  rw [AsymDeflatedFactors.toLHd_apply, ptcLHdt_mul_ptcUHHat, finFromCols_sub, finFromCols_sub, hH]
  simp

/-- Residual factor identity `toL1Ad - ptcL1Adt * ptcUA1Hat = [dLG, 0]`. -/
theorem toL1Ad_sub_ptcL1Adt_mul_ptcUA1Hat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {dLG : Matrix (Fin N) (Fin m2G) ℝ} (hG : df.lG2 = QG * UG + dLG) :
    df.toL1Ad - ptcL1Adt df QG * ptcUA1Hat ma UG =
      finFromCols dLG (0 : Matrix (Fin N) (Fin ma) ℝ) := by
  rw [AsymDeflatedFactors.toL1Ad_apply, ptcL1Adt_mul_ptcUA1Hat, finFromCols_sub, hG]
  simp

/-- Residual factor identity `toL2Ad - ptcL2Adt * ptcUA2Hat = [dLH, 0]`. -/
theorem toL2Ad_sub_ptcL2Adt_mul_ptcUA2Hat (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    {dLH : Matrix (Fin N) (Fin m2H) ℝ} (hH : df.lH2 = QH * UH + dLH) :
    df.toL2Ad - ptcL2Adt df QH * ptcUA2Hat ma UH =
      finFromCols dLH (0 : Matrix (Fin N) (Fin ma) ℝ) := by
  rw [AsymDeflatedFactors.toL2Ad_apply, ptcL2Adt_mul_ptcUA2Hat, finFromCols_sub, hH]
  simp

/-- General $\ell^1$ truncation error bound on `G` for `lG2 = QG * UG + dLG`. -/
theorem ptcG_l1OpNorm_error_le (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {dLG : Matrix (Fin N) (Fin m2G) ℝ} (hG : df.lG2 = QG * UG + dLG) :
    (df.reconstructG - ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ).l1OpNorm ≤
      dLG.l1OpNorm * df.kGd.l1OpNorm * df.toLGd.linftyOpNorm +
        (ptcLGdt df QG * ptcUGHat nlin ma UG).l1OpNorm * df.kGd.l1OpNorm * dLG.linftyOpNorm := by
  have hprod : ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ =
      (ptcLGdt df QG * ptcUGHat nlin ma UG) * df.kGd *
        (ptcLGdt df QG * ptcUGHat nlin ma UG)ᵀ := by
    rw [ptcKGdt_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [AsymDeflatedFactors.reconstructG_apply, hprod]
  have hbound := l1OpNorm_asym_quad_sub_le df.toLGd (ptcLGdt df QG * ptcUGHat nlin ma UG)
    df.kGd df.toLGd (ptcLGdt df QG * ptcUGHat nlin ma UG)
  have hres := toLGd_sub_ptcLGdt_mul_ptcUGHat df hG
  have hl1 : (df.toLGd - ptcLGdt df QG * ptcUGHat nlin ma UG).l1OpNorm = dLG.l1OpNorm := by
    rw [hres, l1OpNorm_finFromCols_zero_right, l1OpNorm_finFromCols_zero_left]
  have hlinf :
      (df.toLGd - ptcLGdt df QG * ptcUGHat nlin ma UG).linftyOpNorm = dLG.linftyOpNorm := by
    rw [hres, linftyOpNorm_finFromCols_zero_right, linftyOpNorm_finFromCols_zero_left]
  rwa [hl1, hlinf] at hbound

/-- General $\ell^1$ truncation error bound on `H` for `lH2 = QH * UH + dLH`. -/
theorem ptcH_l1OpNorm_error_le (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    {dLH : Matrix (Fin N) (Fin m2H) ℝ} (hH : df.lH2 = QH * UH + dLH) :
    (df.reconstructH - ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ).l1OpNorm ≤
      dLH.l1OpNorm * df.kHd.l1OpNorm * df.toLHd.linftyOpNorm +
        (ptcLHdt df QH * ptcUHHat nlin ma UH).l1OpNorm * df.kHd.l1OpNorm * dLH.linftyOpNorm := by
  have hprod : ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ =
      (ptcLHdt df QH * ptcUHHat nlin ma UH) * df.kHd *
        (ptcLHdt df QH * ptcUHHat nlin ma UH)ᵀ := by
    rw [ptcKHdt_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [AsymDeflatedFactors.reconstructH_apply, hprod]
  have hbound := l1OpNorm_asym_quad_sub_le df.toLHd (ptcLHdt df QH * ptcUHHat nlin ma UH)
    df.kHd df.toLHd (ptcLHdt df QH * ptcUHHat nlin ma UH)
  have hres := toLHd_sub_ptcLHdt_mul_ptcUHHat df hH
  have hl1 : (df.toLHd - ptcLHdt df QH * ptcUHHat nlin ma UH).l1OpNorm = dLH.l1OpNorm := by
    rw [hres, l1OpNorm_finFromCols_zero_right, l1OpNorm_finFromCols_zero_left]
  have hlinf :
      (df.toLHd - ptcLHdt df QH * ptcUHHat nlin ma UH).linftyOpNorm = dLH.linftyOpNorm := by
    rw [hres, linftyOpNorm_finFromCols_zero_right, linftyOpNorm_finFromCols_zero_left]
  rwa [hl1, hlinf] at hbound

/-- General $\ell^1$ truncation error bound on `A` for `lG2 = QG * UG + dLG` and
`lH2 = QH * UH + dLH`. -/
theorem ptcA_l1OpNorm_error_le (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    {dLG : Matrix (Fin N) (Fin m2G) ℝ} {dLH : Matrix (Fin N) (Fin m2H) ℝ}
    (hG : df.lG2 = QG * UG + dLG) (hH : df.lH2 = QH * UH + dLH) :
    (df.reconstructA - ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ).l1OpNorm ≤
      dLG.l1OpNorm * df.kAd.l1OpNorm * df.toL2Ad.linftyOpNorm +
        (ptcL1Adt df QG * ptcUA1Hat ma UG).l1OpNorm * df.kAd.l1OpNorm * dLH.linftyOpNorm := by
  have hprod : ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ =
      (ptcL1Adt df QG * ptcUA1Hat ma UG) * df.kAd * (ptcL2Adt df QH * ptcUA2Hat ma UH)ᵀ := by
    rw [ptcKAdt_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [AsymDeflatedFactors.reconstructA_apply, hprod]
  have hbound := l1OpNorm_asym_quad_sub_le df.toL1Ad (ptcL1Adt df QG * ptcUA1Hat ma UG)
    df.kAd df.toL2Ad (ptcL2Adt df QH * ptcUA2Hat ma UH)
  have hres1 := toL1Ad_sub_ptcL1Adt_mul_ptcUA1Hat df hG
  have hres2 := toL2Ad_sub_ptcL2Adt_mul_ptcUA2Hat df hH
  have hl1 : (df.toL1Ad - ptcL1Adt df QG * ptcUA1Hat ma UG).l1OpNorm = dLG.l1OpNorm := by
    rw [hres1, l1OpNorm_finFromCols_zero_right]
  have hlinf : (df.toL2Ad - ptcL2Adt df QH * ptcUA2Hat ma UH).linftyOpNorm = dLH.linftyOpNorm := by
    rw [hres2, linftyOpNorm_finFromCols_zero_right]
  rwa [hl1, hlinf] at hbound

private theorem ptc_tol_combine_le {N m₁ m₂ r₁ r₂ : ℕ}
    {L₁ L₁' : Matrix (Fin N) (Fin m₁) ℝ} {K : Matrix (Fin m₁) (Fin m₂) ℝ}
    {L₂ : Matrix (Fin N) (Fin m₂) ℝ} {d₁ : Matrix (Fin N) (Fin r₁) ℝ}
    {d₂ : Matrix (Fin N) (Fin r₂) ℝ} {τ₁ τ₂ : ℝ}
    (hres : (L₁ - L₁').l1OpNorm = d₁.l1OpNorm)
    (h1 : d₁.l1OpNorm ≤ τ₁) (h2 : d₂.l1OpNorm ≤ τ₂) :
    d₁.l1OpNorm * K.l1OpNorm * L₂.linftyOpNorm + L₁'.l1OpNorm * K.l1OpNorm * d₂.linftyOpNorm ≤
      τ₁ * K.l1OpNorm * L₂.linftyOpNorm + τ₂ * (r₂ : ℝ) * (L₁.l1OpNorm + τ₁) * K.l1OpNorm := by
  have hτ1 : 0 ≤ τ₁ := (Matrix.l1OpNorm_nonneg d₁).trans h1
  have hlinf : d₂.linftyOpNorm ≤ (r₂ : ℝ) * τ₂ :=
    (linftyOpNorm_le_mul_l1OpNorm d₂).trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r₂))
  have hL' : L₁'.l1OpNorm ≤ L₁.l1OpNorm + τ₁ := by
    rw [show L₁' = L₁ - (L₁ - L₁') from (sub_sub_cancel L₁ L₁').symm]
    exact (l1OpNorm_sub_le _ _).trans (add_le_add le_rfl (hres ▸ h1))
  have ha : d₁.l1OpNorm * K.l1OpNorm * L₂.linftyOpNorm ≤ τ₁ * K.l1OpNorm * L₂.linftyOpNorm :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Matrix.l1OpNorm_nonneg _))
      (Matrix.linftyOpNorm_nonneg _)
  have hb : L₁'.l1OpNorm * K.l1OpNorm * d₂.linftyOpNorm ≤
      (L₁.l1OpNorm + τ₁) * K.l1OpNorm * ((r₂ : ℝ) * τ₂) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hL' (Matrix.l1OpNorm_nonneg _)) hlinf
      (Matrix.linftyOpNorm_nonneg _)
      (mul_nonneg (add_nonneg (Matrix.l1OpNorm_nonneg _) hτ1) (Matrix.l1OpNorm_nonneg _))
  exact (add_le_add ha hb).trans_eq (by ring)

/-- Explicit `O(τ_g)` $\ell^1$ error bound on `G` from a tolerance `dLG.l1OpNorm ≤ τ_g`. -/
theorem ptcG_l1OpNorm_error_le_of_tol (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {dLG : Matrix (Fin N) (Fin m2G) ℝ} {τ_g : ℝ}
    (hG : df.lG2 = QG * UG + dLG) (hτ : dLG.l1OpNorm ≤ τ_g) :
    (df.reconstructG - ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ).l1OpNorm ≤
      τ_g * df.kGd.l1OpNorm *
        (df.toLGd.linftyOpNorm + (m2G : ℝ) * (df.toLGd.l1OpNorm + τ_g)) := by
  have hres : (df.toLGd - ptcLGdt df QG * ptcUGHat nlin ma UG).l1OpNorm = dLG.l1OpNorm := by
    rw [toLGd_sub_ptcLGdt_mul_ptcUGHat df hG, l1OpNorm_finFromCols_zero_right,
      l1OpNorm_finFromCols_zero_left]
  exact (ptcG_l1OpNorm_error_le df hG).trans
    ((ptc_tol_combine_le (K := df.kGd) (L₂ := df.toLGd) hres hτ hτ).trans_eq (by ring))

/-- Explicit `O(τ_h)` $\ell^1$ error bound on `H` from a tolerance `dLH.l1OpNorm ≤ τ_h`. -/
theorem ptcH_l1OpNorm_error_le_of_tol (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    {dLH : Matrix (Fin N) (Fin m2H) ℝ} {τ_h : ℝ}
    (hH : df.lH2 = QH * UH + dLH) (hτ : dLH.l1OpNorm ≤ τ_h) :
    (df.reconstructH - ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ).l1OpNorm ≤
      τ_h * df.kHd.l1OpNorm *
        (df.toLHd.linftyOpNorm + (m2H : ℝ) * (df.toLHd.l1OpNorm + τ_h)) := by
  have hres : (df.toLHd - ptcLHdt df QH * ptcUHHat nlin ma UH).l1OpNorm = dLH.l1OpNorm := by
    rw [toLHd_sub_ptcLHdt_mul_ptcUHHat df hH, l1OpNorm_finFromCols_zero_right,
      l1OpNorm_finFromCols_zero_left]
  exact (ptcH_l1OpNorm_error_le df hH).trans
    ((ptc_tol_combine_le (K := df.kHd) (L₂ := df.toLHd) hres hτ hτ).trans_eq (by ring))

/-- Explicit `O(τ_g + τ_h)` $\ell^1$ error bound on `A` from tolerances `dLG.l1OpNorm ≤ τ_g`
and `dLH.l1OpNorm ≤ τ_h`. -/
theorem ptcA_l1OpNorm_error_le_of_tol (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    {dLG : Matrix (Fin N) (Fin m2G) ℝ} {dLH : Matrix (Fin N) (Fin m2H) ℝ} {τ_g τ_h : ℝ}
    (hG : df.lG2 = QG * UG + dLG) (hH : df.lH2 = QH * UH + dLH)
    (hτg : dLG.l1OpNorm ≤ τ_g) (hτh : dLH.l1OpNorm ≤ τ_h) :
    (df.reconstructA - ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ).l1OpNorm ≤
      τ_g * df.kAd.l1OpNorm * df.toL2Ad.linftyOpNorm +
        τ_h * (m2H : ℝ) * (df.toL1Ad.l1OpNorm + τ_g) * df.kAd.l1OpNorm := by
  have hres : (df.toL1Ad - ptcL1Adt df QG * ptcUA1Hat ma UG).l1OpNorm = dLG.l1OpNorm := by
    rw [toL1Ad_sub_ptcL1Adt_mul_ptcUA1Hat df hG, l1OpNorm_finFromCols_zero_right]
  exact (ptcA_l1OpNorm_error_le df hG hH).trans
    (ptc_tol_combine_le (K := df.kAd) (L₂ := df.toL2Ad) hres hτg hτh)

/-- Simultaneous `O(τ_g + τ_h)` $\ell^1$ truncation error bounds on `G`, `H`, and `A` for
rank-truncated QR splittings `lG2 = QG * UG + QtG * UtG` and `lH2 = QH * UH + QtH * UtH`
with `(QtG * UtG).l1OpNorm ≤ τ_g` and `(QtH * UtH).l1OpNorm ≤ τ_h`. -/
theorem ptc_qr_l1OpNorm_error_le_of_tol {rtg rth : ℕ}
    (df : AsymDeflatedFactors N nlin m2G m2H ma)
    {QG : Matrix (Fin N) (Fin rg) ℝ} {UG : Matrix (Fin rg) (Fin m2G) ℝ}
    {QtG : Matrix (Fin N) (Fin rtg) ℝ} {UtG : Matrix (Fin rtg) (Fin m2G) ℝ}
    {QH : Matrix (Fin N) (Fin rh) ℝ} {UH : Matrix (Fin rh) (Fin m2H) ℝ}
    {QtH : Matrix (Fin N) (Fin rth) ℝ} {UtH : Matrix (Fin rth) (Fin m2H) ℝ}
    {τ_g τ_h : ℝ}
    (hG : df.lG2 = QG * UG + QtG * UtG) (hH : df.lH2 = QH * UH + QtH * UtH)
    (hτg : (QtG * UtG).l1OpNorm ≤ τ_g) (hτh : (QtH * UtH).l1OpNorm ≤ τ_h) :
    (df.reconstructG - ptcLGdt df QG * ptcKGdt df UG * (ptcLGdt df QG)ᵀ).l1OpNorm ≤
      τ_g * df.kGd.l1OpNorm *
        (df.toLGd.linftyOpNorm + (m2G : ℝ) * (df.toLGd.l1OpNorm + τ_g)) ∧
    (df.reconstructH - ptcLHdt df QH * ptcKHdt df UH * (ptcLHdt df QH)ᵀ).l1OpNorm ≤
      τ_h * df.kHd.l1OpNorm *
        (df.toLHd.linftyOpNorm + (m2H : ℝ) * (df.toLHd.l1OpNorm + τ_h)) ∧
    (df.reconstructA - ptcL1Adt df QG * ptcKAdt df UG UH * (ptcL2Adt df QH)ᵀ).l1OpNorm ≤
      τ_g * df.kAd.l1OpNorm * df.toL2Ad.linftyOpNorm +
        τ_h * (m2H : ℝ) * (df.toL1Ad.l1OpNorm + τ_g) * df.kAd.l1OpNorm :=
  ⟨ptcG_l1OpNorm_error_le_of_tol df hG hτg,
   ptcH_l1OpNorm_error_le_of_tol df hH hτh,
   ptcA_l1OpNorm_error_le_of_tol df hG hH hτg hτh⟩

end PTCErrorBounds

end Papers.arxiv_2107_11708

end
