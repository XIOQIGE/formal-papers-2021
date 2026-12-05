module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, and
   Yerlan Amanbek, "Inverse properties of a class of seven-diagonal (near) Toeplitz matrices",
   arXiv:2103.09868 (v1), https://arxiv.org/abs/2103.09868. Original paper copyright (c) 2021
   Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2103_09868.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Woodbury Capacitance Inversion and Chebyshev–Lucas Sequences

Section 2 algebraic preliminaries for Kurmanbek, Erlangga, and Amanbek (*"Inverse properties of a
class of seven-diagonal (near) Toeplitz matrices"*, `arXiv:2103.09868v1`):

1. **Characteristic root bounds, symmetries, and positivity**: bounds `7 < r₁ < 8` and
   `0 < r₂ < 1`, Vieta identities `r₁ + r₂ = 8` and `r₁ * r₂ = 1`, conjugate decompositions of
   `r₁ ^ k` and `r₂ ^ k`, base values, parity (`gamma (-k) = -gamma k`, `alpha (-k) = alpha k`),
   and positivity of `gamma` and `alpha`.
2. **Low-rank Sherman–Morrison–Woodbury wrappers and `2 × 2` capacitance inversion**: reverse-order
   product inversion for `prodDMat` and `prodDTildeMat`, invertibility equivalence, inverse
   formulas, and determinant factorizations for `B * C + σ • (U * Vᵀ)` over `ℝ`, and determinant
   and entrywise inverse formulas for symmetric centrosymmetric `2 × 2` matrices.
3. **Chebyshev–Lucas recurrences, growth bounds, D'Ocagne identity, and moment sums**: coupled
   first-order recurrences and three-term recurrences for `gamma` and `alpha`, consecutive-ratio
   bounds (`7 ≤ gamma (k + 1) / gamma k` and `4 ≤ ... ≤ 8`), monotonicity, exponential and
   quadratic lower bounds, D'Ocagne's identity, double-index factorization
   `gamma (2 * k) = 2 * gamma k * alpha k`, and closed-form moment sums
   `∑ k ∈ Finset.Icc 1 p, k ^ r * gamma k` for `r ∈ {0, 1, 2, 3}`.

## Main declarations

- `SevenDiagToeplitz.seven_lt_r₁`, `SevenDiagToeplitz.r₁_lt_eight`, `SevenDiagToeplitz.r₁_pos`,
  `SevenDiagToeplitz.r₂_pos`, `SevenDiagToeplitz.r₂_lt_one`, `SevenDiagToeplitz.r₁_add_r₂`,
  `SevenDiagToeplitz.r₁_sub_r₂`, `SevenDiagToeplitz.r₁_mul_r₂`,
  `SevenDiagToeplitz.alpha_eq_half_add`, `SevenDiagToeplitz.r₁_zpow_eq`,
  `SevenDiagToeplitz.r₂_zpow_eq`, `SevenDiagToeplitz.gamma_zero`, `SevenDiagToeplitz.gamma_one`,
  `SevenDiagToeplitz.gamma_two`, `SevenDiagToeplitz.gamma_neg`, `SevenDiagToeplitz.alpha_zero`,
  `SevenDiagToeplitz.alpha_one`, `SevenDiagToeplitz.alpha_neg`,
  `SevenDiagToeplitz.gamma_pos_of_pos`, `SevenDiagToeplitz.alpha_pos`.
- `SevenDiagToeplitz.prodDMat_inv_eq`, `SevenDiagToeplitz.prodDTildeMat_inv_eq`,
  `SevenDiagToeplitz.isUnit_lowRank_iff`, `SevenDiagToeplitz.lowRank_inv_eq`,
  `SevenDiagToeplitz.lowRank_inv_eq_of_isUnit`, `SevenDiagToeplitz.lowRank_inv_eq_one`,
  `SevenDiagToeplitz.lowRank_inv_eq_one_of_isUnit`, `SevenDiagToeplitz.lowRank_det_eq`,
  `SevenDiagToeplitz.lowRank_det_eq_one`, `SevenDiagToeplitz.det_fin_two_eq_sq_sub_sq`,
  `SevenDiagToeplitz.inv_fin_two_apply`, `SevenDiagToeplitz.inv_fin_two_zero_zero`,
  `SevenDiagToeplitz.inv_fin_two_one_one`, `SevenDiagToeplitz.inv_fin_two_zero_one`,
  `SevenDiagToeplitz.inv_fin_two_one_zero`.
- `SevenDiagToeplitz.alpha_rec`, `SevenDiagToeplitz.gamma_rec`,
  `SevenDiagToeplitz.alpha_eq_four_mul_gamma_sub`,
  `SevenDiagToeplitz.alpha_eq_gamma_succ_sub_four_mul`, `SevenDiagToeplitz.gamma_add_sub_two`,
  `SevenDiagToeplitz.gamma_succ_add_pred`, `SevenDiagToeplitz.gamma_nat_add_sub_two`,
  `SevenDiagToeplitz.gamma_nonneg_of_nonneg`, `SevenDiagToeplitz.seven_le_gamma_succ_div`,
  `SevenDiagToeplitz.four_le_gamma_succ_div_and_le_eight`,
  `SevenDiagToeplitz.gamma_strictMono_nonneg`, `SevenDiagToeplitz.gamma_mono_nonneg`,
  `SevenDiagToeplitz.alpha_strictMono_nonneg`, `SevenDiagToeplitz.four_pow_le_gamma_succ`,
  `SevenDiagToeplitz.seven_pow_mul_gamma_le`, `SevenDiagToeplitz.nat_lt_gamma_succ`,
  `SevenDiagToeplitz.sq_succ_add_one_lt_gamma_succ`,
  `SevenDiagToeplitz.gamma_div_gamma_succ_lt_quad`,
  `SevenDiagToeplitz.gamma_div_gamma_succ_le_quad`,
  `SevenDiagToeplitz.gamma_sub_mul_gamma_succ_sub`, `SevenDiagToeplitz.gamma_sub_gamma_sub_two`,
  `SevenDiagToeplitz.alpha_sub_alpha_sub_two`, `SevenDiagToeplitz.alpha_nat_sub_alpha_sub_two`,
  `SevenDiagToeplitz.gamma_two_mul`, `SevenDiagToeplitz.sum_gamma_Icc`,
  `SevenDiagToeplitz.sum_mul_gamma_Icc`, `SevenDiagToeplitz.sum_sq_mul_gamma_Icc`,
  `SevenDiagToeplitz.sum_cube_mul_gamma_Icc`.

## Formalization notes

None in this module; see `Papers/arxiv-2103.09868/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

open scoped ENNReal Matrix NNReal Real

/-! ### 1. Characteristic root bounds, symmetries, and positivity -/

section RootSymmetries

private lemma three_lt_sqrt_fifteen : (3 : ℝ) < √15 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_fifteen_lt_four : √15 < (4 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Strict lower bound `7 < r₁`. -/
theorem seven_lt_r₁ : 7 < r₁ := by rw [r₁_def]; linarith [three_lt_sqrt_fifteen]

/-- Strict upper bound `r₁ < 8`. -/
theorem r₁_lt_eight : r₁ < 8 := by rw [r₁_def]; linarith [sqrt_fifteen_lt_four]

/-- Strict positivity `0 < r₁`. -/
theorem r₁_pos : 0 < r₁ := by linarith [seven_lt_r₁]

/-- Strict positivity `0 < r₂`. -/
theorem r₂_pos : 0 < r₂ := by rw [r₂_def]; linarith [sqrt_fifteen_lt_four]

/-- Strict upper bound `r₂ < 1`. -/
theorem r₂_lt_one : r₂ < 1 := by rw [r₂_def]; linarith [three_lt_sqrt_fifteen]

/-- Vieta sum identity `r₁ + r₂ = 8`. -/
theorem r₁_add_r₂ : r₁ + r₂ = 8 := by rw [r₁_def, r₂_def]; ring

/-- Difference identity `r₁ - r₂ = 2 * √15`. -/
theorem r₁_sub_r₂ : r₁ - r₂ = 2 * √15 := by rw [r₁_def, r₂_def]; ring

/-- Vieta product identity `r₁ * r₂ = 1`. -/
theorem r₁_mul_r₂ : r₁ * r₂ = 1 := by
  rw [r₁_def, r₂_def]
  have h15 : √15 * √15 = 15 := Real.mul_self_sqrt (by norm_num)
  linear_combination -h15

/-- Symmetric representation `alpha k = (r₁ ^ k + r₂ ^ k) / 2`. -/
theorem alpha_eq_half_add (k : ℤ) : alpha k = (r₁ ^ k + r₂ ^ k) / 2 := by
  rw [alpha_def, gamma_def]
  have h15 : √15 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; ring

/-- Decomposition `r₁ ^ k = alpha k + gamma k * √15`. -/
theorem r₁_zpow_eq (k : ℤ) : r₁ ^ k = alpha k + gamma k * √15 := by rw [alpha_def]; ring

/-- Conjugate decomposition `r₂ ^ k = alpha k - gamma k * √15`. -/
theorem r₂_zpow_eq (k : ℤ) : r₂ ^ k = alpha k - gamma k * √15 := by
  rw [alpha_eq_half_add, gamma_def]
  have h15 : √15 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; ring

/-- Evaluation `gamma 0 = 0`. -/
@[simp, grind =] theorem gamma_zero : gamma 0 = 0 := by simp [gamma_def]

/-- Evaluation `gamma 1 = 1`. -/
@[simp, grind =] theorem gamma_one : gamma 1 = 1 := by
  rw [gamma_def, zpow_one, zpow_one, r₁_sub_r₂]
  exact div_self (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- Evaluation `gamma 2 = 8`. -/
@[simp, grind =] theorem gamma_two : gamma 2 = 8 := by
  rw [gamma_def]
  have hsq : r₁ ^ (2 : ℤ) - r₂ ^ (2 : ℤ) = (r₁ + r₂) * (r₁ - r₂) := by norm_cast; ring
  rw [hsq, r₁_add_r₂, r₁_sub_r₂]
  have h15 : √15 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp

private lemma r₁_zpow_neg (k : ℤ) : r₁ ^ (-k) = r₂ ^ k := by
  have hinv : r₁⁻¹ = r₂ := (eq_inv_of_mul_eq_one_left (mul_comm r₁ r₂ ▸ r₁_mul_r₂)).symm
  rw [zpow_neg, ← inv_zpow, hinv]

private lemma r₂_zpow_neg (k : ℤ) : r₂ ^ (-k) = r₁ ^ k := by
  have hinv : r₂⁻¹ = r₁ := (eq_inv_of_mul_eq_one_left r₁_mul_r₂).symm
  rw [zpow_neg, ← inv_zpow, hinv]

/-- Odd symmetry `gamma (-k) = -gamma k` for all `k : ℤ`. -/
theorem gamma_neg (k : ℤ) : gamma (-k) = -gamma k := by
  rw [gamma_def, gamma_def, r₁_zpow_neg, r₂_zpow_neg]; ring

/-- Evaluation `alpha 0 = 1`. -/
@[simp, grind =] theorem alpha_zero : alpha 0 = 1 := by simp [alpha_def]

/-- Evaluation `alpha 1 = 4`. -/
@[simp, grind =] theorem alpha_one : alpha 1 = 4 := by
  rw [alpha_eq_half_add, zpow_one, zpow_one, r₁_add_r₂]; norm_num

/-- Even symmetry `alpha (-k) = alpha k` for all `k : ℤ`. -/
theorem alpha_neg (k : ℤ) : alpha (-k) = alpha k := by
  rw [alpha_eq_half_add, alpha_eq_half_add, r₁_zpow_neg, r₂_zpow_neg, add_comm]

/-- Strict positivity `0 < gamma k` for every positive integer `k > 0`. -/
theorem gamma_pos_of_pos {k : ℤ} (hk : 0 < k) : 0 < gamma k := by
  lift k to ℕ using hk.le
  have hk_ne : k ≠ 0 := by omega
  rw [gamma_def, zpow_natCast, zpow_natCast]
  have hpow : r₂ ^ k < r₁ ^ k :=
    pow_lt_pow_left₀ (by linarith [r₂_lt_one, seven_lt_r₁]) r₂_pos.le hk_ne
  exact div_pos (sub_pos.mpr hpow) (by positivity)

/-- Strict positivity `0 < alpha k` for every integer `k : ℤ`. -/
theorem alpha_pos (k : ℤ) : 0 < alpha k := by
  rw [alpha_eq_half_add]; linarith [zpow_pos r₁_pos k, zpow_pos r₂_pos k]

end RootSymmetries

/-! ### 2. Low-rank Sherman–Morrison–Woodbury wrappers and `2 × 2` capacitance inversion -/

section LowRankWoodbury

private lemma matrix_mul_inv_rev {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) :
    (B * C)⁻¹ = C⁻¹ * B⁻¹ := by
  by_cases hBC : IsUnit (B * C)
  · obtain ⟨hB, hC⟩ := IsUnit.mul_iff.mp hBC
    have hBdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
    have hCdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC
    refine Matrix.inv_eq_right_inv ?_
    calc
      (B * C) * (C⁻¹ * B⁻¹) = B * (C * C⁻¹) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B * B⁻¹ := by rw [Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv B hBdet
  · have hnot : ¬ IsUnit B ∨ ¬ IsUnit C := by
      by_contra! h
      exact hBC (h.1.mul h.2)
    have hBCdet : ¬ IsUnit (B * C).det := fun hd ↦ hBC ((B * C).isUnit_iff_isUnit_det.mpr hd)
    rw [Matrix.nonsing_inv_apply_not_isUnit (B * C) hBCdet]
    rcases hnot with hB | hC
    · have hBdet : ¬ IsUnit B.det := fun hd ↦ hB (B.isUnit_iff_isUnit_det.mpr hd)
      rw [Matrix.nonsing_inv_apply_not_isUnit B hBdet, Matrix.mul_zero]
    · have hCdet : ¬ IsUnit C.det := fun hd ↦ hC (C.isUnit_iff_isUnit_det.mpr hd)
      rw [Matrix.nonsing_inv_apply_not_isUnit C hCdet, Matrix.zero_mul]

/-- Reverse-order inverse factorization `(prodDMat n)⁻¹ = (tridiagCMat n)⁻¹ * (pentadiagBMat n)⁻¹`
for the Toeplitz product `D_n = B_n C_n`. -/
theorem prodDMat_inv_eq (n : ℕ) :
    (prodDMat n)⁻¹ = (tridiagCMat n)⁻¹ * (pentadiagBMat n)⁻¹ :=
  matrix_mul_inv_rev (pentadiagBMat n) (tridiagCMat n)

/-- Reverse-order inverse factorization
`(prodDTildeMat n)⁻¹ = (tridiagCMat n)⁻¹ * (pentadiagBTildeMat n)⁻¹` for `D̃_n = B̃_n C_n`. -/
theorem prodDTildeMat_inv_eq (n : ℕ) :
    (prodDTildeMat n)⁻¹ = (tridiagCMat n)⁻¹ * (pentadiagBTildeMat n)⁻¹ :=
  matrix_mul_inv_rev (pentadiagBTildeMat n) (tridiagCMat n)

/-- When `B` and `C` are invertible `n × n` real matrices, `B * C + σ • (U * Vᵀ)` is invertible if
and only if the `m × m` capacitance matrix `1 + σ • (Vᵀ * (B * C)⁻¹ * U)` is invertible. -/
theorem isUnit_lowRank_iff {n m : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B)
    (hC : IsUnit C) (U V : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) :
    IsUnit (B * C + σ • (U * Vᵀ)) ↔ IsUnit (1 + σ • (Vᵀ * (B * C)⁻¹ * U)) := by
  simpa only [div_one, one_smul] using
    Matrix.isUnit_add_div_smul_mul_iff (A₁ := B * C) U Vᵀ (μ := σ) (d := 1) one_ne_zero (hB.mul hC)

/-- **Sherman–Morrison–Woodbury inverse formula** for a low-rank perturbation `B * C + σ • (U * Vᵀ)`
over `ℝ`, assuming `IsUnit B`, `IsUnit C`, and invertibility of `1 + σ • (Vᵀ * (B * C)⁻¹ * U)`. -/
theorem lowRank_inv_eq {n m : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin m) ℝ} {σ : ℝ} (hB : IsUnit B) (hC : IsUnit C)
    (hM : IsUnit (1 + σ • (Vᵀ * (B * C)⁻¹ * U))) :
    (B * C + σ • (U * Vᵀ))⁻¹ =
      (B * C)⁻¹ - σ • ((B * C)⁻¹ * U * (1 + σ • (Vᵀ * (B * C)⁻¹ * U))⁻¹ * Vᵀ * (B * C)⁻¹) := by
  simpa only [div_one, one_smul] using
    Matrix.woodbury_inv_add_div_smul_mul (A₁ := B * C) (A₂ := U) (A₄ := Vᵀ) (μ := σ) (d := 1)
      one_ne_zero (hB.mul hC) (by simpa only [one_smul] using hM)

/-- **Sherman–Morrison–Woodbury inverse formula** for `B * C + σ • (U * Vᵀ)` over `ℝ`, assuming
`IsUnit B`, `IsUnit C`, and `IsUnit (B * C + σ • (U * Vᵀ))`. -/
theorem lowRank_inv_eq_of_isUnit {n m : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin m) ℝ} {σ : ℝ} (hB : IsUnit B) (hC : IsUnit C)
    (hA : IsUnit (B * C + σ • (U * Vᵀ))) :
    (B * C + σ • (U * Vᵀ))⁻¹ =
      (B * C)⁻¹ - σ • ((B * C)⁻¹ * U * (1 + σ • (Vᵀ * (B * C)⁻¹ * U))⁻¹ * Vᵀ * (B * C)⁻¹) :=
  lowRank_inv_eq hB hC ((isUnit_lowRank_iff hB hC U V σ).mp hA)

/-- Unscaled (`σ = 1`) Sherman–Morrison–Woodbury inverse formula for `B * C + U * Vᵀ`, assuming
invertibility of the capacitance matrix `1 + Vᵀ * (B * C)⁻¹ * U`. -/
theorem lowRank_inv_eq_one {n m : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin m) ℝ} (hB : IsUnit B) (hC : IsUnit C)
    (hM : IsUnit (1 + Vᵀ * (B * C)⁻¹ * U)) :
    (B * C + U * Vᵀ)⁻¹ =
      (B * C)⁻¹ - (B * C)⁻¹ * U * (1 + Vᵀ * (B * C)⁻¹ * U)⁻¹ * Vᵀ * (B * C)⁻¹ := by
  simpa only [one_smul] using lowRank_inv_eq (σ := 1) hB hC (by simpa only [one_smul] using hM)

/-- Unscaled (`σ = 1`) Sherman–Morrison–Woodbury inverse formula for `B * C + U * Vᵀ`, assuming
`IsUnit (B * C + U * Vᵀ)`. -/
theorem lowRank_inv_eq_one_of_isUnit {n m : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin m) ℝ} (hB : IsUnit B) (hC : IsUnit C)
    (hA : IsUnit (B * C + U * Vᵀ)) :
    (B * C + U * Vᵀ)⁻¹ =
      (B * C)⁻¹ - (B * C)⁻¹ * U * (1 + Vᵀ * (B * C)⁻¹ * U)⁻¹ * Vᵀ * (B * C)⁻¹ := by
  simpa only [one_smul] using
    lowRank_inv_eq_of_isUnit (σ := 1) hB hC (by simpa only [one_smul] using hA)

/-- **Matrix determinant factorization** for `B * C + σ • (U * Vᵀ)` valid for every scalar `σ : ℝ`:
`(B * C + σ • (U * Vᵀ)).det = (1 + σ • (Vᵀ * (B * C)⁻¹ * U)).det * B.det * C.det`. -/
theorem lowRank_det_eq {n m : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) (hC : IsUnit C)
    (U V : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) :
    (B * C + σ • (U * Vᵀ)).det = (1 + σ • (Vᵀ * (B * C)⁻¹ * U)).det * B.det * C.det := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [Matrix.det_mul]
  · have hscale :
        (1 : Matrix (Fin m) (Fin m) ℝ) + σ • (Vᵀ * (B * C)⁻¹ * U) =
          σ • (σ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + Vᵀ * (B * C)⁻¹ * U) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul]
    rw [Matrix.det_add_smul_mul_eq_mul_det U Vᵀ hσ (hB.mul hC), hscale, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_mul]
    ring

/-- Unscaled (`σ = 1`) determinant factorization
`(B * C + U * Vᵀ).det = (1 + Vᵀ * (B * C)⁻¹ * U).det * B.det * C.det`. -/
theorem lowRank_det_eq_one {n m : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B)
    (hC : IsUnit C) (U V : Matrix (Fin n) (Fin m) ℝ) :
    (B * C + U * Vᵀ).det = (1 + Vᵀ * (B * C)⁻¹ * U).det * B.det * C.det := by
  simpa only [one_smul] using lowRank_det_eq hB hC U V 1

/-- Determinant formula `M.det = (M 0 0) ^ 2 - (M 0 1) ^ 2` for a `2 × 2` real matrix satisfying
`M 1 1 = M 0 0` and `M 1 0 = M 0 1`. -/
theorem det_fin_two_eq_sq_sub_sq {M : Matrix (Fin 2) (Fin 2) ℝ} (h11 : M 1 1 = M 0 0)
    (h10 : M 1 0 = M 0 1) : M.det = (M 0 0) ^ 2 - (M 0 1) ^ 2 := by
  rw [Matrix.det_fin_two, h11, h10]
  ring

/-- Entrywise inverse formula for a nonsingular `2 × 2` real matrix with `M 1 1 = M 0 0` and
`M 1 0 = M 0 1`. -/
theorem inv_fin_two_apply {M : Matrix (Fin 2) (Fin 2) ℝ} (h11 : M 1 1 = M 0 0)
    (h10 : M 1 0 = M 0 1) (hdet : M.det ≠ 0) (i j : Fin 2) :
    M⁻¹ i j = if i = j then M 0 0 / M.det else -M 0 1 / M.det := by
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b ↦ if a = b then M 0 0 / M.det else -M 0 1 / M.det
  suffices hinv : M⁻¹ = N by exact congr_fun₂ hinv i j
  refine Matrix.inv_eq_right_inv ?_
  have hdet_eq := det_fin_two_eq_sq_sub_sq h11 h10
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp only [N, Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, h11, h10] <;>
    field_simp [hdet] <;>
    linarith [hdet_eq]

/-- Entry `(0, 0)` of `M⁻¹` for a nonsingular `2 × 2` matrix with `M 1 1 = M 0 0` and
`M 1 0 = M 0 1`. -/
theorem inv_fin_two_zero_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h11 : M 1 1 = M 0 0)
    (h10 : M 1 0 = M 0 1) (hdet : M.det ≠ 0) : M⁻¹ 0 0 = M 0 0 / M.det := by
  simpa using inv_fin_two_apply h11 h10 hdet 0 0

/-- Entry `(1, 1)` of `M⁻¹` for a nonsingular `2 × 2` matrix with `M 1 1 = M 0 0` and
`M 1 0 = M 0 1`. -/
theorem inv_fin_two_one_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h11 : M 1 1 = M 0 0)
    (h10 : M 1 0 = M 0 1) (hdet : M.det ≠ 0) : M⁻¹ 1 1 = M 0 0 / M.det := by
  simpa using inv_fin_two_apply h11 h10 hdet 1 1

/-- Entry `(0, 1)` of `M⁻¹` for a nonsingular `2 × 2` matrix with `M 1 1 = M 0 0` and
`M 1 0 = M 0 1`. -/
theorem inv_fin_two_zero_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h11 : M 1 1 = M 0 0)
    (h10 : M 1 0 = M 0 1) (hdet : M.det ≠ 0) : M⁻¹ 0 1 = -M 0 1 / M.det := by
  simpa using inv_fin_two_apply h11 h10 hdet 0 1

/-- Entry `(1, 0)` of `M⁻¹` for a nonsingular `2 × 2` matrix with `M 1 1 = M 0 0` and
`M 1 0 = M 0 1`. -/
theorem inv_fin_two_one_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h11 : M 1 1 = M 0 0)
    (h10 : M 1 0 = M 0 1) (hdet : M.det ≠ 0) : M⁻¹ 1 0 = -M 0 1 / M.det := by
  simpa using inv_fin_two_apply h11 h10 hdet 1 0

end LowRankWoodbury

/-! ### 3. Recurrences, ratio bounds, D'Ocagne identity, and moment sums for `gamma` and `alpha` -/

section ChebyshevRecurrences

/-- Coupled first-order recurrence `alpha k = 4 * alpha (k - 1) + 15 * gamma (k - 1)` for all
`k : ℤ`. -/
theorem alpha_rec (k : ℤ) : alpha k = 4 * alpha (k - 1) + 15 * gamma (k - 1) := by
  have hk : k = k - 1 + 1 := (sub_add_cancel k 1).symm
  rw [alpha_eq_half_add]
  conv_lhs => rw [hk, zpow_add_one₀ r₁_pos.ne', zpow_add_one₀ r₂_pos.ne']
  rw [r₁_zpow_eq (k - 1), r₂_zpow_eq (k - 1), r₁_def, r₂_def]
  have h15 : (√15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  linear_combination gamma (k - 1) * h15

/-- Coupled first-order recurrence `gamma k = alpha (k - 1) + 4 * gamma (k - 1)` for all `k : ℤ`. -/
theorem gamma_rec (k : ℤ) : gamma k = alpha (k - 1) + 4 * gamma (k - 1) := by
  have hk : k = k - 1 + 1 := (sub_add_cancel k 1).symm
  have h15 : √15 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [gamma_def]
  conv_lhs => rw [hk, zpow_add_one₀ r₁_pos.ne', zpow_add_one₀ r₂_pos.ne']
  rw [r₁_zpow_eq (k - 1), r₂_zpow_eq (k - 1), r₁_def, r₂_def]
  field_simp
  ring

/-- Expression `alpha k = 4 * gamma k - gamma (k - 1)` eliminating `alpha (k - 1)` for all
`k : ℤ`. -/
theorem alpha_eq_four_mul_gamma_sub (k : ℤ) : alpha k = 4 * gamma k - gamma (k - 1) := by
  linarith [alpha_rec k, gamma_rec k]

/-- Forward-shifted expression `alpha k = gamma (k + 1) - 4 * gamma k` for all `k : ℤ`. -/
theorem alpha_eq_gamma_succ_sub_four_mul (k : ℤ) : alpha k = gamma (k + 1) - 4 * gamma k := by
  have h := gamma_rec (k + 1); rw [add_sub_cancel_right] at h; linarith

/-- Second-order Chebyshev recurrence `gamma k + gamma (k - 2) = 8 * gamma (k - 1)` for all
`k : ℤ`. -/
theorem gamma_add_sub_two (k : ℤ) : gamma k + gamma (k - 2) = 8 * gamma (k - 1) := by
  have h2 := alpha_eq_four_mul_gamma_sub (k - 1)
  rw [show k - 1 - 1 = k - 2 by ring] at h2
  linarith [gamma_rec k]

/-- Centered three-term recurrence `gamma (k + 1) + gamma (k - 1) = 8 * gamma k` for all `k : ℤ`. -/
theorem gamma_succ_add_pred (k : ℤ) : gamma (k + 1) + gamma (k - 1) = 8 * gamma k := by
  have h := gamma_add_sub_two (k + 1)
  rwa [show k + 1 - 2 = k - 1 by ring, add_sub_cancel_right] at h

/-- Natural-number three-term recurrence `gamma k + gamma (k - 2 : ℕ) = 8 * gamma (k - 1 : ℕ)` for
`2 ≤ k`. -/
theorem gamma_nat_add_sub_two {k : ℕ} (hk : 2 ≤ k) :
    gamma k + gamma (k - 2 : ℕ) = 8 * gamma (k - 1 : ℕ) := by
  rw [show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
  exact gamma_add_sub_two k

/-- Nonnegativity `0 ≤ gamma k` for every nonnegative integer `0 ≤ k`. -/
theorem gamma_nonneg_of_nonneg {k : ℤ} (hk : 0 ≤ k) : 0 ≤ gamma k := by
  rcases hk.eq_or_lt with rfl | hpos
  · simp
  · exact (gamma_pos_of_pos hpos).le

/-- Sharp consecutive-ratio lower bound `7 ≤ gamma ((k : ℤ) + 1) / gamma k` for every `1 ≤ k`. -/
theorem seven_le_gamma_succ_div {k : ℕ} (hk : 1 ≤ k) :
    7 ≤ gamma ((k : ℤ) + 1) / gamma k := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have hm_pos : 0 < gamma m := gamma_pos_of_pos (by omega)
    have hm1_pos : 0 < gamma ((m : ℤ) + 1) := gamma_pos_of_pos (by omega)
    have hmul : 7 * gamma m ≤ gamma ((m : ℤ) + 1) := (le_div_iff₀ hm_pos).mp ih
    have hrec : gamma (((m + 1 : ℕ) : ℤ) + 1) = 8 * gamma ((m : ℤ) + 1) - gamma m := by
      have h := gamma_succ_add_pred ((m : ℤ) + 1)
      have h1 : (m : ℤ) + 1 + 1 = ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [h1, add_sub_cancel_right] at h
      linarith
    rw [Nat.cast_add, Nat.cast_one] at hrec ⊢
    rw [le_div_iff₀ hm1_pos]
    linarith

/-- Consecutive-ratio bounds `4 ≤ gamma ((k : ℤ) + 1) / gamma k ∧ gamma ((k : ℤ) + 1) / gamma k ≤ 8`
for every positive natural number `1 ≤ k`. -/
theorem four_le_gamma_succ_div_and_le_eight {k : ℕ} (hk : 1 ≤ k) :
    4 ≤ gamma ((k : ℤ) + 1) / gamma k ∧ gamma ((k : ℤ) + 1) / gamma k ≤ 8 := by
  refine ⟨le_trans (by norm_num) (seven_le_gamma_succ_div hk), ?_⟩
  have hk_pos : 0 < gamma k := gamma_pos_of_pos (by omega)
  rw [div_le_iff₀ hk_pos]
  have hrec := gamma_succ_add_pred k
  have hprev_nonneg : 0 ≤ gamma ((k : ℤ) - 1) := gamma_nonneg_of_nonneg (by omega)
  linarith

private lemma gamma_lt_gamma_succ_of_nonneg {k : ℤ} (hk : 0 ≤ k) : gamma k < gamma (k + 1) := by
  rcases hk.eq_or_lt with rfl | hpos
  · norm_num
  · lift k to ℕ using hpos.le
    have hk1 : 1 ≤ k := by omega
    have hk_pos : 0 < gamma k := gamma_pos_of_pos (by omega)
    have hmul : 7 * gamma k ≤ gamma ((k : ℤ) + 1) :=
      (le_div_iff₀ hk_pos).mp (seven_le_gamma_succ_div hk1)
    linarith

/-- `gamma` is strictly increasing on nonnegative integers `Set.Ici 0`. -/
theorem gamma_strictMono_nonneg : StrictMonoOn gamma (Set.Ici 0) := by
  intro a ha b hb hab
  obtain ⟨d, hd1, rfl⟩ : ∃ d : ℕ, 1 ≤ d ∧ b = a + d := ⟨(b - a).toNat, by omega, by omega⟩
  clear hb hab
  induction d, hd1 using Nat.le_induction with
  | base => simpa using gamma_lt_gamma_succ_of_nonneg ha
  | succ m hm ih =>
    have ha_m : 0 ≤ a + (m : ℤ) := by have : (0 : ℤ) ≤ a := ha; omega
    rw [show a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 by push_cast; ring]
    exact ih.trans (gamma_lt_gamma_succ_of_nonneg ha_m)

/-- `gamma` is monotone on nonnegative integers `Set.Ici 0`. -/
theorem gamma_mono_nonneg : MonotoneOn gamma (Set.Ici 0) :=
  gamma_strictMono_nonneg.monotoneOn

/-- `alpha` is strictly increasing on nonnegative integers `Set.Ici 0`. -/
theorem alpha_strictMono_nonneg : StrictMonoOn alpha (Set.Ici 0) := by
  have hstep_lt : ∀ {k : ℤ}, 0 ≤ k → alpha k < alpha (k + 1) := fun {k} hk ↦ by
    have hrec := alpha_rec (k + 1); rw [add_sub_cancel_right] at hrec
    linarith [alpha_pos k, gamma_nonneg_of_nonneg hk]
  intro a ha b hb hab
  obtain ⟨d, hd1, rfl⟩ : ∃ d : ℕ, 1 ≤ d ∧ b = a + d := ⟨(b - a).toNat, by omega, by omega⟩
  clear hb hab
  induction d, hd1 using Nat.le_induction with
  | base => simpa using hstep_lt ha
  | succ m hm ih =>
    have ha_m : 0 ≤ a + (m : ℤ) := by have : (0 : ℤ) ≤ a := ha; omega
    rw [show a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 by push_cast; ring]
    exact ih.trans (hstep_lt ha_m)

/-- Exponential lower bound `(4 : ℝ) ^ n ≤ gamma ((n : ℤ) + 1)` for every `n : ℕ`. -/
theorem four_pow_le_gamma_succ (n : ℕ) : (4 : ℝ) ^ n ≤ gamma ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm1_pos : 0 < gamma ((m : ℤ) + 1) := gamma_pos_of_pos (by omega)
    have h7 : 7 * gamma ((m : ℤ) + 1) ≤ gamma (((m + 1 : ℕ) : ℤ) + 1) :=
      (le_div_iff₀ hm1_pos).mp (seven_le_gamma_succ_div (k := m + 1) (by omega))
    rw [pow_succ']
    linarith

/-- Shifted exponential lower bound `(7 : ℝ) ^ d * gamma j ≤ gamma ((j + d : ℕ) : ℤ)` for `1 ≤ j`
and every `d : ℕ`. -/
theorem seven_pow_mul_gamma_le (j d : ℕ) (hj : 1 ≤ j) :
    (7 : ℝ) ^ d * gamma j ≤ gamma ((j + d : ℕ) : ℤ) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hjm_pos : 0 < gamma ((j + m : ℕ) : ℤ) := gamma_pos_of_pos (by omega)
    have h7 : 7 * gamma ((j + m : ℕ) : ℤ) ≤ gamma (((j + m : ℕ) : ℤ) + 1) :=
      (le_div_iff₀ hjm_pos).mp (seven_le_gamma_succ_div (k := j + m) (by omega))
    rw [pow_succ', mul_assoc, show ((j + (m + 1) : ℕ) : ℤ) = ((j + m : ℕ) : ℤ) + 1 by
      push_cast; ring]
    linarith

/-- Strict linear lower bound `(n : ℝ) < gamma ((n : ℤ) + 1)` for every `n : ℕ`. -/
theorem nat_lt_gamma_succ (n : ℕ) : (n : ℝ) < gamma ((n : ℤ) + 1) := by
  refine lt_of_lt_of_le ?_ (four_pow_le_gamma_succ n)
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | k
    · norm_num
    · rw [pow_succ', Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith

/-- Strict quadratic lower bound `((n : ℝ) + 1) ^ 2 + 1 < gamma ((n : ℤ) + 1)` for every `1 ≤ n`. -/
theorem sq_succ_add_one_lt_gamma_succ {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ 2 + 1 < gamma ((n : ℤ) + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1_pos : 0 < gamma ((m : ℤ) + 1) := gamma_pos_of_pos (by omega)
    have h7 : 7 * gamma ((m : ℤ) + 1) ≤ gamma (((m + 1 : ℕ) : ℤ) + 1) :=
      (le_div_iff₀ hm1_pos).mp (seven_le_gamma_succ_div (k := m + 1) (by omega))
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast at h7 ⊢; nlinarith

private lemma add_two_mul_add_three_lt_two_mul_seven_pow {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) + 2) * ((d : ℝ) + 3) < 2 * (7 : ℝ) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [pow_succ']; push_cast; nlinarith

/-- Strict polynomial-over-exponential ratio bound
`gamma j / gamma ((n : ℤ) + 1) < j * (j + 1) / ((n + 2) * (n + 3))` for `1 ≤ j` and `j ≤ n`. -/
theorem gamma_div_gamma_succ_lt_quad {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    gamma j / gamma ((n : ℤ) + 1) <
      (j : ℝ) * ((j : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  let d : ℕ := n + 1 - j
  have hd1 : 1 ≤ d := by omega
  have hjd : j + d = n + 1 := by omega
  have hj_pos : 0 < gamma j := gamma_pos_of_pos (by omega)
  rw [div_lt_div_iff₀ (gamma_pos_of_pos (by omega)) (by positivity)]
  have hexp : (7 : ℝ) ^ d * gamma j ≤ gamma ((n : ℤ) + 1) := by
    simpa [hjd, Nat.cast_add, Nat.cast_one] using seven_pow_mul_gamma_le j d hj
  let a : ℝ := (j : ℝ) - 1
  let b : ℝ := (d : ℝ) - 1
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hn_eq : (n : ℝ) = a + b + 1 := by
    have hcast : ((j + d : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := congrArg Nat.cast hjd
    push_cast at hcast; dsimp [a, b]; linarith
  have hpoly : 2 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤
      (j : ℝ) * ((j : ℝ) + 1) * (((d : ℝ) + 2) * ((d : ℝ) + 3)) := by
    rw [hn_eq, show (j : ℝ) = a + 1 by dsimp [a]; ring, show (d : ℝ) = b + 1 by dsimp [b]; ring]
    have hdiff : (a + 1) * (a + 1 + 1) * ((b + 1 + 2) * (b + 1 + 3)) -
        2 * ((a + b + 1 + 2) * (a + b + 1 + 3)) =
        22 * a + 10 * a ^ 2 + 17 * a * b + 3 * a * b ^ 2 + 7 * a ^ 2 * b + a ^ 2 * b ^ 2 := by ring
    have : 0 ≤ 22 * a + 10 * a ^ 2 + 17 * a * b + 3 * a * b ^ 2 + 7 * a ^ 2 * b + a ^ 2 * b ^ 2 :=
      by positivity
    linarith
  have hlt_exp : ((n : ℝ) + 2) * ((n : ℝ) + 3) < (j : ℝ) * ((j : ℝ) + 1) * (7 : ℝ) ^ d := by
    have hmul_lt := mul_lt_mul_of_pos_left (add_two_mul_add_three_lt_two_mul_seven_pow hd1)
      (by positivity : 0 < (j : ℝ) * ((j : ℝ) + 1))
    linarith
  calc
    gamma j * (((n : ℝ) + 2) * ((n : ℝ) + 3)) <
        gamma j * ((j : ℝ) * ((j : ℝ) + 1) * (7 : ℝ) ^ d) := mul_lt_mul_of_pos_left hlt_exp hj_pos
    _ = (j : ℝ) * ((j : ℝ) + 1) * ((7 : ℝ) ^ d * gamma j) := by ring
    _ ≤ (j : ℝ) * ((j : ℝ) + 1) * gamma ((n : ℤ) + 1) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Polynomial-over-exponential ratio bound
`gamma j / gamma ((n : ℤ) + 1) ≤ j * (j + 1) / ((n + 2) * (n + 3))` for `1 ≤ j` and `j ≤ n`. -/
theorem gamma_div_gamma_succ_le_quad {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    gamma j / gamma ((n : ℤ) + 1) ≤
      (j : ℝ) * ((j : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
  (gamma_div_gamma_succ_lt_quad hj hjn).le

/-- **D'Ocagne's identity** for the Chebyshev–Lucas sequence `gamma`:
`gamma (m + 1 - i) * gamma (i + 1) - gamma (m - i) * gamma i = gamma (m + 1)` for all `m, i : ℤ`. -/
theorem gamma_sub_mul_gamma_succ_sub (m i : ℤ) :
    gamma (m + 1 - i) * gamma (i + 1) - gamma (m - i) * gamma i = gamma (m + 1) := by
  have hshift : ∀ k : ℤ,
      gamma (m + 1 - (k + 1)) * gamma (k + 1 + 1) - gamma (m - (k + 1)) * gamma (k + 1) =
        gamma (m + 1 - k) * gamma (k + 1) - gamma (m - k) * gamma k := fun k ↦ by
    have h1 := gamma_succ_add_pred (k + 1)
    have h2 := gamma_succ_add_pred (m - k)
    rw [show k + 1 - 1 = k by ring] at h1
    rw [show m - k + 1 = m + 1 - k by ring] at h2
    rw [show m + 1 - (k + 1) = m - k by ring, show m - (k + 1) = m - k - 1 by ring]
    linear_combination gamma (m - k) * h1 - gamma (k + 1) * h2
  induction i using Int.induction_on with
  | zero => simp
  | succ k ih => exact (hshift k).trans ih
  | pred k ih =>
    have hk : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    have h := hshift (-(k : ℤ) - 1); rw [hk] at h ⊢
    exact h.symm.trans ih

/-- Two-step difference identity `gamma k - gamma (k - 2) = 2 * alpha (k - 1)` for all `k : ℤ`. -/
theorem gamma_sub_gamma_sub_two (k : ℤ) : gamma k - gamma (k - 2) = 2 * alpha (k - 1) := by
  have h2 := alpha_eq_four_mul_gamma_sub (k - 1)
  rw [show k - 1 - 1 = k - 2 by ring] at h2
  linarith [gamma_rec k]

/-- Companion two-step difference identity `alpha k - alpha (k - 2) = 30 * gamma (k - 1)` for all
`k : ℤ`. -/
theorem alpha_sub_alpha_sub_two (k : ℤ) : alpha k - alpha (k - 2) = 30 * gamma (k - 1) := by
  have h2 := alpha_eq_four_mul_gamma_sub (k - 1)
  have h3 := gamma_rec (k - 1)
  rw [show k - 1 - 1 = k - 2 by ring] at h2 h3
  linarith [alpha_rec k]

/-- Natural-number companion difference `alpha k - alpha (k - 2 : ℕ) = 30 * gamma (k - 1 : ℕ)` for
`2 ≤ k`. -/
theorem alpha_nat_sub_alpha_sub_two {k : ℕ} (hk : 2 ≤ k) :
    alpha k - alpha (k - 2 : ℕ) = 30 * gamma (k - 1 : ℕ) := by
  rw [show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
  exact alpha_sub_alpha_sub_two k

/-- Double-index factorization `gamma (2 * k) = 2 * gamma k * alpha k` for all `k : ℤ`. -/
theorem gamma_two_mul (k : ℤ) : gamma (2 * k) = 2 * gamma k * alpha k := by
  have hdoc := gamma_sub_mul_gamma_succ_sub (2 * k - 1) (k - 1)
  have hdiff := gamma_sub_gamma_sub_two (k + 1)
  rw [show 2 * k - 1 + 1 - (k - 1) = k + 1 by ring, show k - 1 + 1 = k by ring,
    show 2 * k - 1 - (k - 1) = k by ring, show 2 * k - 1 + 1 = 2 * k by ring] at hdoc
  rw [show k + 1 - 2 = k - 1 by ring, add_sub_cancel_right] at hdiff
  linear_combination -hdoc + gamma k * hdiff

private lemma sum_Icc_one_succ (p : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (p + 1), g k) = (∑ k ∈ Finset.Icc 1 p, g k) + g (p + 1) := by
  have hset : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : p + 1 ∉ Finset.Icc 1 p := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma gamma_succ_succ (p : ℕ) :
    gamma ((p : ℤ) + 2) = 8 * gamma ((p : ℤ) + 1) - gamma p := by
  have h := gamma_succ_add_pred ((p : ℤ) + 1)
  rw [show (p : ℤ) + 1 + 1 = (p : ℤ) + 2 by ring, add_sub_cancel_right] at h; linarith

/-- Zeroth-moment closed form
`∑ k ∈ Finset.Icc 1 p, gamma k = (gamma ((p : ℤ) + 1) - gamma p - 1) / 6` for every `p : ℕ`. -/
theorem sum_gamma_Icc (p : ℕ) :
    (∑ k ∈ Finset.Icc 1 p, gamma k) = (gamma ((p : ℤ) + 1) - gamma p - 1) / 6 := by
  induction p with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_succ, ih, show (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 2 by push_cast; ring,
      Nat.cast_add, Nat.cast_one, gamma_succ_succ m]
    ring

/-- First-moment closed form
`∑ k ∈ Finset.Icc 1 p, k * gamma k = (p * gamma ((p : ℤ) + 1) - (p + 1) * gamma p) / 6` for every
`p : ℕ`. -/
theorem sum_mul_gamma_Icc (p : ℕ) :
    (∑ k ∈ Finset.Icc 1 p, (k : ℝ) * gamma k) =
      ((p : ℝ) * gamma ((p : ℤ) + 1) - ((p : ℝ) + 1) * gamma p) / 6 := by
  induction p with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_succ, ih, show (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 2 by push_cast; ring]
    push_cast; rw [gamma_succ_succ m]; ring

/-- Second-moment closed form for `∑ k ∈ Finset.Icc 1 p, (k : ℝ) ^ 2 * gamma k` valid for every
`p : ℕ`. -/
theorem sum_sq_mul_gamma_Icc (p : ℕ) :
    (∑ k ∈ Finset.Icc 1 p, (k : ℝ) ^ 2 * gamma k) =
      ((3 * (p : ℝ) ^ 2 + 1) * gamma ((p : ℤ) + 1) -
        (3 * (p : ℝ) ^ 2 + 6 * (p : ℝ) + 4) * gamma p - 1) / 18 := by
  induction p with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_succ, ih, show (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 2 by push_cast; ring]
    push_cast; rw [gamma_succ_succ m]; ring

/-- Third-moment closed form for `∑ k ∈ Finset.Icc 1 p, (k : ℝ) ^ 3 * gamma k` valid for every
`p : ℕ`. -/
theorem sum_cube_mul_gamma_Icc (p : ℕ) :
    (∑ k ∈ Finset.Icc 1 p, (k : ℝ) ^ 3 * gamma k) =
      (((p : ℝ) ^ 3 + (p : ℝ)) * gamma ((p : ℤ) + 1) -
        ((p : ℝ) ^ 3 + 3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 2) * gamma p) / 6 := by
  induction p with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_succ, ih, show (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 2 by push_cast; ring]
    push_cast; rw [gamma_succ_succ m]; ring

end ChebyshevRecurrences

end Papers.arxiv_2103_09868.SevenDiagToeplitz
