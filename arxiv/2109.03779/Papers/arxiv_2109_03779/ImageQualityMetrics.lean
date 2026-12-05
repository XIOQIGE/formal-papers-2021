module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Occorsio, Giuliana Ramella, Woula
   Themistoclakis, "Lagrange-Chebyshev Interpolation for image resizing", arXiv:2109.03779,
   https://arxiv.org/abs/2109.03779. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.FinCases

/-!
# Image Quality Metrics: MSE, PSNR, and SSIM

Formalization of the discrete image quality metrics used in the model analysis of Donatella
Occorsio, Giuliana Ramella, and Woula Themistoclakis, "Lagrange-Chebyshev Interpolation for image
resizing" (`arXiv:2109.03779`), together with their algebraic identities, invariance and
monotonicity properties, bounds, and concrete non-constant witnesses.

## Main declarations

* **Frobenius norm bridges**: `Papers.arxiv_2109_03779.frobeniusNorm_sq_eq_sum_sq`,
  `Papers.arxiv_2109_03779.frobeniusNorm_eq_sqrt_sum_sq`.
* **Gray-level and RGB Mean Squared Error (MSE)**: `Papers.arxiv_2109_03779.mseGray`,
  `Papers.arxiv_2109_03779.mseGray_def`, `Papers.arxiv_2109_03779.mseGray_eq_sum_sq`,
  `Papers.arxiv_2109_03779.mseGray_eq_rootMeanSquareError_sq`,
  `Papers.arxiv_2109_03779.mseGray_nonneg`, `Papers.arxiv_2109_03779.mseGray_self`,
  `Papers.arxiv_2109_03779.mseGray_comm`, `Papers.arxiv_2109_03779.mseGray_eq_zero_iff`,
  `Papers.arxiv_2109_03779.mseRGB`, `Papers.arxiv_2109_03779.mseRGB_def`,
  `Papers.arxiv_2109_03779.mseRGB_eq_sum_sq`,
  `Papers.arxiv_2109_03779.mseRGB_eq_mean_mseGray`,
  `Papers.arxiv_2109_03779.mseRGB_nonneg`, `Papers.arxiv_2109_03779.mseRGB_self`,
  `Papers.arxiv_2109_03779.mseRGB_comm`, `Papers.arxiv_2109_03779.mseRGB_eq_zero_iff`.
* **Peak Signal-to-Noise Ratio (PSNR)**: `Papers.arxiv_2109_03779.psnr`,
  `Papers.arxiv_2109_03779.psnr_def`, `Papers.arxiv_2109_03779.psnr_zero`,
  `Papers.arxiv_2109_03779.psnr_of_pos`, `Papers.arxiv_2109_03779.psnr_anti`,
  `Papers.arxiv_2109_03779.psnrGray`, `Papers.arxiv_2109_03779.psnrGray_def`,
  `Papers.arxiv_2109_03779.psnrGray_self`, `Papers.arxiv_2109_03779.psnrGray_comm`,
  `Papers.arxiv_2109_03779.psnrRGB`, `Papers.arxiv_2109_03779.psnrRGB_def`,
  `Papers.arxiv_2109_03779.psnrRGB_self`, `Papers.arxiv_2109_03779.psnrRGB_comm`.
* **Structural Similarity Index Measurement (SSIM) and YCbCr luma channel**:
  `Papers.arxiv_2109_03779.imageMean`, `Papers.arxiv_2109_03779.imageMean_def`,
  `Papers.arxiv_2109_03779.imageMean_eq_sum`, `Papers.arxiv_2109_03779.imageVar`,
  `Papers.arxiv_2109_03779.imageVar_def`, `Papers.arxiv_2109_03779.imageVar_eq_sum`,
  `Papers.arxiv_2109_03779.imageVar_nonneg`, `Papers.arxiv_2109_03779.imageCov`,
  `Papers.arxiv_2109_03779.imageCov_def`, `Papers.arxiv_2109_03779.imageCov_eq_sum`,
  `Papers.arxiv_2109_03779.imageCov_self`, `Papers.arxiv_2109_03779.imageCov_comm`,
  `Papers.arxiv_2109_03779.ssim`, `Papers.arxiv_2109_03779.ssim_def`,
  `Papers.arxiv_2109_03779.ssimC1`, `Papers.arxiv_2109_03779.ssimC2`,
  `Papers.arxiv_2109_03779.ssimC1_pos`, `Papers.arxiv_2109_03779.ssimC2_pos`,
  `Papers.arxiv_2109_03779.ssim_self`, `Papers.arxiv_2109_03779.ssim_comm`,
  `Papers.arxiv_2109_03779.abs_ssim_le_one`,
  `Papers.arxiv_2109_03779.ssim_lt_one_of_mean_ne`,
  `Papers.arxiv_2109_03779.lumaChannel`, `Papers.arxiv_2109_03779.lumaChannel_def`,
  `Papers.arxiv_2109_03779.lumaChannel_apply`, `Papers.arxiv_2109_03779.ssimRGB`,
  `Papers.arxiv_2109_03779.ssimRGB_def`, `Papers.arxiv_2109_03779.ssimRGB_self`,
  `Papers.arxiv_2109_03779.abs_ssimRGB_le_one`.
* **Concrete witness**: `Papers.arxiv_2109_03779.qualityMetrics_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_03779

open scoped Matrix.Norms.Frobenius

section FrobeniusBridge

/-- The squared Frobenius norm of a real $N \times M$ matrix equals the sum of squares of its
entries. -/
theorem frobeniusNorm_sq_eq_sum_sq {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ‖A‖ ^ 2 = ∑ k : Fin N, ∑ h : Fin M, (A k h) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq A, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  exact (sq (A k h)).symm

/-- The Frobenius norm of a real $N \times M$ matrix equals the square root of the sum of squares
of its entries. -/
theorem frobeniusNorm_eq_sqrt_sum_sq {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ‖A‖ = Real.sqrt (∑ k : Fin N, ∑ h : Fin M, (A k h) ^ 2) := by
  rw [← frobeniusNorm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg A)]

end FrobeniusBridge

section MeanSquaredError

/-- Mean Squared Error (MSE) between two gray-level $N \times M$ images, defined as
$\frac{1}{NM} \|A - B\|_F^2$. -/
noncomputable def mseGray {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ‖A - B‖ ^ 2 / ((N : ℝ) * (M : ℝ))

/-- Definitional expansion of `mseGray`. -/
theorem mseGray_def {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    mseGray A B = ‖A - B‖ ^ 2 / ((N : ℝ) * (M : ℝ)) := rfl

/-- Entrywise sum-of-squares formula for gray-level MSE. -/
theorem mseGray_eq_sum_sq {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    mseGray A B = (∑ k : Fin N, ∑ h : Fin M, (A k h - B k h) ^ 2) / ((N : ℝ) * (M : ℝ)) := by
  rw [mseGray_def, frobeniusNorm_sq_eq_sum_sq]
  simp only [Matrix.sub_apply]

/-- Bridge expressing `mseGray` as the square of `NumericalAnalysis.rootMeanSquareError` over the
product index grid `Fin N × Fin M`. -/
theorem mseGray_eq_rootMeanSquareError_sq {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    mseGray A B =
      NumericalAnalysis.rootMeanSquareError (Function.uncurry A) (Function.uncurry B) ^ 2 := by
  rw [mseGray_eq_sum_sq, NumericalAnalysis.rootMeanSquareError_sq, Fintype.sum_prod_type]
  simp [Function.uncurry, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

/-- Gray-level MSE is always nonnegative. -/
theorem mseGray_nonneg {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ mseGray A B := by
  rw [mseGray_def]
  positivity

/-- Reflexivity: the gray-level MSE of an image with itself vanishes. -/
@[simp, grind =]
theorem mseGray_self {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : mseGray A A = 0 := by
  simp [mseGray_def]

/-- Symmetry of gray-level MSE. -/
theorem mseGray_comm {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    mseGray A B = mseGray B A := by
  rw [mseGray_def, mseGray_def, norm_sub_rev]

/-- Definiteness of gray-level MSE on nonempty $N \times M$ images (`0 < N`, `0 < M`): `mseGray A B`
vanishes if and only if `A = B`. -/
theorem mseGray_eq_zero_iff {N M : ℕ} {A B : Matrix (Fin N) (Fin M) ℝ}
    (hN : 0 < N) (hM : 0 < M) :
    mseGray A B = 0 ↔ A = B := by
  have hden : (N : ℝ) * (M : ℝ) ≠ 0 := by positivity
  rw [mseGray_def, div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Mean Squared Error (MSE) between two 3-channel RGB $N \times M$ images, defined as
$\frac{1}{3NM} \sum_{c=0}^2 \|A_c - B_c\|_F^2$. -/
noncomputable def mseRGB {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  (∑ c : Fin 3, ‖A c - B c‖ ^ 2) / (3 * (N : ℝ) * (M : ℝ))

/-- Definitional expansion of `mseRGB`. -/
theorem mseRGB_def {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    mseRGB A B = (∑ c : Fin 3, ‖A c - B c‖ ^ 2) / (3 * (N : ℝ) * (M : ℝ)) := rfl

/-- Entrywise sum-of-squares formula for RGB MSE. -/
theorem mseRGB_eq_sum_sq {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    mseRGB A B =
      (∑ c : Fin 3, ∑ k : Fin N, ∑ h : Fin M, (A c k h - B c k h) ^ 2) /
        (3 * (N : ℝ) * (M : ℝ)) := by
  rw [mseRGB_def]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [frobeniusNorm_sq_eq_sum_sq]
  simp only [Matrix.sub_apply]

/-- RGB MSE equals the arithmetic mean of the three channel-wise gray-level MSE values. -/
theorem mseRGB_eq_mean_mseGray {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    mseRGB A B = (∑ c : Fin 3, mseGray (A c) (B c)) / 3 := by
  rw [mseRGB_def]
  simp_rw [mseGray_def]
  rw [← Finset.sum_div, div_div, mul_comm ((N : ℝ) * (M : ℝ)) 3, mul_assoc]

/-- RGB MSE is always nonnegative. -/
theorem mseRGB_nonneg {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    0 ≤ mseRGB A B := by
  rw [mseRGB_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

/-- Reflexivity: the RGB MSE of a color image with itself vanishes. -/
@[simp, grind =]
theorem mseRGB_self {N M : ℕ} (A : Fin 3 → Matrix (Fin N) (Fin M) ℝ) : mseRGB A A = 0 := by
  simp [mseRGB_def]

/-- Symmetry of RGB MSE. -/
theorem mseRGB_comm {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    mseRGB A B = mseRGB B A := by
  rw [mseRGB_def, mseRGB_def]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by rw [norm_sub_rev (A c) (B c)]

/-- Definiteness of RGB MSE on nonempty $N \times M$ images (`0 < N`, `0 < M`): `mseRGB A B`
vanishes if and only if `A = B`. -/
theorem mseRGB_eq_zero_iff {N M : ℕ} {A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ}
    (hN : 0 < N) (hM : 0 < M) :
    mseRGB A B = 0 ↔ A = B := by
  rw [mseRGB_eq_mean_mseGray, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ mseGray_nonneg (A c) (B c)]
  simp only [Finset.mem_univ, forall_true_left, mseGray_eq_zero_iff hN hM, funext_iff]

end MeanSquaredError

section PeakSignalToNoiseRatio

/-- Peak Signal-to-Noise Ratio (PSNR) in decibels (with extended value `⊤` when `mse ≤ 0`),
defined by $20 \log_{10}(\mathrm{maxVal} / \sqrt{\mathrm{mse}})$ with default 8-bit peak
`maxVal = 255`. -/
noncomputable def psnr (mse : ℝ) (maxVal : ℝ := 255) : EReal :=
  if mse ≤ 0 then ⊤ else ((20 * Real.logb 10 (maxVal / Real.sqrt mse) : ℝ) : EReal)

/-- Definitional expansion of `psnr`. -/
theorem psnr_def (mse : ℝ) (maxVal : ℝ := 255) :
    psnr mse maxVal =
      if mse ≤ 0 then ⊤ else ((20 * Real.logb 10 (maxVal / Real.sqrt mse) : ℝ) : EReal) := rfl

/-- Zero MSE yields infinite PSNR (`⊤ : EReal`). -/
@[simp, grind =]
theorem psnr_zero (maxVal : ℝ := 255) : psnr 0 maxVal = ⊤ := by
  simp [psnr_def]

/-- Explicit real-valued formula for `psnr` when `0 < mse`. -/
theorem psnr_of_pos {mse : ℝ} (hmse : 0 < mse) (maxVal : ℝ := 255) :
    psnr mse maxVal = ((20 * Real.logb 10 (maxVal / Real.sqrt mse) : ℝ) : EReal) := by
  rw [psnr_def mse maxVal]
  split_ifs with h
  · exact absurd hmse (not_lt_of_ge h)
  · rfl

/-- Antitonicity of PSNR in MSE: for positive peak `maxVal` and positive MSE values `mse₁ ≤ mse₂`,
`psnr mse₂ maxVal ≤ psnr mse₁ maxVal`. -/
theorem psnr_anti {mse₁ mse₂ maxVal : ℝ} (hmax : 0 < maxVal) (hmse₁ : 0 < mse₁)
    (hle : mse₁ ≤ mse₂) :
    psnr mse₂ maxVal ≤ psnr mse₁ maxVal := by
  have hmse₂ : 0 < mse₂ := lt_of_lt_of_le hmse₁ hle
  rw [psnr_of_pos hmse₂ maxVal, psnr_of_pos hmse₁ maxVal, EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpos : 0 < maxVal / Real.sqrt mse₂ := div_pos hmax (Real.sqrt_pos.mpr hmse₂)
  have hdiv : maxVal / Real.sqrt mse₂ ≤ maxVal / Real.sqrt mse₁ :=
    div_le_div_of_nonneg_left hmax.le (Real.sqrt_pos.mpr hmse₁) (Real.sqrt_le_sqrt hle)
  exact Real.logb_le_logb_of_le (by norm_num) hpos hdiv

/-- Peak Signal-to-Noise Ratio (PSNR) between two gray-level $N \times M$ images. -/
noncomputable def psnrGray {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) (maxVal : ℝ := 255) :
    EReal :=
  psnr (mseGray A B) maxVal

/-- Definitional expansion of `psnrGray`. -/
theorem psnrGray_def {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) (maxVal : ℝ := 255) :
    psnrGray A B maxVal = psnr (mseGray A B) maxVal := rfl

/-- Reflexivity: the gray-level PSNR of an image with itself is `⊤`. -/
@[simp, grind =]
theorem psnrGray_self {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (maxVal : ℝ := 255) :
    psnrGray A A maxVal = ⊤ := by
  rw [psnrGray_def A A maxVal, mseGray_self, psnr_zero maxVal]

/-- Symmetry of gray-level PSNR. -/
theorem psnrGray_comm {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) (maxVal : ℝ := 255) :
    psnrGray A B maxVal = psnrGray B A maxVal := by
  rw [psnrGray_def A B maxVal, psnrGray_def B A maxVal, mseGray_comm]

/-- Peak Signal-to-Noise Ratio (PSNR) between two 3-channel RGB $N \times M$ images. -/
noncomputable def psnrRGB {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ)
    (maxVal : ℝ := 255) : EReal :=
  psnr (mseRGB A B) maxVal

/-- Definitional expansion of `psnrRGB`. -/
theorem psnrRGB_def {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) (maxVal : ℝ := 255) :
    psnrRGB A B maxVal = psnr (mseRGB A B) maxVal := rfl

/-- Reflexivity: the RGB PSNR of a color image with itself is `⊤`. -/
@[simp, grind =]
theorem psnrRGB_self {N M : ℕ} (A : Fin 3 → Matrix (Fin N) (Fin M) ℝ) (maxVal : ℝ := 255) :
    psnrRGB A A maxVal = ⊤ := by
  rw [psnrRGB_def A A maxVal, mseRGB_self, psnr_zero maxVal]

/-- Symmetry of RGB PSNR. -/
theorem psnrRGB_comm {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) (maxVal : ℝ := 255) :
    psnrRGB A B maxVal = psnrRGB B A maxVal := by
  rw [psnrRGB_def A B maxVal, psnrRGB_def B A maxVal, mseRGB_comm]

end PeakSignalToNoiseRatio

section StructuralSimilarity

/-- Sample arithmetic mean $\mu(A) = \frac{1}{NM} \sum_{k,h} A_{k,h}$ of a gray-level image. -/
noncomputable def imageMean {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  NumericalAnalysis.meanGridValue (Function.uncurry A)

/-- Definitional expansion of `imageMean`. -/
theorem imageMean_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    imageMean A = NumericalAnalysis.meanGridValue (Function.uncurry A) := rfl

/-- Double-sum formula for `imageMean`. -/
theorem imageMean_eq_sum {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    imageMean A = (∑ k : Fin N, ∑ h : Fin M, A k h) / ((N : ℝ) * (M : ℝ)) := by
  rw [imageMean_def, NumericalAnalysis.meanGridValue_def, Fintype.sum_prod_type]
  simp [Function.uncurry, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

/-- Sample variance $\sigma^2(A) = \frac{1}{NM} \sum_{k,h} (A_{k,h} - \mu(A))^2$ of a gray-level
image. -/
noncomputable def imageVar {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  NumericalAnalysis.meanGridValue (fun kh : Fin N × Fin M ↦ (A kh.1 kh.2 - imageMean A) ^ 2)

/-- Definitional expansion of `imageVar`. -/
theorem imageVar_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    imageVar A =
      NumericalAnalysis.meanGridValue
        (fun kh : Fin N × Fin M ↦ (A kh.1 kh.2 - imageMean A) ^ 2) := rfl

/-- Double-sum formula for `imageVar`. -/
theorem imageVar_eq_sum {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    imageVar A =
      (∑ k : Fin N, ∑ h : Fin M, (A k h - imageMean A) ^ 2) / ((N : ℝ) * (M : ℝ)) := by
  rw [imageVar_def, NumericalAnalysis.meanGridValue_def, Fintype.sum_prod_type]
  simp [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

/-- Sample image variance is always nonnegative. -/
theorem imageVar_nonneg {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ imageVar A :=
  NumericalAnalysis.meanGridValue_nonneg fun _ ↦ sq_nonneg _

/-- Sample covariance $\mathrm{cov}(A, B) = \frac{1}{NM} \sum_{k,h} (A_{k,h} - \mu(A))(B_{k,h} -
\mu(B))$ between two gray-level images. -/
noncomputable def imageCov {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  NumericalAnalysis.meanGridValue
    (fun kh : Fin N × Fin M ↦ (A kh.1 kh.2 - imageMean A) * (B kh.1 kh.2 - imageMean B))

/-- Definitional expansion of `imageCov`. -/
theorem imageCov_def {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    imageCov A B =
      NumericalAnalysis.meanGridValue
        (fun kh : Fin N × Fin M ↦ (A kh.1 kh.2 - imageMean A) * (B kh.1 kh.2 - imageMean B)) := rfl

/-- Double-sum formula for `imageCov`. -/
theorem imageCov_eq_sum {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    imageCov A B =
      (∑ k : Fin N, ∑ h : Fin M, (A k h - imageMean A) * (B k h - imageMean B)) /
        ((N : ℝ) * (M : ℝ)) := by
  rw [imageCov_def, NumericalAnalysis.meanGridValue_def, Fintype.sum_prod_type]
  simp [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

/-- Self-covariance equals variance: `imageCov A A = imageVar A`. -/
@[simp, grind =]
theorem imageCov_self {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : imageCov A A = imageVar A := by
  simp [imageCov_def, imageVar_def, sq]

/-- Symmetry of sample image covariance. -/
theorem imageCov_comm {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    imageCov A B = imageCov B A := by
  rw [imageCov_def, imageCov_def]
  congr 1
  ext kh
  exact mul_comm _ _

/-- Structural Similarity Index Measurement (SSIM) between two gray-level $N \times M$ images with
stabilization constants `c₁, c₂`. -/
noncomputable def ssim (c₁ c₂ : ℝ) {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  (2 * imageMean A * imageMean B + c₁) * (2 * imageCov A B + c₂) /
    ((imageMean A ^ 2 + imageMean B ^ 2 + c₁) * (imageVar A + imageVar B + c₂))

/-- Definitional expansion of `ssim`. -/
theorem ssim_def (c₁ c₂ : ℝ) {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    ssim c₁ c₂ A B =
      (2 * imageMean A * imageMean B + c₁) * (2 * imageCov A B + c₂) /
        ((imageMean A ^ 2 + imageMean B ^ 2 + c₁) * (imageVar A + imageVar B + c₂)) := rfl

/-- Symmetry of gray-level SSIM. -/
theorem ssim_comm (c₁ c₂ : ℝ) {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    ssim c₁ c₂ A B = ssim c₁ c₂ B A := by
  rw [ssim_def, ssim_def, imageCov_comm]
  ring

/-- Standard first SSIM stabilization constant $c_1 = 0.01 \times 255$ for 8-bit images. -/
noncomputable def ssimC1 : ℝ := 0.01 * 255

/-- Standard second SSIM stabilization constant $c_2 = 0.03 \times 255$ for 8-bit images. -/
noncomputable def ssimC2 : ℝ := 0.03 * 255

/-- Positivity of the standard stabilization constant `ssimC1`. -/
theorem ssimC1_pos : 0 < ssimC1 := by norm_num [ssimC1]

/-- Positivity of the standard stabilization constant `ssimC2`. -/
theorem ssimC2_pos : 0 < ssimC2 := by norm_num [ssimC2]

/-- Reflexivity: for positive stabilization constants `c₁, c₂`, `ssim c₁ c₂ A A = 1`. -/
theorem ssim_self {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℝ) :
    ssim c₁ c₂ A A = 1 := by
  have hm : 0 < imageMean A ^ 2 + imageMean A ^ 2 + c₁ := by positivity
  have hv : 0 < imageVar A + imageVar A + c₂ := by
    linarith [imageVar_nonneg A]
  have hden : (imageMean A ^ 2 + imageMean A ^ 2 + c₁) * (imageVar A + imageVar A + c₂) ≠ 0 :=
    (mul_pos hm hv).ne'
  rw [ssim_def, imageCov_self]
  have hnum :
      (2 * imageMean A * imageMean A + c₁) * (2 * imageVar A + c₂) =
        (imageMean A ^ 2 + imageMean A ^ 2 + c₁) * (imageVar A + imageVar A + c₂) := by ring
  rw [hnum, div_self hden]

private lemma two_mul_imageCov_le {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    2 * imageCov A B ≤ imageVar A + imageVar B := by
  set u : Fin N × Fin M → ℝ := fun kh ↦ A kh.1 kh.2 - imageMean A
  set v : Fin N × Fin M → ℝ := fun kh ↦ B kh.1 kh.2 - imageMean B
  have hmono := NumericalAnalysis.meanGridValue_mono
    (u := fun kh ↦ 2 * (u kh * v kh))
    (v := fun kh ↦ u kh ^ 2 + v kh ^ 2)
    fun kh ↦ by rw [← mul_assoc]; exact two_mul_le_add_sq (u kh) (v kh)
  rw [NumericalAnalysis.meanGridValue_const_mul,
    show (fun kh ↦ u kh ^ 2 + v kh ^ 2) = (fun kh ↦ u kh ^ 2) + (fun kh ↦ v kh ^ 2) from rfl,
    NumericalAnalysis.meanGridValue_add] at hmono
  exact hmono

private lemma abs_contrast_factor_le {c₂ : ℝ} (hc₂ : 0 < c₂) {N M : ℕ}
    (A B : Matrix (Fin N) (Fin M) ℝ) :
    |2 * imageCov A B + c₂| ≤ imageVar A + imageVar B + c₂ := by
  have hpos : 2 * imageCov A B ≤ imageVar A + imageVar B := two_mul_imageCov_le A B
  have hneg : -(2 * imageCov A B) ≤ imageVar A + imageVar B := by
    set u : Fin N × Fin M → ℝ := fun kh ↦ A kh.1 kh.2 - imageMean A
    set v : Fin N × Fin M → ℝ := fun kh ↦ B kh.1 kh.2 - imageMean B
    have hmono := NumericalAnalysis.meanGridValue_mono
      (u := fun kh ↦ (-2) * (u kh * v kh))
      (v := fun kh ↦ u kh ^ 2 + v kh ^ 2)
      fun kh ↦ by nlinarith [sq_nonneg (u kh + v kh)]
    rw [NumericalAnalysis.meanGridValue_const_mul,
      show (fun kh ↦ u kh ^ 2 + v kh ^ 2) = (fun kh ↦ u kh ^ 2) + (fun kh ↦ v kh ^ 2) from rfl,
      NumericalAnalysis.meanGridValue_add] at hmono
    have hcov : imageCov A B = NumericalAnalysis.meanGridValue (fun kh ↦ u kh * v kh) := rfl
    have hvarA : imageVar A = NumericalAnalysis.meanGridValue (fun kh ↦ u kh ^ 2) := rfl
    have hvarB : imageVar B = NumericalAnalysis.meanGridValue (fun kh ↦ v kh ^ 2) := rfl
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Upper bound `|ssim c₁ c₂ A B| ≤ 1` for any positive stabilization constants `c₁, c₂`. -/
theorem abs_ssim_le_one {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {N M : ℕ}
    (A B : Matrix (Fin N) (Fin M) ℝ) :
    |ssim c₁ c₂ A B| ≤ 1 := by
  set d₁ : ℝ := imageMean A ^ 2 + imageMean B ^ 2 + c₁
  set d₂ : ℝ := imageVar A + imageVar B + c₂
  have hd₁ : 0 < d₁ := by dsimp only [d₁]; positivity
  have hd₂ : 0 < d₂ := by dsimp only [d₂]; linarith [imageVar_nonneg A, imageVar_nonneg B]
  have hlum : |2 * imageMean A * imageMean B + c₁| ≤ d₁ := by
    dsimp only [d₁]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (imageMean A - imageMean B),
      sq_nonneg (imageMean A + imageMean B)]
  have hcon : |2 * imageCov A B + c₂| ≤ d₂ := abs_contrast_factor_le hc₂ A B
  rw [ssim_def]
  change |(2 * imageMean A * imageMean B + c₁) * (2 * imageCov A B + c₂) / (d₁ * d₂)| ≤ 1
  rw [abs_div, abs_of_pos (mul_pos hd₁ hd₂), div_le_one (mul_pos hd₁ hd₂), abs_mul]
  exact mul_le_mul hlum hcon (abs_nonneg _) hd₁.le

/-- Strict upper bound `ssim c₁ c₂ A B < 1` whenever the two images have distinct arithmetic
means and `c₁, c₂ > 0`. -/
theorem ssim_lt_one_of_mean_ne {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {N M : ℕ}
    {A B : Matrix (Fin N) (Fin M) ℝ} (hmean : imageMean A ≠ imageMean B) :
    ssim c₁ c₂ A B < 1 := by
  set n₁ : ℝ := 2 * imageMean A * imageMean B + c₁
  set n₂ : ℝ := 2 * imageCov A B + c₂
  set d₁ : ℝ := imageMean A ^ 2 + imageMean B ^ 2 + c₁
  set d₂ : ℝ := imageVar A + imageVar B + c₂
  have hd₁ : 0 < d₁ := by dsimp only [d₁]; positivity
  have hd₂ : 0 < d₂ := by dsimp only [d₂]; linarith [imageVar_nonneg A, imageVar_nonneg B]
  have hsq : 0 < (imageMean A - imageMean B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmean)
  have hlum : |n₁| < d₁ := by
    dsimp only [n₁, d₁]
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (imageMean A + imageMean B)]
  have hcon : |n₂| ≤ d₂ := abs_contrast_factor_le hc₂ A B
  have hprod : |n₁ * n₂| < d₁ * d₂ := by
    rw [abs_mul]
    rcases eq_or_ne n₂ 0 with hn₂ | hn₂
    · simp [hn₂, mul_pos hd₁ hd₂]
    · exact (mul_lt_mul_of_pos_right hlum (abs_pos.mpr hn₂)).trans_le
        (mul_le_mul_of_nonneg_left hcon hd₁.le)
  have habs : |ssim c₁ c₂ A B| < 1 := by
    rw [ssim_def]
    change |n₁ * n₂ / (d₁ * d₂)| < 1
    rw [abs_div, abs_of_pos (mul_pos hd₁ hd₂), div_lt_one (mul_pos hd₁ hd₂)]
    exact hprod
  exact (abs_lt.mp habs).2

/-- Luminance (`Y`) channel extracted from a 3-channel RGB image via the ITU-R BT.601 luma
weights `0.299 * R + 0.587 * G + 0.114 * B`. -/
noncomputable def lumaChannel {N M : ℕ} (A : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun k h ↦ 0.299 * A 0 k h + 0.587 * A 1 k h + 0.114 * A 2 k h

/-- Definitional expansion of `lumaChannel`. -/
theorem lumaChannel_def {N M : ℕ} (A : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    lumaChannel A = Matrix.of fun k h ↦ 0.299 * A 0 k h + 0.587 * A 1 k h + 0.114 * A 2 k h :=
  rfl

/-- Entrywise evaluation of `lumaChannel`. -/
@[simp, grind =]
theorem lumaChannel_apply {N M : ℕ} (A : Fin 3 → Matrix (Fin N) (Fin M) ℝ)
    (k : Fin N) (h : Fin M) :
    lumaChannel A k h = 0.299 * A 0 k h + 0.587 * A 1 k h + 0.114 * A 2 k h := rfl

/-- Structural Similarity Index Measurement (SSIM) for 3-channel RGB images, evaluated on their
YCbCr luma (`Y`) channels. -/
noncomputable def ssimRGB (c₁ c₂ : ℝ) {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ssim c₁ c₂ (lumaChannel A) (lumaChannel B)

/-- Definitional expansion of `ssimRGB`. -/
theorem ssimRGB_def (c₁ c₂ : ℝ) {N M : ℕ} (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    ssimRGB c₁ c₂ A B = ssim c₁ c₂ (lumaChannel A) (lumaChannel B) := rfl

/-- Reflexivity: for positive stabilization constants `c₁, c₂`, `ssimRGB c₁ c₂ A A = 1`. -/
theorem ssimRGB_self {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {N M : ℕ}
    (A : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    ssimRGB c₁ c₂ A A = 1 := by
  rw [ssimRGB_def, ssim_self hc₁ hc₂]

/-- Upper bound `|ssimRGB c₁ c₂ A B| ≤ 1` for any positive stabilization constants `c₁, c₂`. -/
theorem abs_ssimRGB_le_one {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {N M : ℕ}
    (A B : Fin 3 → Matrix (Fin N) (Fin M) ℝ) :
    |ssimRGB c₁ c₂ A B| ≤ 1 :=
  abs_ssim_le_one hc₁ hc₂ (lumaChannel A) (lumaChannel B)

end StructuralSimilarity

section Witnesses

/-- Concrete non-vacuity and sharpness witness on non-constant $2 \times 2$ gray-level images:
exhibits distinct non-constant images `A` and `B` with `mseGray A B = 2601 / 4`,
`psnrGray A B = 20`, `ssim ssimC1 ssimC2 A A = 1`, and `ssim ssimC1 ssimC2 A B < 1`. -/
theorem qualityMetrics_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ k₁ h₁ k₂ h₂, A k₁ h₁ ≠ A k₂ h₂) ∧
      (∃ k₁ h₁ k₂ h₂, B k₁ h₁ ≠ B k₂ h₂) ∧
      A ≠ B ∧
      mseGray A B = 2601 / 4 ∧
      psnrGray A B = (20 : EReal) ∧
      ssim ssimC1 ssimC2 A A = 1 ∧
      ssim ssimC1 ssimC2 A B < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 51; 102, 153]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 102, 153]
  have hA_nc : ∃ k₁ h₁ k₂ h₂, A k₁ h₁ ≠ A k₂ h₂ :=
    ⟨0, 0, 0, 1, by norm_num [A]⟩
  have hB_nc : ∃ k₁ h₁ k₂ h₂, B k₁ h₁ ≠ B k₂ h₂ :=
    ⟨0, 0, 1, 0, by norm_num [B]⟩
  have hne : A ≠ B := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A, B] at h01
  have hmse : mseGray A B = 2601 / 4 := by
    rw [mseGray_eq_sum_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    norm_num [A, B]
  have hpsnr : psnrGray A B = (20 : EReal) := by
    rw [psnrGray_def, hmse, psnr_of_pos (by norm_num)]
    have hsqrt : Real.sqrt (2601 / 4) = 51 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51 / 2)]
      norm_num
    have hlog : Real.logb 10 (255 / Real.sqrt (2601 / 4)) = 1 := by
      rw [hsqrt, show (255 : ℝ) / (51 / 2) = 10 by norm_num, Real.logb]
      exact div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
    rw [hlog, mul_one]
    norm_cast
  have hmeanA : imageMean A = 153 / 2 := by
    rw [imageMean_eq_sum, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    norm_num [A]
  have hmeanB : imageMean B = 255 / 4 := by
    rw [imageMean_eq_sum, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    norm_num [B]
  have hssim_lt : ssim ssimC1 ssimC2 A B < 1 :=
    ssim_lt_one_of_mean_ne ssimC1_pos ssimC2_pos (by rw [hmeanA, hmeanB]; norm_num)
  exact ⟨A, B, hA_nc, hB_nc, hne, hmse, hpsnr, ssim_self ssimC1_pos ssimC2_pos A, hssim_lt⟩

end Witnesses

end Papers.arxiv_2109_03779

end
