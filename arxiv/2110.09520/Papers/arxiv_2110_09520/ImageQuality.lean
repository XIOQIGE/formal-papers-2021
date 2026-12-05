module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed M. Nagm, Mohamed Torky, Mohammed
   Mahmoud Abo Ghazala, Hosam Eldin Fawzan Sayed, "Image Protection against Forgery and Pixel
   Tampering based on a Triple Hybrid Security Approach", arXiv:2110.09520,
   https://arxiv.org/abs/2110.09520, DOI: https://doi.org/10.1007/978-3-030-31129-2_54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2110_09520.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Image Quality Metrics (Equations 1–5)

This module formalizes the five image quality metrics used in Section 3 (Equations 1–5) of
Ahmed M. Nagm, Mohamed Torky, Mohammed Mahmoud Abo Ghazala, and Hosam Eldin Fawzan Sayed,
*Image Protection against Forgery and Pixel Tampering based on a Triple Hybrid Security Approach*
(`arXiv:2110.09520`, DOI `10.1007/978-3-030-31129-2_54`):

* Mean Absolute Error (`mae`, `matrixMAE`, `rgbMAE`, Eq. 1),
* Mean Square Error (`mse`, `matrixMSE`, `rgbMSE`, Eq. 2),
* Peak Signal-to-Noise Ratio (`psnr`, `rgbPSNR`, Eq. 3),
* Structural Similarity Index (`ssim`, Eq. 4), and
* Universal Image Quality Index (`uiqi`, Eq. 5).

## Main results

* Metric properties and Cauchy–Schwarz inequality `mae_sq_le_mse` (`MAE² ≤ MSE`).
* Exact RGB channel-average decomposition `rgbMAE_eq_avg` and `rgbMSE_eq_avg`.
* Strict antitonicity of `psnr` in `MSE` (`psnr_strictAnti_mse`) and exact power-of-4 scaling
  identity `psnr_scale_pow_four` (`PSNR(R, 4^k · m) = PSNR(R, m) - 20 k log₁₀ 2`).
* Symmetry, boundedness (`|ssim| ≤ 1`, `|uiqi| ≤ 1`), three-factor cancellation
  (`uiqi_eq_simplified`), and uniqueness of the maximum `1` (`ssim_eq_one_iff`, `uiqi_eq_one_iff`)
  for nonnegative signals.
-/

public section

namespace Papers.arxiv_2110_09520

/-- Equation (1): Mean Absolute Error (`MAE`) between paired real-valued observations `x` and `v`
over a finite index type `ι` (Section 3, Eq. (1)). -/
noncomputable def mae {ι : Type*} [Fintype ι] (x v : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |x i - v i|

/-- Equation (2): Mean Square Error (`MSE`) between paired real-valued observations `x` and `v`
over a finite index type `ι` (Section 3, Eq. (2)). -/
noncomputable def mse {ι : Type*} [Fintype ι] (x v : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (x i - v i) ^ 2

/-- Real-valued pixel intensities of an `m × n` 8-bit channel matrix. -/
noncomputable def channelReal {m n : ℕ} (M : Matrix (Fin m) (Fin n) (BitVec 8)) :
    Fin m × Fin n → ℝ :=
  fun p ↦ (M p.1 p.2).toNat

/-- Real-valued 3-channel pixel intensities of an `m × n` RGB image. -/
noncomputable def rgbReal {m n : ℕ} (img : RGBImage m n) :
    Fin 3 × Fin m × Fin n → ℝ
  | (⟨0, _⟩, i, j) => (img.red i j).toNat
  | (⟨1, _⟩, i, j) => (img.green i j).toNat
  | (⟨2, _⟩, i, j) => (img.blue i j).toNat

/-- Channel-level Mean Absolute Error between two `m × n` 8-bit channel matrices (Eq. 1). -/
noncomputable def matrixMAE {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (BitVec 8)) : ℝ :=
  mae (channelReal A) (channelReal B)

/-- Channel-level Mean Square Error between two `m × n` 8-bit channel matrices (Eq. 2). -/
noncomputable def matrixMSE {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (BitVec 8)) : ℝ :=
  mse (channelReal A) (channelReal B)

/-- Full 3-channel RGB Mean Absolute Error between two `m × n` color images (Eq. 1). -/
noncomputable def rgbMAE {m n : ℕ} (img₁ img₂ : RGBImage m n) : ℝ :=
  mae (rgbReal img₁) (rgbReal img₂)

/-- Full 3-channel RGB Mean Square Error between two `m × n` color images (Eq. 2). -/
noncomputable def rgbMSE {m n : ℕ} (img₁ img₂ : RGBImage m n) : ℝ :=
  mse (rgbReal img₁) (rgbReal img₂)

/-- Maximum 8-bit pixel intensity `R = 255` (Section 3, Eq. (3)). -/
def maxPixelVal : ℝ := 255

/-- Equation (3): Peak Signal-to-Noise Ratio (`PSNR`) in decibels for maximum intensity `R` and
Mean Square Error `m` (Section 3, Eq. (3)). -/
noncomputable def psnr (R m : ℝ) : ℝ :=
  10 * Real.logb 10 (R ^ 2 / m)

/-- RGB Peak Signal-to-Noise Ratio between two 8-bit color images (`R = 255`, Eq. 3). -/
noncomputable def rgbPSNR {m n : ℕ} (img₁ img₂ : RGBImage m n) : ℝ :=
  psnr maxPixelVal (rgbMSE img₁ img₂)

/-- Empirical mean `μ_x` of a real-valued signal over a finite index type `ι`. -/
noncomputable def sampleMean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, x i

/-- Empirical variance `σ_x^2` of a real-valued signal over a finite index type `ι`. -/
noncomputable def sampleVar {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (x i - sampleMean x) ^ 2

/-- Empirical covariance `σ_{xv}` of two real-valued signals over a finite index type `ι`. -/
noncomputable def sampleCov {ι : Type*} [Fintype ι] (x v : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (x i - sampleMean x) * (v i - sampleMean v)

/-- Equation (4): Structural Similarity Index (`SSIM`) with stabilizing constants `c₁, c₂`
(Section 3, Eq. (4)). -/
noncomputable def ssim {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (x v : ι → ℝ) : ℝ :=
  ((2 * sampleMean x * sampleMean v + c₁) * (2 * sampleCov x v + c₂)) /
    ((sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) * (sampleVar x + sampleVar v + c₂))

/-- Equation (5): Universal Image Quality Index (`UIQI` / `UIQ`) in the three-factor
correlation–luminance–contrast form (Section 3, Eq. (5)). -/
noncomputable def uiqi {ι : Type*} [Fintype ι] (x v : ι → ℝ) : ℝ :=
  (sampleCov x v / (Real.sqrt (sampleVar x) * Real.sqrt (sampleVar v))) *
    ((2 * sampleMean x * sampleMean v) / (sampleMean x ^ 2 + sampleMean v ^ 2)) *
    ((2 * Real.sqrt (sampleVar x) * Real.sqrt (sampleVar v)) / (sampleVar x + sampleVar v))

/-! ### Mean Absolute Error (Equation 1) -/

/-- `mae` is nonnegative. -/
theorem mae_nonneg {ι : Type*} [Fintype ι] (x v : ι → ℝ) : 0 ≤ mae x v := by
  unfold mae
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `mae` is symmetric. -/
theorem mae_comm {ι : Type*} [Fintype ι] (x v : ι → ℝ) : mae x v = mae v x := by
  unfold mae
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (x i) (v i)

/-- `mae` of a signal with itself is zero. -/
@[simp]
theorem mae_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : mae x x = 0 := by
  simp [mae]

/-- On a nonempty domain, `mae x v = 0` if and only if `x = v`. -/
theorem mae_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (x v : ι → ℝ) :
    mae x v = 0 ↔ x = v := by
  unfold mae
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (1 / (Fintype.card ι : ℝ)) ≠ 0 := one_div_ne_zero hcard.ne'
  rw [mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i)))
  · rintro rfl i _
    simp

/-- Triangle inequality for `mae`. -/
theorem mae_triangle {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    mae x z ≤ mae x y + mae y z := by
  unfold mae
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ abs_sub_le (x i) (y i) (z i)

/-! ### Mean Square Error (Equation 2) and RGB Channel Averages -/

/-- `mse` is nonnegative. -/
theorem mse_nonneg {ι : Type*} [Fintype ι] (x v : ι → ℝ) : 0 ≤ mse x v := by
  unfold mse
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `mse` is symmetric. -/
theorem mse_comm {ι : Type*} [Fintype ι] (x v : ι → ℝ) : mse x v = mse v x := by
  unfold mse
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- `mse` of a signal with itself is zero. -/
@[simp]
theorem mse_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : mse x x = 0 := by
  simp [mse]

/-- On a nonempty domain, `mse x v = 0` if and only if `x = v`. -/
theorem mse_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (x v : ι → ℝ) :
    mse x v = 0 ↔ x = v := by
  unfold mse
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (1 / (Fintype.card ι : ℝ)) ≠ 0 := one_div_ne_zero hcard.ne'
  rw [mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · rintro rfl i _
    simp

/-- Cauchy–Schwarz inequality relating Equations (1) and (2): `MAE(x, v)² ≤ MSE(x, v)`. -/
theorem mae_sq_le_mse {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    mae x v ^ 2 ≤ mse x v := by
  unfold mae mse
  by_cases hcard : Fintype.card ι = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i - v i|)
    have hones : (∑ _i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
    have hsq : (∑ i : ι, |x i - v i| ^ 2) = ∑ i : ι, (x i - v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ sq_abs _
    have hlin : (∑ i : ι, (1 : ℝ) * |x i - v i|) = ∑ i : ι, |x i - v i| := by simp
    rw [hones, hsq, hlin] at hcs
    have hpos2 : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := sq_pos_of_pos hpos
    rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ hpos2]
    calc
      (∑ i : ι, |x i - v i|) ^ 2
          ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (x i - v i) ^ 2 := hcs
      _ = (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, (x i - v i) ^ 2) *
            (Fintype.card ι : ℝ) ^ 2 := by
        field_simp

/-- Channel-level `matrixMAE` expanded as an explicit pixel sum. -/
theorem matrixMAE_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (BitVec 8)) :
    matrixMAE A B =
      (1 / ((m * n : ℕ) : ℝ)) *
        ∑ p : Fin m × Fin n, |((A p.1 p.2).toNat : ℝ) - ((B p.1 p.2).toNat : ℝ)| := by
  simp [matrixMAE, mae, channelReal]

/-- Channel-level `matrixMSE` expanded as an explicit pixel sum. -/
theorem matrixMSE_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (BitVec 8)) :
    matrixMSE A B =
      (1 / ((m * n : ℕ) : ℝ)) *
        ∑ p : Fin m × Fin n, (((A p.1 p.2).toNat : ℝ) - ((B p.1 p.2).toNat : ℝ)) ^ 2 := by
  simp [matrixMSE, mse, channelReal]

/-- Full RGB `mae` equals the arithmetic average of the Red, Green, and Blue channel MAEs. -/
theorem rgbMAE_eq_avg {m n : ℕ} (img₁ img₂ : RGBImage m n) :
    rgbMAE img₁ img₂ =
      (matrixMAE img₁.red img₂.red + matrixMAE img₁.green img₂.green +
        matrixMAE img₁.blue img₂.blue) / 3 := by
  unfold rgbMAE matrixMAE mae
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [rgbReal, channelReal, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- Full RGB `mse` equals the arithmetic average of the Red, Green, and Blue channel MSEs. -/
theorem rgbMSE_eq_avg {m n : ℕ} (img₁ img₂ : RGBImage m n) :
    rgbMSE img₁ img₂ =
      (matrixMSE img₁.red img₂.red + matrixMSE img₁.green img₂.green +
        matrixMSE img₁.blue img₂.blue) / 3 := by
  unfold rgbMSE matrixMSE mse
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [rgbReal, channelReal, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- When Green and Blue channels are unchanged, `rgbMAE` is one third of the Red-channel MAE. -/
theorem rgbMAE_of_green_blue_eq {m n : ℕ} {img₁ img₂ : RGBImage m n}
    (hg : img₁.green = img₂.green) (hb : img₁.blue = img₂.blue) :
    rgbMAE img₁ img₂ = matrixMAE img₁.red img₂.red / 3 := by
  rw [rgbMAE_eq_avg, hg, hb]
  simp [matrixMAE]

/-- When Green and Blue channels are unchanged, `rgbMSE` is one third of the Red-channel MSE. -/
theorem rgbMSE_of_green_blue_eq {m n : ℕ} {img₁ img₂ : RGBImage m n}
    (hg : img₁.green = img₂.green) (hb : img₁.blue = img₂.blue) :
    rgbMSE img₁ img₂ = matrixMSE img₁.red img₂.red / 3 := by
  rw [rgbMSE_eq_avg, hg, hb]
  simp [matrixMSE]

/-- Nonnegativity of `rgbMAE`. -/
theorem rgbMAE_nonneg {m n : ℕ} (img₁ img₂ : RGBImage m n) : 0 ≤ rgbMAE img₁ img₂ :=
  mae_nonneg _ _

/-- Nonnegativity of `rgbMSE`. -/
theorem rgbMSE_nonneg {m n : ℕ} (img₁ img₂ : RGBImage m n) : 0 ≤ rgbMSE img₁ img₂ :=
  mse_nonneg _ _

/-! ### Peak Signal-to-Noise Ratio (Equation 3) -/

/-- `psnr` is strictly decreasing in positive Mean Square Error (`m₁ < m₂ → PSNR m₂ < PSNR m₁`). -/
theorem psnr_strictAnti_mse {R m₁ m₂ : ℝ} (hR : R ≠ 0) (hm₁ : 0 < m₁) (h : m₁ < m₂) :
    psnr R m₂ < psnr R m₁ := by
  unfold psnr
  have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hm₂ : 0 < m₂ := lt_trans hm₁ h
  have hdiv : R ^ 2 / m₂ < R ^ 2 / m₁ := div_lt_div_of_pos_left hR2 hm₁ h
  have hlog : Real.logb 10 (R ^ 2 / m₂) < Real.logb 10 (R ^ 2 / m₁) :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (div_pos hR2 hm₂) hdiv
  linarith

/-- `psnr` is antitone in positive Mean Square Error (`m₁ ≤ m₂ → PSNR m₂ ≤ PSNR m₁`). -/
theorem psnr_anti_mse {R m₁ m₂ : ℝ} (hR : R ≠ 0) (hm₁ : 0 < m₁) (h : m₁ ≤ m₂) :
    psnr R m₂ ≤ psnr R m₁ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (psnr_strictAnti_mse hR hm₁ hlt)

/-- Exact bit-plane PSNR scaling law: multiplying MSE by `4^k` reduces PSNR by exactly
`20 * k * log₁₀ 2` decibels (`≈ 6.0206 · k` dB). -/
theorem psnr_scale_pow_four {R m : ℝ} (hR : R ≠ 0) (hm : 0 < m) (k : ℕ) :
    psnr R ((4 : ℝ) ^ k * m) = psnr R m - 20 * (k : ℝ) * Real.logb 10 2 := by
  unfold psnr
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hdiv : R ^ 2 / ((4 : ℝ) ^ k * m) = (R ^ 2 / m) / (4 : ℝ) ^ k := by
    field_simp
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  rw [hdiv, Real.logb_div (div_ne_zero hR2 hm.ne') h4k, h4eq, Real.logb_pow]
  push_cast
  ring

/-- `rgbPSNR` evaluated in terms of `psnr 255` and `rgbMSE`. -/
theorem rgbPSNR_eq {m n : ℕ} (img₁ img₂ : RGBImage m n) :
    rgbPSNR img₁ img₂ = psnr 255 (rgbMSE img₁ img₂) := by
  rfl

/-- `maxPixelVal` equals `255`. -/
theorem maxPixelVal_eq : maxPixelVal = 255 := by
  rfl

/-- Explicit rational/integer PSNR bracketing from power-of-10 bounds on `(R² / m)^10`. -/
theorem psnr_bounds_of_pow {R m : ℝ} {lo hi : ℕ} (hR : R ≠ 0) (hm : 0 < m)
    (hlo : (10 : ℝ) ^ lo < (R ^ 2 / m) ^ 10) (hhi : (R ^ 2 / m) ^ 10 < (10 : ℝ) ^ hi) :
    (lo : ℝ) < psnr R m ∧ psnr R m < (hi : ℝ) := by
  unfold psnr
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpos : 0 < R ^ 2 / m := div_pos (sq_pos_of_ne_zero hR) hm
  have hpow_pos : 0 < (R ^ 2 / m) ^ 10 := pow_pos hpos 10
  have hlo_pos : (0 : ℝ) < (10 : ℝ) ^ lo := by positivity
  have h1 : Real.logb 10 ((10 : ℝ) ^ lo) < Real.logb 10 ((R ^ 2 / m) ^ 10) :=
    Real.logb_lt_logb h10 hlo_pos hlo
  have h2 : Real.logb 10 ((R ^ 2 / m) ^ 10) < Real.logb 10 ((10 : ℝ) ^ hi) :=
    Real.logb_lt_logb h10 hpow_pos hhi
  rw [Real.logb_pow, Real.logb_self_eq_one h10, mul_one, Real.logb_pow] at h1
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h10, mul_one] at h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-! ### Empirical Mean, Variance, and Covariance -/

/-- `rgbReal` evaluates on channel `0` to the Red pixel intensity. -/
theorem rgbReal_red {m n : ℕ} (img : RGBImage m n) (i : Fin m) (j : Fin n) :
    rgbReal img (⟨0, by decide⟩, i, j) = (img.red i j).toNat := by
  rfl

/-- `rgbReal` evaluates on channel `1` to the Green pixel intensity. -/
theorem rgbReal_green {m n : ℕ} (img : RGBImage m n) (i : Fin m) (j : Fin n) :
    rgbReal img (⟨1, by decide⟩, i, j) = (img.green i j).toNat := by
  rfl

/-- `rgbReal` evaluates on channel `2` to the Blue pixel intensity. -/
theorem rgbReal_blue {m n : ℕ} (img : RGBImage m n) (i : Fin m) (j : Fin n) :
    rgbReal img (⟨2, by decide⟩, i, j) = (img.blue i j).toNat := by
  rfl

/-- All pixel intensities of an `RGBImage` are nonnegative. -/
theorem rgbReal_nonneg {m n : ℕ} (img : RGBImage m n) (p : Fin 3 × Fin m × Fin n) :
    0 ≤ rgbReal img p := by
  rcases p with ⟨⟨c, hc⟩, i, j⟩
  match c, hc with
  | 0, _ => simp [rgbReal]
  | 1, _ => simp [rgbReal]
  | 2, _ => simp [rgbReal]

/-- Empirical mean of a nonnegative signal is nonnegative. -/
theorem sampleMean_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ sampleMean x := by
  unfold sampleMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hx i)

/-- Empirical mean of a nonnegative signal with at least one positive entry is strictly positive. -/
theorem sampleMean_pos_of_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {i₀ : ι} (hpos : 0 < x i₀) :
    0 < sampleMean x := by
  unfold sampleMean
  have hne : Nonempty ι := ⟨i₀⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ i : ι, x i :=
    Finset.sum_pos' (fun i _ ↦ hx i) ⟨i₀, Finset.mem_univ i₀, hpos⟩
  exact mul_pos (one_div_pos.mpr hcard) hsum

/-- Empirical variance is nonnegative. -/
theorem sampleVar_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sampleVar x := by
  unfold sampleVar
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical variance of a constant signal is zero. -/
@[simp]
theorem sampleVar_const {ι : Type*} [Fintype ι] (c : ℝ) :
    sampleVar (fun _ : ι ↦ c) = 0 := by
  by_cases hcard : Fintype.card ι = 0
  · simp [sampleVar, hcard]
  · have hmean : sampleMean (fun _ : ι ↦ c) = c := by
      unfold sampleMean
      have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hne]
    unfold sampleVar
    rw [hmean]
    simp

/-- Any non-constant signal (`x i ≠ x j`) has strictly positive empirical variance. -/
theorem sampleVar_pos_of_ne {ι : Type*} [Fintype ι] {x : ι → ℝ} {i j : ι} (hne : x i ≠ x j) :
    0 < sampleVar x := by
  by_contra hle
  have hvar0 : sampleVar x = 0 := le_antisymm (not_lt.mp hle) (sampleVar_nonneg x)
  have hne' : Nonempty ι := ⟨i⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (1 / (Fintype.card ι : ℝ)) ≠ 0 := one_div_ne_zero hcard.ne'
  unfold sampleVar at hvar0
  rw [mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hvar0
  have hi : x i - sampleMean x = 0 := sq_eq_zero_iff.mp (hvar0 i (Finset.mem_univ i))
  have hj : x j - sampleMean x = 0 := sq_eq_zero_iff.mp (hvar0 j (Finset.mem_univ j))
  exact hne (by linarith)

/-- Empirical covariance is symmetric. -/
theorem sampleCov_comm {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    sampleCov x v = sampleCov v x := by
  unfold sampleCov
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Empirical covariance of a signal with itself equals its empirical variance. -/
@[simp]
theorem sampleCov_self {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleCov x x = sampleVar x := by
  unfold sampleCov sampleVar
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- Quadratic identity for the difference of centered signals:
`σ_x² + σ_v² - 2 σ_{xv} = (1 / |ι|) ∑ ((x_i - μ_x) - (v_i - μ_v))²`. -/
theorem sampleVar_add_sub_two_cov {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    sampleVar x + sampleVar v - 2 * sampleCov x v =
      (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ((x i - sampleMean x) - (v i - sampleMean v)) ^ 2 := by
  unfold sampleVar sampleCov
  have hsum :
      ∑ i : ι, ((x i - sampleMean x) - (v i - sampleMean v)) ^ 2 =
        (∑ i : ι, (x i - sampleMean x) ^ 2) + (∑ i : ι, (v i - sampleMean v) ^ 2) -
          2 * ∑ i : ι, (x i - sampleMean x) * (v i - sampleMean v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- Quadratic identity for the sum of centered signals:
`σ_x² + σ_v² + 2 σ_{xv} = (1 / |ι|) ∑ ((x_i - μ_x) + (v_i - μ_v))²`. -/
theorem sampleVar_add_add_two_cov {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    sampleVar x + sampleVar v + 2 * sampleCov x v =
      (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ((x i - sampleMean x) + (v i - sampleMean v)) ^ 2 := by
  unfold sampleVar sampleCov
  have hsum :
      ∑ i : ι, ((x i - sampleMean x) + (v i - sampleMean v)) ^ 2 =
        (∑ i : ι, (x i - sampleMean x) ^ 2) + (∑ i : ι, (v i - sampleMean v) ^ 2) +
          2 * ∑ i : ι, (x i - sampleMean x) * (v i - sampleMean v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- AM–GM / Cauchy–Schwarz covariance bound: `|2 · σ_{xv}| ≤ σ_x² + σ_v²`. -/
theorem abs_two_mul_sampleCov_le {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    |2 * sampleCov x v| ≤ sampleVar x + sampleVar v := by
  rw [abs_le]
  constructor
  · have h := sampleVar_add_add_two_cov x v
    have hnn : 0 ≤ sampleVar x + sampleVar v + 2 * sampleCov x v := by
      rw [h]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  · have h := sampleVar_add_sub_two_cov x v
    have hnn : 0 ≤ sampleVar x + sampleVar v - 2 * sampleCov x v := by
      rw [h]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- Cauchy–Schwarz inequality for sample covariance: `σ_{xv}² ≤ σ_x² · σ_v²`. -/
theorem sampleCov_sq_le {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    sampleCov x v ^ 2 ≤ sampleVar x * sampleVar v := by
  unfold sampleCov sampleVar
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ x i - sampleMean x) (fun i ↦ v i - sampleMean v)
  have hmul :
      ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (x i - sampleMean x) * (v i - sampleMean v)) ^ 2 =
        (1 / (Fintype.card ι : ℝ)) ^ 2 *
          (∑ i : ι, (x i - sampleMean x) * (v i - sampleMean v)) ^ 2 := by
    ring
  have hrhs :
      ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (x i - sampleMean x) ^ 2) *
        ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (v i - sampleMean v) ^ 2) =
        (1 / (Fintype.card ι : ℝ)) ^ 2 *
          ((∑ i : ι, (x i - sampleMean x) ^ 2) * ∑ i : ι, (v i - sampleMean v) ^ 2) := by
    ring
  rw [hmul, hrhs]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

/-- Equality `2 · σ_{xv} = σ_x² + σ_v²` on a nonempty domain holds iff `x` and `v` have identical
centered profiles. -/
theorem two_mul_sampleCov_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι] (x v : ι → ℝ) :
    2 * sampleCov x v = sampleVar x + sampleVar v ↔
      ∀ i, x i - sampleMean x = v i - sampleMean v := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (1 / (Fintype.card ι : ℝ)) ≠ 0 := one_div_ne_zero hcard.ne'
  constructor
  · intro h i
    have h0 : sampleVar x + sampleVar v - 2 * sampleCov x v = 0 := by linarith
    rw [sampleVar_add_sub_two_cov, mul_eq_zero, or_iff_right hinv,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))
  · intro h
    have h0 : sampleVar x + sampleVar v - 2 * sampleCov x v = 0 := by
      rw [sampleVar_add_sub_two_cov]
      have hzero : ∀ i, ((x i - sampleMean x) - (v i - sampleMean v)) ^ 2 = 0 := by
        intro i
        rw [h i, sub_self, zero_pow (by norm_num)]
      simp [hzero]
    linarith

/-! ### Structural Similarity Index (Equation 4) -/

/-- For positive stabilizing constants `c₁, c₂ > 0`, the `SSIM` denominator is strictly positive. -/
theorem ssim_denom_pos {ι : Type*} [Fintype ι] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x v : ι → ℝ) :
    0 < (sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) * (sampleVar x + sampleVar v + c₂) := by
  have h1 : 0 < sampleMean x ^ 2 + sampleMean v ^ 2 + c₁ := by
    have := sq_nonneg (sampleMean x)
    have := sq_nonneg (sampleMean v)
    linarith
  have h2 : 0 < sampleVar x + sampleVar v + c₂ := by
    have := sampleVar_nonneg x
    have := sampleVar_nonneg v
    linarith
  exact mul_pos h1 h2

/-- `ssim` is symmetric in its two signal arguments. -/
theorem ssim_comm {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (x v : ι → ℝ) :
    ssim c₁ c₂ x v = ssim c₁ c₂ v x := by
  unfold ssim
  rw [sampleCov_comm]
  ring

/-- `ssim` of any signal with itself equals `1` whenever `c₁, c₂ > 0`. -/
theorem ssim_self {ι : Type*} [Fintype ι] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x : ι → ℝ) :
    ssim c₁ c₂ x x = 1 := by
  unfold ssim
  have hden := (ssim_denom_pos hc₁ hc₂ x x).ne'
  rw [sampleCov_self, div_eq_one_iff_eq hden]
  ring

/-- Boundedness of `ssim`: for `c₁, c₂ > 0`, `|ssim c₁ c₂ x v| ≤ 1`. -/
theorem abs_ssim_le_one {ι : Type*} [Fintype ι] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x v : ι → ℝ) :
    |ssim c₁ c₂ x v| ≤ 1 := by
  unfold ssim
  have h1pos : 0 < sampleMean x ^ 2 + sampleMean v ^ 2 + c₁ := by
    have := sq_nonneg (sampleMean x)
    have := sq_nonneg (sampleMean v)
    linarith
  have h2pos : 0 < sampleVar x + sampleVar v + c₂ := by
    have := sampleVar_nonneg x
    have := sampleVar_nonneg v
    linarith
  have hden : 0 < (sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) * (sampleVar x + sampleVar v + c₂) :=
    mul_pos h1pos h2pos
  have habs1 : |2 * sampleMean x * sampleMean v + c₁| ≤
      sampleMean x ^ 2 + sampleMean v ^ 2 + c₁ := by
    rw [abs_le]
    have hsq1 : 0 ≤ (sampleMean x - sampleMean v) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (sampleMean x + sampleMean v) ^ 2 := sq_nonneg _
    constructor <;> nlinarith [hsq1, hsq2]
  have habs2 : |2 * sampleCov x v + c₂| ≤ sampleVar x + sampleVar v + c₂ := by
    have hcov := abs_two_mul_sampleCov_le x v
    rw [abs_le] at hcov ⊢
    constructor <;> linarith
  rw [abs_div, abs_mul, abs_of_pos hden, div_le_one hden]
  exact mul_le_mul habs1 habs2 (abs_nonneg _) h1pos.le

/-- Wang–Bovik–Sheikh–Simoncelli uniqueness theorem for `SSIM`: for nonnegative signals over a
nonempty domain and `c₁, c₂ > 0`, `ssim c₁ c₂ x v = 1` if and only if `x = v`. -/
theorem ssim_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι] {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {x v : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 ≤ v i) :
    ssim c₁ c₂ x v = 1 ↔ x = v := by
  constructor
  · intro h1
    have hmx : 0 ≤ sampleMean x := sampleMean_nonneg hx
    have hmv : 0 ≤ sampleMean v := sampleMean_nonneg hv
    have hd1 : 0 < sampleMean x ^ 2 + sampleMean v ^ 2 + c₁ := by nlinarith
    have hd2 : 0 < sampleVar x + sampleVar v + c₂ := by
      have := sampleVar_nonneg x
      have := sampleVar_nonneg v
      linarith
    have hn1_pos : 0 < 2 * sampleMean x * sampleMean v + c₁ := by nlinarith
    have hn1_le : 2 * sampleMean x * sampleMean v + c₁ ≤
        sampleMean x ^ 2 + sampleMean v ^ 2 + c₁ := by
      have : 0 ≤ (sampleMean x - sampleMean v) ^ 2 := sq_nonneg _
      linarith
    have hn2_le : 2 * sampleCov x v + c₂ ≤ sampleVar x + sampleVar v + c₂ := by
      have hcov := (abs_le.mp (abs_two_mul_sampleCov_le x v)).2
      linarith
    have hprod : (2 * sampleMean x * sampleMean v + c₁) * (2 * sampleCov x v + c₂) =
        (sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) * (sampleVar x + sampleVar v + c₂) := by
      unfold ssim at h1
      exact (div_eq_one_iff_eq (mul_pos hd1 hd2).ne').mp h1
    have hn1_eq : 2 * sampleMean x * sampleMean v + c₁ =
        sampleMean x ^ 2 + sampleMean v ^ 2 + c₁ := by
      by_contra hne
      have hlt : 2 * sampleMean x * sampleMean v + c₁ <
          sampleMean x ^ 2 + sampleMean v ^ 2 + c₁ := lt_of_le_of_ne hn1_le hne
      have hlt_prod :
          (2 * sampleMean x * sampleMean v + c₁) * (2 * sampleCov x v + c₂) <
            (sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) * (sampleVar x + sampleVar v + c₂) := by
        by_cases hn2_pos : 0 < 2 * sampleCov x v + c₂
        · calc
            (2 * sampleMean x * sampleMean v + c₁) * (2 * sampleCov x v + c₂)
                < (sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) * (2 * sampleCov x v + c₂) :=
              mul_lt_mul_of_pos_right hlt hn2_pos
            _ ≤ (sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) *
                  (sampleVar x + sampleVar v + c₂) :=
              mul_le_mul_of_nonneg_left hn2_le hd1.le
        · push Not at hn2_pos
          have hle0 : (2 * sampleMean x * sampleMean v + c₁) * (2 * sampleCov x v + c₂) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hn1_pos.le hn2_pos
          have hposR : 0 < (sampleMean x ^ 2 + sampleMean v ^ 2 + c₁) *
              (sampleVar x + sampleVar v + c₂) := mul_pos hd1 hd2
          linarith
      linarith
    have hmean_eq : sampleMean x = sampleMean v := by
      have hsq : (sampleMean x - sampleMean v) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hn2_eq : 2 * sampleCov x v + c₂ = sampleVar x + sampleVar v + c₂ := by
      rw [hn1_eq] at hprod
      exact mul_left_cancel₀ hd1.ne' hprod
    have hcov_eq : 2 * sampleCov x v = sampleVar x + sampleVar v := by linarith
    have hcent := (two_mul_sampleCov_eq_iff x v).mp hcov_eq
    funext i
    have hi := hcent i
    rw [hmean_eq] at hi
    linarith
  · rintro rfl
    exact ssim_self hc₁ hc₂ x

/-! ### Universal Image Quality Index (Equation 5) -/

/-- When both signals have positive variance, the three-factor Wang–Bovik `UIQI` product (Eq. 5)
simplifies to the `c₁ = c₂ = 0` limit of `SSIM`. -/
theorem uiqi_eq_simplified {ι : Type*} [Fintype ι] {x v : ι → ℝ}
    (hx : 0 < sampleVar x) (hv : 0 < sampleVar v) :
    uiqi x v =
      (4 * sampleCov x v * sampleMean x * sampleMean v) /
        ((sampleMean x ^ 2 + sampleMean v ^ 2) * (sampleVar x + sampleVar v)) := by
  unfold uiqi
  have hsx : Real.sqrt (sampleVar x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsv : Real.sqrt (sampleVar v) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp
  ring

/-- `uiqi` is symmetric in its two signal arguments. -/
theorem uiqi_comm {ι : Type*} [Fintype ι] (x v : ι → ℝ) : uiqi x v = uiqi v x := by
  unfold uiqi
  rw [sampleCov_comm]
  ring

/-- `uiqi` evaluates to `0` whenever the first signal has zero variance. -/
theorem uiqi_of_sampleVar_eq_zero {ι : Type*} [Fintype ι] {x v : ι → ℝ}
    (hx : sampleVar x = 0) : uiqi x v = 0 := by
  unfold uiqi
  simp [hx]

/-- `uiqi` of a non-constant signal with nonzero mean equals `1`. -/
theorem uiqi_self {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hm : sampleMean x ≠ 0) (hv : 0 < sampleVar x) :
    uiqi x x = 1 := by
  rw [uiqi_eq_simplified hv hv, sampleCov_self]
  have hm2 : sampleMean x ^ 2 + sampleMean x ^ 2 ≠ 0 := by positivity
  have hv2 : sampleVar x + sampleVar x ≠ 0 := by linarith
  field_simp [hm2, hv2]
  ring

/-- Universal boundedness of `UIQI`: `|uiqi x v| ≤ 1` for all real signals `x` and `v`. -/
theorem abs_uiqi_le_one {ι : Type*} [Fintype ι] (x v : ι → ℝ) : |uiqi x v| ≤ 1 := by
  by_cases hvar : 0 < sampleVar x ∧ 0 < sampleVar v
  · rw [uiqi_eq_simplified hvar.1 hvar.2]
    have hsplit :
        (4 * sampleCov x v * sampleMean x * sampleMean v) /
          ((sampleMean x ^ 2 + sampleMean v ^ 2) * (sampleVar x + sampleVar v)) =
        ((2 * sampleMean x * sampleMean v) / (sampleMean x ^ 2 + sampleMean v ^ 2)) *
          ((2 * sampleCov x v) / (sampleVar x + sampleVar v)) := by
      rw [div_mul_div_comm]
      ring
    rw [hsplit, abs_mul]
    have h1 : |(2 * sampleMean x * sampleMean v) / (sampleMean x ^ 2 + sampleMean v ^ 2)| ≤ 1 := by
      by_cases hm : sampleMean x ^ 2 + sampleMean v ^ 2 = 0
      · simp [hm]
      · have hmpos : 0 < sampleMean x ^ 2 + sampleMean v ^ 2 :=
          lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hm)
        rw [abs_div, abs_of_pos hmpos, div_le_one hmpos, abs_le]
        have hsq1 : 0 ≤ (sampleMean x - sampleMean v) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (sampleMean x + sampleMean v) ^ 2 := sq_nonneg _
        constructor <;> nlinarith [hsq1, hsq2]
    have h2 : |(2 * sampleCov x v) / (sampleVar x + sampleVar v)| ≤ 1 := by
      have hvpos : 0 < sampleVar x + sampleVar v := add_pos hvar.1 hvar.2
      rw [abs_div, abs_of_pos hvpos, div_le_one hvpos]
      exact abs_two_mul_sampleCov_le x v
    calc
      |(2 * sampleMean x * sampleMean v) / (sampleMean x ^ 2 + sampleMean v ^ 2)| *
          |(2 * sampleCov x v) / (sampleVar x + sampleVar v)|
          ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hzero : Real.sqrt (sampleVar x) * Real.sqrt (sampleVar v) = 0 := by
      by_cases hx0 : sampleVar x = 0
      · simp [hx0]
      · have hxpos : 0 < sampleVar x := lt_of_le_of_ne (sampleVar_nonneg x) (Ne.symm hx0)
        have hv0 : sampleVar v = 0 := by
          by_contra hne
          exact hvar ⟨hxpos, lt_of_le_of_ne (sampleVar_nonneg v) (Ne.symm hne)⟩
        simp [hv0]
    unfold uiqi
    rw [hzero]
    simp

/-- Uniqueness of the `UIQI = 1` maximum for non-constant nonnegative signals with nonzero mean:
`uiqi x v = 1` if and only if `x = v`. -/
theorem uiqi_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι] {x v : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 ≤ v i)
    (hm : 0 < sampleMean x ^ 2 + sampleMean v ^ 2)
    (hvx : 0 < sampleVar x) (hvv : 0 < sampleVar v) :
    uiqi x v = 1 ↔ x = v := by
  constructor
  · intro h1
    rw [uiqi_eq_simplified hvx hvv] at h1
    have hmx : 0 ≤ sampleMean x := sampleMean_nonneg hx
    have hmv : 0 ≤ sampleMean v := sampleMean_nonneg hv
    have hvsum : 0 < sampleVar x + sampleVar v := add_pos hvx hvv
    have hden : 0 < (sampleMean x ^ 2 + sampleMean v ^ 2) * (sampleVar x + sampleVar v) :=
      mul_pos hm hvsum
    have hprod : (2 * sampleMean x * sampleMean v) * (2 * sampleCov x v) =
        (sampleMean x ^ 2 + sampleMean v ^ 2) * (sampleVar x + sampleVar v) := by
      have heq := (div_eq_one_iff_eq hden.ne').mp h1
      linarith
    have hn1_nn : 0 ≤ 2 * sampleMean x * sampleMean v := by nlinarith
    have hn1_le : 2 * sampleMean x * sampleMean v ≤ sampleMean x ^ 2 + sampleMean v ^ 2 := by
      have : 0 ≤ (sampleMean x - sampleMean v) ^ 2 := sq_nonneg _
      linarith
    have hn2_le : 2 * sampleCov x v ≤ sampleVar x + sampleVar v :=
      (abs_le.mp (abs_two_mul_sampleCov_le x v)).2
    have hn1_eq : 2 * sampleMean x * sampleMean v = sampleMean x ^ 2 + sampleMean v ^ 2 := by
      by_contra hne
      have hlt : 2 * sampleMean x * sampleMean v < sampleMean x ^ 2 + sampleMean v ^ 2 :=
        lt_of_le_of_ne hn1_le hne
      by_cases hn2_pos : 0 < 2 * sampleCov x v
      · have : (2 * sampleMean x * sampleMean v) * (2 * sampleCov x v) <
            (sampleMean x ^ 2 + sampleMean v ^ 2) * (sampleVar x + sampleVar v) := by
          calc
            (2 * sampleMean x * sampleMean v) * (2 * sampleCov x v)
                < (sampleMean x ^ 2 + sampleMean v ^ 2) * (2 * sampleCov x v) :=
              mul_lt_mul_of_pos_right hlt hn2_pos
            _ ≤ (sampleMean x ^ 2 + sampleMean v ^ 2) * (sampleVar x + sampleVar v) :=
              mul_le_mul_of_nonneg_left hn2_le hm.le
        linarith
      · push Not at hn2_pos
        have hle0 : (2 * sampleMean x * sampleMean v) * (2 * sampleCov x v) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hn1_nn hn2_pos
        linarith
    have hmean_eq : sampleMean x = sampleMean v := by
      have hsq : (sampleMean x - sampleMean v) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hcov_eq : 2 * sampleCov x v = sampleVar x + sampleVar v := by
      rw [hn1_eq] at hprod
      exact mul_left_cancel₀ hm.ne' hprod
    have hcent := (two_mul_sampleCov_eq_iff x v).mp hcov_eq
    funext i
    have hi := hcent i
    rw [hmean_eq] at hi
    linarith
  · rintro rfl
    have hmx0 : sampleMean x ≠ 0 := by
      intro h0
      rw [h0] at hm
      norm_num at hm
    exact uiqi_self hmx0 hvx

end Papers.arxiv_2110_09520
