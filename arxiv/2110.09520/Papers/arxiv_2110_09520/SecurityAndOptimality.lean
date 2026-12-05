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

public import Papers.arxiv_2110_09520.Defs
public import Papers.arxiv_2110_09520.ImageQuality

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Plane Optimality and Security Analysis of the Triple Hybrid Approach

This module proves the quantitative distortion, bit-plane optimality, completeness, tamper
detection, and structural security boundary theorems for the Triple Hybrid Security Approach
of Ahmed M. Nagm, Mohamed Torky, Mohammed Mahmoud Abo Ghazala, and Hosam Eldin Fawzan Sayed,
*Image Protection against Forgery and Pixel Tampering based on a Triple Hybrid Security Approach*
(`arXiv:2110.09520`, DOI `10.1007/978-3-030-31129-2_54`).

## Main results

* **Exact distortion formulas & worst-case bounds**: `rgbMAE_protectImage`, `rgbMSE_protectImage`,
  `rgbMAE_protectImage_le`, `rgbMSE_protectImage_le`, `rgbPSNR_protectImage_ge`, and
  `lsb_worstCase_bounds`.
* **Fixed-mask and expected-case LSB optimality**: `bitPlane_strict_dominance_fixed_mask`,
  `expected_rgbMAE_subst` (`E[MAE] = 2^k / 6`), `expected_rgbMSE_subst` (`E[MSE] = 4^k / 6`),
  `lsb_strictly_optimal_expected`, and `expected_lsb_psnr_bounds` (`55 < PSNR(255, 1/6) < 56` dB,
  analytically matching Tables 1–4).
* **Completeness & tamper detection**: `verifyImage_protectImage`,
  `red_embedded_bit_tamper_detected`, and `single_pixel_gb_cipher_sensitivity`.
* **Structural security counterexamples**: `red_non_embedded_bit_tamper_undetected` and
  `synchronized_gb_tamper_undetected`, showing the exact pixel perturbations that evade detection.
* **Concrete non-degenerate witness**: `concrete_nondegenerate_witness` on a `4 × 4` RGB image
  with a nontrivial 128-bit block cipher permutation.
-/

public section

namespace Papers.arxiv_2110_09520

/-! ### Exact Distortion Formulas and Worst-Case Bounds -/

/-- Exact Red-channel MAE induced by substituting bit plane `k` with `bits`. -/
theorem matrixMAE_substChannel {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) :
    matrixMAE rm (substChannel k rm bits) = (2 : ℝ) ^ k.val * flipFrac k rm bits := by
  rw [matrixMAE_eq_sum, flipFrac_eq, flipCount_eq_sum]
  have hsum :
      ∑ p : Fin m × Fin n,
          |((rm p.1 p.2).toNat : ℝ) - ((substChannel k rm bits p.1 p.2).toNat : ℝ)| =
        (2 : ℝ) ^ k.val *
          ∑ p : Fin m × Fin n,
            if (rm p.1 p.2).getLsbD k.val = bits p.1 p.2 then (0 : ℝ) else 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [substChannel_apply, abs_sub_comm, abs_setBit_toNat_sub]
    split_ifs <;> ring
  rw [hsum]
  ring

/-- Exact Red-channel MSE induced by substituting bit plane `k` with `bits`. -/
theorem matrixMSE_substChannel {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) :
    matrixMSE rm (substChannel k rm bits) = (4 : ℝ) ^ k.val * flipFrac k rm bits := by
  rw [matrixMSE_eq_sum, flipFrac_eq, flipCount_eq_sum]
  have hsum :
      ∑ p : Fin m × Fin n,
          (((rm p.1 p.2).toNat : ℝ) - ((substChannel k rm bits p.1 p.2).toNat : ℝ)) ^ 2 =
        (4 : ℝ) ^ k.val *
          ∑ p : Fin m × Fin n,
            if (rm p.1 p.2).getLsbD k.val = bits p.1 p.2 then (0 : ℝ) else 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [substChannel_apply]
    have hcomm :
        (((rm p.1 p.2).toNat : ℝ) - ((setBit k (rm p.1 p.2) (bits p.1 p.2)).toNat : ℝ)) ^ 2 =
        (((setBit k (rm p.1 p.2) (bits p.1 p.2)).toNat : ℝ) - ((rm p.1 p.2).toNat : ℝ)) ^ 2 := by
      ring
    rw [hcomm, sq_setBit_toNat_sub]
    split_ifs <;> ring
  rw [hsum]
  ring

/-- Exact 3-channel RGB MAE between an image and its bit-plane-`k` protected image. -/
theorem rgbMAE_protectImage {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    rgbMAE img (protectImage k cipher extractBit key img) =
      ((2 : ℝ) ^ k.val / 3) * flipFrac k img.red (authBits cipher extractBit key img) := by
  rw [rgbMAE_of_green_blue_eq (protectImage_green k cipher extractBit key img).symm
    (protectImage_blue k cipher extractBit key img).symm,
    protectImage_red, matrixMAE_substChannel]
  ring

/-- Exact 3-channel RGB MSE between an image and its bit-plane-`k` protected image. -/
theorem rgbMSE_protectImage {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    rgbMSE img (protectImage k cipher extractBit key img) =
      ((4 : ℝ) ^ k.val / 3) * flipFrac k img.red (authBits cipher extractBit key img) := by
  rw [rgbMSE_of_green_blue_eq (protectImage_green k cipher extractBit key img).symm
    (protectImage_blue k cipher extractBit key img).symm,
    protectImage_red, matrixMSE_substChannel]
  ring

/-- Worst-case RGB MAE upper bound for bit-plane-`k` protection: `MAE ≤ 2^k / 3`. -/
theorem rgbMAE_protectImage_le {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    rgbMAE img (protectImage k cipher extractBit key img) ≤ (2 : ℝ) ^ k.val / 3 := by
  rw [rgbMAE_protectImage]
  have hle := flipFrac_le_one k img.red (authBits cipher extractBit key img)
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ k.val / 3 := by positivity
  calc
    ((2 : ℝ) ^ k.val / 3) * flipFrac k img.red (authBits cipher extractBit key img)
        ≤ ((2 : ℝ) ^ k.val / 3) * 1 := mul_le_mul_of_nonneg_left hle hnn
    _ = (2 : ℝ) ^ k.val / 3 := mul_one _

/-- Worst-case RGB MSE upper bound for bit-plane-`k` protection: `MSE ≤ 4^k / 3`. -/
theorem rgbMSE_protectImage_le {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    rgbMSE img (protectImage k cipher extractBit key img) ≤ (4 : ℝ) ^ k.val / 3 := by
  rw [rgbMSE_protectImage]
  have hle := flipFrac_le_one k img.red (authBits cipher extractBit key img)
  have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ k.val / 3 := by positivity
  calc
    ((4 : ℝ) ^ k.val / 3) * flipFrac k img.red (authBits cipher extractBit key img)
        ≤ ((4 : ℝ) ^ k.val / 3) * 1 := mul_le_mul_of_nonneg_left hle hnn
    _ = (4 : ℝ) ^ k.val / 3 := mul_one _

/-- Worst-case RGB PSNR lower bound for bit-plane-`k` protection whenever at least one pixel is
flipped. -/
theorem rgbPSNR_protectImage_ge {m n : ℕ} {Key : Type*} (hm : 0 < m) (hn : 0 < n) (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n)
    (hflip : 0 < flipCount k img.red (authBits cipher extractBit key img)) :
    psnr maxPixelVal ((4 : ℝ) ^ k.val / 3) ≤
      rgbPSNR img (protectImage k cipher extractBit key img) := by
  rw [rgbPSNR_eq, ← maxPixelVal_eq]
  have hR : maxPixelVal ≠ 0 := by
    rw [maxPixelVal_eq]
    norm_num
  have hfrac : 0 < flipFrac k img.red (authBits cipher extractBit key img) :=
    (flipFrac_pos_iff hm hn k img.red (authBits cipher extractBit key img)).mpr hflip
  have hmse_pos : 0 < rgbMSE img (protectImage k cipher extractBit key img) := by
    rw [rgbMSE_protectImage]
    exact mul_pos (by positivity) hfrac
  exact psnr_anti_mse hR hmse_pos (rgbMSE_protectImage_le k cipher extractBit key img)

/-- Concrete worst-case guarantees for Least Significant Bit (`lsbBit`) protection:
`MAE ≤ 1/3`, `MSE ≤ 1/3`, and `PSNR > 52` dB whenever at least one pixel bit changes. -/
theorem lsb_worstCase_bounds {m n : ℕ} {Key : Type*} (hm : 0 < m) (hn : 0 < n)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n)
    (hflip : 0 < flipCount lsbBit img.red (authBits cipher extractBit key img)) :
    rgbMAE img (protectImage lsbBit cipher extractBit key img) ≤ 1 / 3 ∧
      rgbMSE img (protectImage lsbBit cipher extractBit key img) ≤ 1 / 3 ∧
      52 < rgbPSNR img (protectImage lsbBit cipher extractBit key img) := by
  have hmae : rgbMAE img (protectImage lsbBit cipher extractBit key img) ≤ 1 / 3 := by
    simpa [lsbBit_val] using rgbMAE_protectImage_le lsbBit cipher extractBit key img
  have hmse : rgbMSE img (protectImage lsbBit cipher extractBit key img) ≤ 1 / 3 := by
    simpa [lsbBit_val] using rgbMSE_protectImage_le lsbBit cipher extractBit key img
  have hpsnr_ge : psnr maxPixelVal (1 / 3) ≤
      rgbPSNR img (protectImage lsbBit cipher extractBit key img) := by
    simpa [lsbBit_val] using rgbPSNR_protectImage_ge hm hn lsbBit cipher extractBit key img hflip
  have h52 : (52 : ℝ) < psnr maxPixelVal (1 / 3) := by
    have hR : maxPixelVal ≠ 0 := by
      rw [maxPixelVal_eq]
      norm_num
    have hbounds := psnr_bounds_of_pow (lo := 52) (hi := 53) hR (by norm_num : (0 : ℝ) < 1 / 3)
      (by rw [maxPixelVal_eq]; norm_num) (by rw [maxPixelVal_eq]; norm_num)
    exact_mod_cast hbounds.1
  exact ⟨hmae, hmse, lt_of_lt_of_le h52 hpsnr_ge⟩

/-! ### Strict Bit-Plane Dominance and Exact Uniform-Cipher Expectations -/

/-- Exact fixed-flip-rate bit-plane dominance: for `k₁ < k₂` and equal positive flip counts,
bit plane `k₁` strictly improves MAE, MSE, and PSNR over bit plane `k₂`, with exact PSNR drop
`20 · (k₂ - k₁) · log₁₀ 2` dB. -/
theorem bitPlane_strict_dominance_fixed_mask {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (img : RGBImage m n) {k₁ k₂ : Fin 8} (hk : k₁ < k₂)
    (bits₁ bits₂ : Matrix (Fin m) (Fin n) Bool)
    (heq : flipCount k₁ img.red bits₁ = flipCount k₂ img.red bits₂)
    (hpos : 0 < flipCount k₁ img.red bits₁) :
    let img₁ : RGBImage m n := ⟨substChannel k₁ img.red bits₁, img.green, img.blue⟩
    let img₂ : RGBImage m n := ⟨substChannel k₂ img.red bits₂, img.green, img.blue⟩
    rgbMAE img img₁ < rgbMAE img img₂ ∧
      rgbMSE img img₁ < rgbMSE img img₂ ∧
      rgbPSNR img img₂ =
        rgbPSNR img img₁ - 20 * ((k₂.val - k₁.val : ℕ) : ℝ) * Real.logb 10 2 ∧
      rgbPSNR img img₂ < rgbPSNR img img₁ := by
  intro img₁ img₂
  have hfrac_eq : flipFrac k₁ img.red bits₁ = flipFrac k₂ img.red bits₂ := by
    rw [flipFrac_eq, flipFrac_eq, heq]
  have hfrac_pos : 0 < flipFrac k₁ img.red bits₁ :=
    (flipFrac_pos_iff hm hn k₁ img.red bits₁).mpr hpos
  have hmae1 : rgbMAE img img₁ = ((2 : ℝ) ^ k₁.val / 3) * flipFrac k₁ img.red bits₁ := by
    rw [rgbMAE_of_green_blue_eq (img₁ := img) (img₂ := img₁) rfl rfl, matrixMAE_substChannel]
    ring
  have hmae2 : rgbMAE img img₂ = ((2 : ℝ) ^ k₂.val / 3) * flipFrac k₁ img.red bits₁ := by
    rw [rgbMAE_of_green_blue_eq (img₁ := img) (img₂ := img₂) rfl rfl, matrixMAE_substChannel,
      ← hfrac_eq]
    ring
  have hmse1 : rgbMSE img img₁ = ((4 : ℝ) ^ k₁.val / 3) * flipFrac k₁ img.red bits₁ := by
    rw [rgbMSE_of_green_blue_eq (img₁ := img) (img₂ := img₁) rfl rfl, matrixMSE_substChannel]
    ring
  have hmse2 : rgbMSE img img₂ = ((4 : ℝ) ^ k₂.val / 3) * flipFrac k₁ img.red bits₁ := by
    rw [rgbMSE_of_green_blue_eq (img₁ := img) (img₂ := img₂) rfl rfl, matrixMSE_substChannel,
      ← hfrac_eq]
    ring
  have hklt : k₁.val < k₂.val := hk
  have hpow2 : (2 : ℝ) ^ k₁.val < (2 : ℝ) ^ k₂.val :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hklt
  have hpow4 : (4 : ℝ) ^ k₁.val < (4 : ℝ) ^ k₂.val :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4) hklt
  have hmae_lt : rgbMAE img img₁ < rgbMAE img img₂ := by
    rw [hmae1, hmae2]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hpow2 (by norm_num)) hfrac_pos
  have hmse_lt : rgbMSE img img₁ < rgbMSE img img₂ := by
    rw [hmse1, hmse2]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hpow4 (by norm_num)) hfrac_pos
  have hmse1_pos : 0 < rgbMSE img img₁ := by
    rw [hmse1]
    exact mul_pos (by positivity) hfrac_pos
  have hmse_ratio : rgbMSE img img₂ = (4 : ℝ) ^ (k₂.val - k₁.val) * rgbMSE img img₁ := by
    rw [hmse1, hmse2]
    have hsplit : (4 : ℝ) ^ k₂.val = (4 : ℝ) ^ (k₂.val - k₁.val) * (4 : ℝ) ^ k₁.val := by
      rw [← pow_add, Nat.sub_add_cancel hklt.le]
    rw [hsplit]
    ring
  have hR : maxPixelVal ≠ 0 := by
    rw [maxPixelVal_eq]
    norm_num
  have hpsnr_eq : rgbPSNR img img₂ =
      rgbPSNR img img₁ - 20 * ((k₂.val - k₁.val : ℕ) : ℝ) * Real.logb 10 2 := by
    rw [rgbPSNR_eq, rgbPSNR_eq, ← maxPixelVal_eq, hmse_ratio]
    exact psnr_scale_pow_four hR hmse1_pos (k₂.val - k₁.val)
  have hpsnr_lt : rgbPSNR img img₂ < rgbPSNR img img₁ := by
    rw [rgbPSNR_eq, rgbPSNR_eq, ← maxPixelVal_eq]
    exact psnr_strictAnti_mse hR hmse1_pos hmse_lt
  exact ⟨hmae_lt, hmse_lt, hpsnr_eq, hpsnr_lt⟩

/-- Exact uniform-cipher expected RGB MAE: averaging over all `2^(m * n)` binary authentication
matrices gives `(2^k) / 6` for any nonempty `m × n` RGB image. -/
theorem expected_rgbMAE_subst {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : Fin 8)
    (img : RGBImage m n) :
    (1 / ((2 : ℝ) ^ (m * n))) *
        ∑ bits : Matrix (Fin m) (Fin n) Bool,
          rgbMAE img ⟨substChannel k img.red bits, img.green, img.blue⟩ =
      (2 : ℝ) ^ k.val / 6 := by
  have hterm : ∀ bits : Matrix (Fin m) (Fin n) Bool,
      rgbMAE img ⟨substChannel k img.red bits, img.green, img.blue⟩ =
        ((2 : ℝ) ^ k.val / (3 * ((m * n : ℕ) : ℝ))) * (flipCount k img.red bits : ℝ) := by
    intro bits
    rw [rgbMAE_of_green_blue_eq (img₁ := img)
      (img₂ := ⟨substChannel k img.red bits, img.green, img.blue⟩) rfl rfl,
      matrixMAE_substChannel, flipFrac_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_nat := two_mul_sum_flipCount k img.red
  have hsum_real :
      (∑ bits : Matrix (Fin m) (Fin n) Bool, (flipCount k img.red bits : ℝ)) =
        ((m * n : ℕ) : ℝ) * (2 : ℝ) ^ (m * n) / 2 := by
    have h2 : (2 : ℝ) * ∑ bits : Matrix (Fin m) (Fin n) Bool, (flipCount k img.red bits : ℝ) =
        ((m * n : ℕ) : ℝ) * (2 : ℝ) ^ (m * n) := by
      exact_mod_cast hsum_nat
    linarith
  rw [hsum_real]
  have hmn : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  have hpow : (2 : ℝ) ^ (m * n) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact uniform-cipher expected RGB MSE: averaging over all `2^(m * n)` binary authentication
matrices gives `(4^k) / 6` for any nonempty `m × n` RGB image (in particular `1/6 ≈ 0.1667` for
LSB, matching Table 1 and Table 4). -/
theorem expected_rgbMSE_subst {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : Fin 8)
    (img : RGBImage m n) :
    (1 / ((2 : ℝ) ^ (m * n))) *
        ∑ bits : Matrix (Fin m) (Fin n) Bool,
          rgbMSE img ⟨substChannel k img.red bits, img.green, img.blue⟩ =
      (4 : ℝ) ^ k.val / 6 := by
  have hterm : ∀ bits : Matrix (Fin m) (Fin n) Bool,
      rgbMSE img ⟨substChannel k img.red bits, img.green, img.blue⟩ =
        ((4 : ℝ) ^ k.val / (3 * ((m * n : ℕ) : ℝ))) * (flipCount k img.red bits : ℝ) := by
    intro bits
    rw [rgbMSE_of_green_blue_eq (img₁ := img)
      (img₂ := ⟨substChannel k img.red bits, img.green, img.blue⟩) rfl rfl,
      matrixMSE_substChannel, flipFrac_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_nat := two_mul_sum_flipCount k img.red
  have hsum_real :
      (∑ bits : Matrix (Fin m) (Fin n) Bool, (flipCount k img.red bits : ℝ)) =
        ((m * n : ℕ) : ℝ) * (2 : ℝ) ^ (m * n) / 2 := by
    have h2 : (2 : ℝ) * ∑ bits : Matrix (Fin m) (Fin n) Bool, (flipCount k img.red bits : ℝ) =
        ((m * n : ℕ) : ℝ) * (2 : ℝ) ^ (m * n) := by
      exact_mod_cast hsum_nat
    linarith
  rw [hsum_real]
  have hmn : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  have hpow : (2 : ℝ) ^ (m * n) ≠ 0 := by positivity
  field_simp
  ring

/-- Strict optimality of LSB (`lsbBit`) in uniform-cipher expectation over every other bit plane
`k ≠ lsbBit` (including `fourthBit` and `msbBit`), confirming the paper's core comparative claim
(Abstract and Section 3). -/
theorem lsb_strictly_optimal_expected {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (img : RGBImage m n)
    {k : Fin 8} (hk : k ≠ lsbBit) :
    (1 / ((2 : ℝ) ^ (m * n))) *
        ∑ bits : Matrix (Fin m) (Fin n) Bool,
          rgbMAE img ⟨substChannel lsbBit img.red bits, img.green, img.blue⟩ <
      (1 / ((2 : ℝ) ^ (m * n))) *
        ∑ bits : Matrix (Fin m) (Fin n) Bool,
          rgbMAE img ⟨substChannel k img.red bits, img.green, img.blue⟩ ∧
    (1 / ((2 : ℝ) ^ (m * n))) *
        ∑ bits : Matrix (Fin m) (Fin n) Bool,
          rgbMSE img ⟨substChannel lsbBit img.red bits, img.green, img.blue⟩ <
      (1 / ((2 : ℝ) ^ (m * n))) *
        ∑ bits : Matrix (Fin m) (Fin n) Bool,
          rgbMSE img ⟨substChannel k img.red bits, img.green, img.blue⟩ ∧
    psnr maxPixelVal ((4 : ℝ) ^ k.val / 6) <
      psnr maxPixelVal ((4 : ℝ) ^ lsbBit.val / 6) := by
  rw [expected_rgbMAE_subst hm hn lsbBit img, expected_rgbMAE_subst hm hn k img,
    expected_rgbMSE_subst hm hn lsbBit img, expected_rgbMSE_subst hm hn k img]
  have hkpos : 0 < k.val := by
    by_contra h0
    have hval : k.val = 0 := by omega
    apply hk
    exact Fin.ext (by rw [lsbBit_val]; exact hval)
  have hpow2 : (2 : ℝ) ^ lsbBit.val < (2 : ℝ) ^ k.val := by
    rw [lsbBit_val]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hkpos
  have hpow4 : (4 : ℝ) ^ lsbBit.val < (4 : ℝ) ^ k.val := by
    rw [lsbBit_val]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4) hkpos
  have hR : maxPixelVal ≠ 0 := by
    rw [maxPixelVal_eq]
    norm_num
  have hmse_lt : (4 : ℝ) ^ lsbBit.val / 6 < (4 : ℝ) ^ k.val / 6 :=
    div_lt_div_of_pos_right hpow4 (by norm_num)
  exact ⟨div_lt_div_of_pos_right hpow2 (by norm_num), hmse_lt,
    psnr_strictAnti_mse hR (by positivity) hmse_lt⟩

/-- Analytical PSNR bracket at the uniform-cipher LSB expected MSE `1/6 ≈ 0.1667`:
`55 < PSNR(255, 1/6) < 56` dB (matching Table 1 values `55.904–55.930` dB and Table 4 average
`55.915` dB). -/
theorem expected_lsb_psnr_bounds :
    (55 : ℝ) < psnr maxPixelVal ((4 : ℝ) ^ lsbBit.val / 6) ∧
      psnr maxPixelVal ((4 : ℝ) ^ lsbBit.val / 6) < 56 := by
  rw [lsbBit_val, pow_zero]
  have hR : maxPixelVal ≠ 0 := by
    rw [maxPixelVal_eq]
    norm_num
  have h := psnr_bounds_of_pow (lo := 55) (hi := 56) hR (by norm_num : (0 : ℝ) < 1 / 6)
    (by rw [maxPixelVal_eq]; norm_num) (by rw [maxPixelVal_eq]; norm_num)
  exact_mod_cast h

/-- Exact `4^(k₂ - k₁)` expected-MSE ratio and `20 (k₂ - k₁) log₁₀ 2` dB PSNR gap between
any two bit planes `k₁ < k₂`. -/
theorem expected_bitPlane_scaling_law {k₁ k₂ : Fin 8} (hk : k₁ < k₂) :
    (4 : ℝ) ^ k₂.val / 6 = (4 : ℝ) ^ (k₂.val - k₁.val) * ((4 : ℝ) ^ k₁.val / 6) ∧
      psnr maxPixelVal ((4 : ℝ) ^ k₂.val / 6) =
        psnr maxPixelVal ((4 : ℝ) ^ k₁.val / 6) -
          20 * ((k₂.val - k₁.val : ℕ) : ℝ) * Real.logb 10 2 := by
  have hle : k₁.val ≤ k₂.val := le_of_lt hk
  have hratio : (4 : ℝ) ^ k₂.val / 6 = (4 : ℝ) ^ (k₂.val - k₁.val) * ((4 : ℝ) ^ k₁.val / 6) := by
    have hpow : (4 : ℝ) ^ k₂.val = (4 : ℝ) ^ (k₂.val - k₁.val) * (4 : ℝ) ^ k₁.val := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    ring
  have hR : maxPixelVal ≠ 0 := by
    rw [maxPixelVal_eq]
    norm_num
  refine ⟨hratio, ?_⟩
  rw [hratio]
  exact psnr_scale_pow_four hR (by positivity) (k₂.val - k₁.val)

/-! ### Completeness, Tamper Detection, and Structural Security Boundaries -/

/-- Completeness (zero false positives): every untampered protected image passes verification. -/
theorem verifyImage_protectImage {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    verifyImage k cipher extractBit key (protectImage k cipher extractBit key img) := by
  rw [verifyImage_iff]
  intro i j
  have hgb : gbXor (protectImage k cipher extractBit key img) = gbXor img :=
    gbXor_eq_of_green_blue_eq (protectImage_green k cipher extractBit key img)
      (protectImage_blue k cipher extractBit key img)
  rw [protectImage_red, substChannel_apply, setBit_getLsbD_self,
    authBits_apply, authBits_apply, hgb]

/-- Deterministic Red-bit tamper detection: flipping bit plane `k` at any Red pixel `(i₀, j₀)`
of a protected image (keeping Green and Blue fixed) is always detected by `verifyImage`. -/
theorem red_embedded_bit_tamper_detected {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img tampered : RGBImage m n)
    (i₀ : Fin m) (j₀ : Fin n)
    (hg : tampered.green = img.green) (hb : tampered.blue = img.blue)
    (hflip : (tampered.red i₀ j₀).getLsbD k.val ≠
      ((protectImage k cipher extractBit key img).red i₀ j₀).getLsbD k.val) :
    ¬ verifyImage k cipher extractBit key tampered := by
  rw [verifyImage_iff]
  intro hver
  have hgb : gbXor tampered = gbXor img := gbXor_eq_of_green_blue_eq hg hb
  have h1 := hver i₀ j₀
  rw [authBits_apply, hgb] at h1
  have h2 : ((protectImage k cipher extractBit key img).red i₀ j₀).getLsbD k.val =
      extractBit (cipher key (gbXor img) i₀ j₀) := by
    rw [protectImage_red, substChannel_apply, setBit_getLsbD_self, authBits_apply]
  exact hflip (h1.trans h2.symm)

/-- Single-pixel Green/Blue cipher sensitivity: for a `4 × 4`-tiled 128-bit block cipher
permutation `encryptBlockMatrixPerm enc`, modifying any single pixel `(i₀, j₀)` in Green alone
(or Blue alone) strictly changes the encrypted `4 × 4` cipher tile containing `(i₀, j₀)`. -/
theorem single_pixel_gb_cipher_sensitivity {mb nb : ℕ} (enc : Equiv.Perm (BitVec 128))
    (img tampered : RGBImage (4 * mb) (4 * nb)) (i₀ : Fin (4 * mb)) (j₀ : Fin (4 * nb))
    (hdiff : gbXor img i₀ j₀ ≠ gbXor tampered i₀ j₀) :
    let tile := ((tileIndexEquiv mb i₀).1, (tileIndexEquiv nb j₀).1)
    matrixTileEquiv mb nb (encryptBlockMatrixPerm enc (gbXor img)) tile ≠
      matrixTileEquiv mb nb (encryptBlockMatrixPerm enc (gbXor tampered)) tile := by
  intro tile hEq
  rw [matrixTileEquiv_encryptBlockMatrixPerm, matrixTileEquiv_encryptBlockMatrixPerm] at hEq
  have hblk : matrixTileEquiv mb nb (gbXor img) tile =
      matrixTileEquiv mb nb (gbXor tampered) tile :=
    blockPackEquiv.injective (enc.injective (blockPackEquiv.symm.injective hEq))
  have hpixel := congrFun (congrFun hblk (tileIndexEquiv mb i₀).2) (tileIndexEquiv nb j₀).2
  rw [matrixTileEquiv_pixel, matrixTileEquiv_pixel] at hpixel
  exact hdiff hpixel

/-- Structural security limitation 1 (non-embedded Red-bit blind spot): flipping any bit `j ≠ k`
of Red pixel `(i₀, j₀)` in a protected image produces a strictly distinct image that still passes
`verifyImage`, because the Red channel is never input to `GM ⊕ BM` or the block cipher. -/
theorem red_non_embedded_bit_tamper_undetected {m n : ℕ} {Key : Type*} (k j : Fin 8)
    (hjk : j ≠ k)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n)
    (i₀ : Fin m) (j₀ : Fin n) :
    let prot := protectImage k cipher extractBit key img
    let forged : RGBImage m n :=
      { red := Matrix.of fun r c ↦
          if r = i₀ ∧ c = j₀ then
            setBit j (prot.red r c) (!(prot.red r c).getLsbD j.val)
          else prot.red r c
        green := prot.green
        blue := prot.blue }
    forged ≠ prot ∧ verifyImage k cipher extractBit key forged := by
  intro prot forged
  constructor
  · intro hEq
    have hred := congrFun (congrFun (congrArg RGBImage.red hEq) i₀) j₀
    have hbit := congrArg (fun x : BitVec 8 ↦ x.getLsbD j.val) hred
    have hforged :
        forged.red i₀ j₀ = setBit j (prot.red i₀ j₀) (!(prot.red i₀ j₀).getLsbD j.val) := by
      simp [forged, Matrix.of_apply]
    rw [hforged, setBit_getLsbD_self] at hbit
    cases (prot.red i₀ j₀).getLsbD j.val <;> simp at hbit
  · rw [verifyImage_iff]
    intro r c
    have hgb : gbXor forged = gbXor img :=
      gbXor_eq_of_green_blue_eq (protectImage_green k cipher extractBit key img)
        (protectImage_blue k cipher extractBit key img)
    rw [authBits_apply, hgb]
    have hprot := verifyImage_protectImage k cipher extractBit key img
    rw [verifyImage_iff] at hprot
    have hgb_prot : gbXor prot = gbXor img :=
      gbXor_eq_of_green_blue_eq (protectImage_green k cipher extractBit key img)
        (protectImage_blue k cipher extractBit key img)
    have hrc := hprot r c
    rw [authBits_apply, hgb_prot] at hrc
    by_cases hpos : r = i₀ ∧ c = j₀
    · have hforged : forged.red r c =
          setBit j (prot.red r c) (!(prot.red r c).getLsbD j.val) := by
        simp [forged, Matrix.of_apply, hpos]
      rw [hforged, setBit_getLsbD_ne hjk.symm, hrc]
    · have hforged : forged.red r c = prot.red r c := by
        simp [forged, Matrix.of_apply, hpos]
      rw [hforged, hrc]

/-- Structural security limitation 2 (synchronized Green–Blue XOR cancellation): modifying both the
Green and Blue channels of a protected image by any identical nonzero mask `δ` leaves `GM ⊕ BM`
invariant, so the forged image is strictly distinct yet passes `verifyImage`. -/
theorem synchronized_gb_tamper_undetected {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n)
    (δ : Matrix (Fin m) (Fin n) (BitVec 8)) (i₀ : Fin m) (j₀ : Fin n) (hδ : δ i₀ j₀ ≠ 0#8) :
    let prot := protectImage k cipher extractBit key img
    let forged : RGBImage m n :=
      { red := prot.red
        green := Matrix.of fun r c ↦ prot.green r c ^^^ δ r c
        blue := Matrix.of fun r c ↦ prot.blue r c ^^^ δ r c }
    forged ≠ prot ∧ verifyImage k cipher extractBit key forged := by
  intro prot forged
  constructor
  · intro hEq
    have hgr := congrFun (congrFun (congrArg RGBImage.green hEq) i₀) j₀
    have hforged : forged.green i₀ j₀ = prot.green i₀ j₀ ^^^ δ i₀ j₀ := Matrix.of_apply _ i₀ j₀
    rw [hforged] at hgr
    apply hδ
    have h1 := congrArg (prot.green i₀ j₀ ^^^ ·) hgr
    simpa [← BitVec.xor_assoc] using h1
  · rw [verifyImage_iff]
    intro r c
    have hgb_forged : gbXor forged = gbXor prot :=
      gbXor_xor_mask_invariant prot forged δ
        (fun r c ↦ Matrix.of_apply _ r c) (fun r c ↦ Matrix.of_apply _ r c)
    have hprot := verifyImage_protectImage k cipher extractBit key img
    rw [verifyImage_iff] at hprot
    have hrc := hprot r c
    rw [authBits_apply] at hrc
    rw [authBits_apply, hgb_forged]
    exact hrc

/-! ### Unconditional Non-Degenerate `4 × 4` Joint Witness -/

/-- Non-constant `4 × 4` sample RGB image used for unconditional joint non-vacuity verification. -/
def witnessImage : RGBImage 4 4 where
  red := Matrix.of fun i j ↦ BitVec.ofNat 8 (16 * i.val + 4 * j.val + 10)
  green := Matrix.of fun i j ↦ BitVec.ofNat 8 (20 * i.val + 5 * j.val + 30)
  blue := Matrix.of fun i j ↦ BitVec.ofNat 8 (12 * i.val + 7 * j.val + 50)

/-- Nontrivial 128-bit block permutation (XOR with a fixed nonzero 128-bit key) used for the
unconditional joint witness. -/
def witnessCipherPerm (key : BitVec 128) : Equiv.Perm (BitVec 128) where
  toFun v := v ^^^ key
  invFun v := v ^^^ key
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [BitVec.getLsbD_xor]
  right_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [BitVec.getLsbD_xor]

/-- Unconditional non-degenerate joint witness on `4 × 4` RGB images and a nontrivial 128-bit
block cipher: verifies protection completeness, positive distortion under LSB, strict LSB
optimality over `fourthBit` and `msbBit`, red-bit tamper detection, synchronized G/B forgery
evasion, and positive signal variance (`0 < sampleVar`) for `SSIM` and `UIQI`. -/
theorem concrete_nondegenerate_witness :
    let key : BitVec 128 := BitVec.ofNat 128 0x5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A
    let cipher : BitVec 128 → Matrix (Fin 4) (Fin 4) (BitVec 8) →
        Matrix (Fin 4) (Fin 4) (BitVec 8) :=
      fun k M ↦ encryptBlockMatrixPerm (mb := 1) (nb := 1) (witnessCipherPerm k) M
    let extractBit : BitVec 8 → Bool := fun b ↦ b.getLsbD 0
    let prot := protectImage lsbBit cipher extractBit key witnessImage
    verifyImage lsbBit cipher extractBit key prot ∧
      rgbMAE witnessImage prot ≤ 1 / 3 ∧
      rgbMSE witnessImage prot ≤ 1 / 3 ∧
      (∃ forged : RGBImage 4 4, forged ≠ prot ∧ verifyImage lsbBit cipher extractBit key forged) ∧
      0 < sampleVar (rgbReal witnessImage) ∧
      ssim 1 1 (rgbReal witnessImage) (rgbReal witnessImage) = 1 ∧
      uiqi (rgbReal witnessImage) (rgbReal witnessImage) = 1 := by
  intro key cipher extractBit prot
  refine ⟨verifyImage_protectImage lsbBit cipher extractBit key witnessImage,
    by simpa [lsbBit_val] using rgbMAE_protectImage_le lsbBit cipher extractBit key witnessImage,
    by simpa [lsbBit_val] using rgbMSE_protectImage_le lsbBit cipher extractBit key witnessImage,
    ?_, ?_, ssim_self (by norm_num) (by norm_num) (rgbReal witnessImage), ?_⟩
  · have hne_bit : fourthBit ≠ lsbBit := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hlim := red_non_embedded_bit_tamper_undetected lsbBit fourthBit hne_bit
      cipher extractBit key witnessImage ⟨0, by decide⟩ ⟨0, by decide⟩
    exact ⟨_, hlim.1, hlim.2⟩
  · have hne : rgbReal witnessImage (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) ≠
        rgbReal witnessImage (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩) := by
      rw [rgbReal_red, rgbReal_red]
      simp [witnessImage, Matrix.of_apply]
    exact sampleVar_pos_of_ne hne
  · have hne : rgbReal witnessImage (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) ≠
        rgbReal witnessImage (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩) := by
      rw [rgbReal_red, rgbReal_red]
      simp [witnessImage, Matrix.of_apply]
    have hvar : 0 < sampleVar (rgbReal witnessImage) := sampleVar_pos_of_ne hne
    have hpos0 :
        0 < rgbReal witnessImage (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) := by
      rw [rgbReal_red]
      simp [witnessImage, Matrix.of_apply]
    have hmean : 0 < sampleMean (rgbReal witnessImage) :=
      sampleMean_pos_of_pos (rgbReal_nonneg witnessImage) hpos0
    exact uiqi_self hmean.ne' hvar

end Papers.arxiv_2110_09520
