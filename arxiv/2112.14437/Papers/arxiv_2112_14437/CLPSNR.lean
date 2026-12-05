module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Su, Shan Yang, Shuqing Zhang, Songsen
   Yu, "A Color Image Steganography Based on Frequency Sub-band Selection", arXiv:2112.14437,
   https://arxiv.org/abs/2112.14437. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CIE94 Color Difference, CL-MSE, and CL-PSNR Image Quality Metrics

Formalizes Equations (2), (3), and (4) from Section 4.1.2
(`main.tex`, L210–L230) of Su–Yang–Zhang–Yu (`arXiv:2112.14437`):
the CIE94 perceptual color difference `ΔE`, the normalized mean color difference `CL-MSE`
(with `MAX = 140`), and the color-difference peak signal-to-noise ratio `CL-PSNR`.

## Main definitions

- `CIELABPixel`: pixel coordinates `(L*, a*, b*)` in CIELAB color space.
- `chroma`, `deltaL`, `deltaC`, `deltaHSq`, `deltaH`: CIELAB lightness, chroma, and hue
  differences.
- `CIE94Params`, `CIE94Params.Pos`, `CIE94Params.unit`, `CIE94Params.graphicArts`: CIE94
  parametric and weighting factors `(K_L, S_L, K_C, S_C, K_H, S_H)`.
- `cie94DeltaE`, `cie76DeltaE`: Equation (2) CIE94 color difference and Euclidean CIE76 distance.
- `defaultMaxDeltaE`, `clMse`: Equation (3) normalized average CIE94 color difference.
- `clPsnr`, `imageClPsnr`: Equation (4) color-difference PSNR metric.

## Main results

- `deltaHSq_nonneg`, `deltaC_sq_add_deltaH_sq`: well-posedness of the CIE94 hue-difference
  radicand via Cauchy–Schwarz and exact Pythagorean decomposition `ΔC*² + ΔH*² = Δa*² + Δb*²`.
- `cie94DeltaE_eq_zero_iff`: `ΔE = 0 ↔ x = y` for any positive CIE94 weights.
- `cie94DeltaE_unit_eq_cie76`, `cie94DeltaE_bounds_cie76`, `cie94DeltaE_graphicArts_le_cie76`:
  exact specialization to Euclidean CIE76 and sharp bi-Lipschitz bounds.
- `cie94DeltaE_graphicArts_not_symm`: asymmetry of reference-weighted CIE94 graphic-arts distance.
- `clMse_eq_zero_iff`, `clMse_le_one`: faithfulness and normalization properties of Equation (3).
- `clPsnr_eq_sub`, `clPsnr_strictAnti_mse`, `clPsnr_mono_bitDepth`, `clPsnr_scale_mse`,
  `imageClPsnr_antitone_of_pointwise_le`: logarithmic decomposition, strict antitonicity in
  color distortion, bit-depth monotonicity, and scaling law for Equation (4).
-/

public section

namespace Papers.arxiv_2112_14437

/-- A pixel in CIELAB color space with coordinates `(L*, a*, b*)`
(Section 4.1.2, L222 of `arXiv:2112.14437`). -/
@[ext]
structure CIELABPixel where
  /-- Lightness coordinate `L*`. -/
  L : ℝ
  /-- Green–red chromaticity coordinate `a*`. -/
  a : ℝ
  /-- Blue–yellow chromaticity coordinate `b*`. -/
  b : ℝ

/-- CIELAB chroma `C* = √(a*² + b*²)`. -/
noncomputable def chroma (p : CIELABPixel) : ℝ :=
  Real.sqrt (p.a ^ 2 + p.b ^ 2)

/-- Lightness difference `ΔL* = L₁* - L₂*`. -/
def deltaL (x y : CIELABPixel) : ℝ :=
  x.L - y.L

/-- Chroma difference `ΔC* = C₁* - C₂*`. -/
noncomputable def deltaC (x y : CIELABPixel) : ℝ :=
  chroma x - chroma y

/-- Squared hue difference `ΔH*² = (a₁* - a₂*)² + (b₁* - b₂*)² - (ΔC*)²`. -/
noncomputable def deltaHSq (x y : CIELABPixel) : ℝ :=
  (x.a - y.a) ^ 2 + (x.b - y.b) ^ 2 - (deltaC x y) ^ 2

/-- Hue difference `ΔH* = √(ΔH*²)`. -/
noncomputable def deltaH (x y : CIELABPixel) : ℝ :=
  Real.sqrt (deltaHSq x y)

/-- Chroma is always nonnegative. -/
theorem chroma_nonneg (p : CIELABPixel) : 0 ≤ chroma p :=
  Real.sqrt_nonneg _

/-- Square of chroma equals `a*² + b*²`. -/
theorem chroma_sq (p : CIELABPixel) : chroma p ^ 2 = p.a ^ 2 + p.b ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Algebraic Cauchy–Schwarz identity for the squared hue difference:
`ΔH*² = 2 (C₁* C₂* - (a₁* a₂* + b₁* b₂*))`. -/
theorem deltaHSq_eq_two_mul (x y : CIELABPixel) :
    deltaHSq x y = 2 * (chroma x * chroma y - (x.a * y.a + x.b * y.b)) := by
  unfold deltaHSq deltaC
  have hx := chroma_sq x
  have hy := chroma_sq y
  nlinarith

/-- The squared hue difference `ΔH*²` is always nonnegative by Cauchy–Schwarz on `ℝ²`, so
`deltaH` never evaluates `Real.sqrt` on a negative radicand. -/
theorem deltaHSq_nonneg (x y : CIELABPixel) : 0 ≤ deltaHSq x y := by
  rw [deltaHSq_eq_two_mul]
  have hprod : 0 ≤ chroma x * chroma y := mul_nonneg (chroma_nonneg x) (chroma_nonneg y)
  have hcs_sq : (x.a * y.a + x.b * y.b) ^ 2 ≤ (chroma x * chroma y) ^ 2 := by
    rw [mul_pow, chroma_sq x, chroma_sq y]
    nlinarith [sq_nonneg (x.a * y.b - x.b * y.a)]
  have hcs : x.a * y.a + x.b * y.b ≤ chroma x * chroma y := by
    nlinarith [sq_nonneg (chroma x * chroma y - (x.a * y.a + x.b * y.b))]
  linarith

/-- Squaring `deltaH` recovers `deltaHSq` without truncation. -/
theorem deltaH_sq (x y : CIELABPixel) : deltaH x y ^ 2 = deltaHSq x y :=
  Real.sq_sqrt (deltaHSq_nonneg x y)

/-- Pythagorean chromaticity decomposition: `ΔC*² + ΔH*² = (a₁* - a₂*)² + (b₁* - b₂*)²`. -/
theorem deltaC_sq_add_deltaH_sq (x y : CIELABPixel) :
    deltaC x y ^ 2 + deltaH x y ^ 2 = (x.a - y.a) ^ 2 + (x.b - y.b) ^ 2 := by
  rw [deltaH_sq]
  unfold deltaHSq
  ring

/-- `deltaL` vanishes for identical pixels. -/
@[simp]
theorem deltaL_self (x : CIELABPixel) : deltaL x x = 0 := by
  simp [deltaL]

/-- `deltaC` vanishes for identical pixels. -/
@[simp]
theorem deltaC_self (x : CIELABPixel) : deltaC x x = 0 := by
  simp [deltaC]

/-- `deltaHSq` vanishes for identical pixels. -/
@[simp]
theorem deltaHSq_self (x : CIELABPixel) : deltaHSq x x = 0 := by
  simp [deltaHSq]

/-- `deltaH` vanishes for identical pixels. -/
@[simp]
theorem deltaH_self (x : CIELABPixel) : deltaH x x = 0 := by
  simp [deltaH]

/-- `deltaHSq` is symmetric in its two pixel arguments. -/
theorem deltaHSq_symm (x y : CIELABPixel) : deltaHSq x y = deltaHSq y x := by
  unfold deltaHSq deltaC
  ring

/-- `deltaH` is symmetric in its two pixel arguments. -/
theorem deltaH_symm (x y : CIELABPixel) : deltaH x y = deltaH y x := by
  unfold deltaH
  rw [deltaHSq_symm]

/-- Parametric factors `(K_L, K_C, K_H)` and weighting functions `(S_L, S_C, S_H)` for the
CIE94 color-difference formula (Equation (2), L214 & L222 of `arXiv:2112.14437`). -/
@[ext]
structure CIE94Params where
  /-- Lightness parametric factor `K_L`. -/
  kL : ℝ
  /-- Lightness weighting coefficient `S_L`. -/
  sL : ℝ
  /-- Chroma parametric factor `K_C`. -/
  kC : ℝ
  /-- Chroma weighting coefficient `S_C`. -/
  sC : ℝ
  /-- Hue parametric factor `K_H`. -/
  kH : ℝ
  /-- Hue weighting coefficient `S_H`. -/
  sH : ℝ

/-- Positivity condition ensuring all three CIE94 denominators `K_L S_L`, `K_C S_C`, and `K_H S_H`
are strictly positive (guarding against zero-division defaults). -/
def CIE94Params.Pos (w : CIE94Params) : Prop :=
  0 < w.kL * w.sL ∧ 0 < w.kC * w.sC ∧ 0 < w.kH * w.sH

/-- Unit weights `K_L = S_L = K_C = S_C = K_H = S_H = 1`, reducing CIE94 to Euclidean CIE76. -/
def CIE94Params.unit : CIE94Params where
  kL := 1
  sL := 1
  kC := 1
  sC := 1
  kH := 1
  sH := 1

/-- Standard CIE94 graphic-arts parameters relative to reference pixel `x`:
`K_L = S_L = K_C = K_H = 1`, `S_C = 1 + 0.045 C₁*`, `S_H = 1 + 0.015 C₁*`
(Section 4.1.2, L222 notes default `K_L = S_L = 1` and application-dependent `K_C, K_H, S_C, S_H`).
-/
noncomputable def CIE94Params.graphicArts (x : CIELABPixel) : CIE94Params where
  kL := 1
  sL := 1
  kC := 1
  sC := 1 + (9 / 200 : ℝ) * chroma x
  kH := 1
  sH := 1 + (3 / 200 : ℝ) * chroma x

/-- Unit CIE94 parameters have strictly positive denominators. -/
theorem CIE94Params.unit_pos : CIE94Params.unit.Pos := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [CIE94Params.unit]

/-- All three denominators of `CIE94Params.graphicArts x` are at least `1`. -/
theorem CIE94Params.graphicArts_denoms_ge_one (x : CIELABPixel) :
    1 ≤ (CIE94Params.graphicArts x).kL * (CIE94Params.graphicArts x).sL ∧
    1 ≤ (CIE94Params.graphicArts x).kC * (CIE94Params.graphicArts x).sC ∧
    1 ≤ (CIE94Params.graphicArts x).kH * (CIE94Params.graphicArts x).sH := by
  have hc := chroma_nonneg x
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [CIE94Params.graphicArts] <;> linarith

/-- Standard CIE94 graphic-arts parameters always have strictly positive denominators. -/
theorem CIE94Params.graphicArts_pos (x : CIELABPixel) : (CIE94Params.graphicArts x).Pos := by
  have h := CIE94Params.graphicArts_denoms_ge_one x
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Standard Euclidean CIELAB color difference `ΔE₇₆ = √(ΔL*² + Δa*² + Δb*²)`. -/
noncomputable def cie76DeltaE (x y : CIELABPixel) : ℝ :=
  Real.sqrt ((x.L - y.L) ^ 2 + (x.a - y.a) ^ 2 + (x.b - y.b) ^ 2)

/-- Equation (2) (`main.tex`, L214): CIE94 color-difference formula
`ΔE_{(x,y)} = √((ΔL* / (K_L S_L))² + (ΔC* / (K_C S_C))² + (ΔH* / (K_H S_H))²)`. -/
noncomputable def cie94DeltaE (w : CIE94Params) (x y : CIELABPixel) : ℝ :=
  Real.sqrt
    ((deltaL x y / (w.kL * w.sL)) ^ 2 +
     (deltaC x y / (w.kC * w.sC)) ^ 2 +
     (deltaH x y / (w.kH * w.sH)) ^ 2)

/-- CIE76 color difference is nonnegative. -/
theorem cie76DeltaE_nonneg (x y : CIELABPixel) : 0 ≤ cie76DeltaE x y :=
  Real.sqrt_nonneg _

/-- Equation (2) CIE94 color difference is nonnegative. -/
theorem cie94DeltaE_nonneg (w : CIE94Params) (x y : CIELABPixel) : 0 ≤ cie94DeltaE w x y :=
  Real.sqrt_nonneg _

/-- Squared Equation (2) CIE94 color difference equals the weighted sum of squared lightness,
chroma, and hue differences. -/
theorem cie94DeltaE_sq (w : CIE94Params) (x y : CIELABPixel) :
    cie94DeltaE w x y ^ 2 =
      (deltaL x y / (w.kL * w.sL)) ^ 2 +
      (deltaC x y / (w.kC * w.sC)) ^ 2 +
      (deltaH x y / (w.kH * w.sH)) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Equation (2) CIE94 color difference vanishes for identical pixels. -/
@[simp]
theorem cie94DeltaE_self (w : CIE94Params) (x : CIELABPixel) : cie94DeltaE w x x = 0 := by
  simp [cie94DeltaE]

/-- For fixed parameter weights `w`, Equation (2) CIE94 color difference is symmetric. -/
theorem cie94DeltaE_symm (w : CIE94Params) (x y : CIELABPixel) :
    cie94DeltaE w x y = cie94DeltaE w y x := by
  unfold cie94DeltaE
  congr 1
  have hL : (deltaL x y / (w.kL * w.sL)) ^ 2 = (deltaL y x / (w.kL * w.sL)) ^ 2 := by
    unfold deltaL
    ring
  have hC : (deltaC x y / (w.kC * w.sC)) ^ 2 = (deltaC y x / (w.kC * w.sC)) ^ 2 := by
    unfold deltaC
    ring
  rw [hL, hC, deltaH_symm x y]

/-- Identity of indiscernibles for Equation (2): under any strictly positive CIE94 weights,
`ΔE(x, y) = 0 ↔ x = y`. -/
theorem cie94DeltaE_eq_zero_iff {w : CIE94Params} (hw : w.Pos) (x y : CIELABPixel) :
    cie94DeltaE w x y = 0 ↔ x = y := by
  rcases hw with ⟨hLpos, hCpos, hHpos⟩
  constructor
  · intro h
    unfold cie94DeltaE at h
    have hsum_nonneg :
        0 ≤ (deltaL x y / (w.kL * w.sL)) ^ 2 +
            (deltaC x y / (w.kC * w.sC)) ^ 2 +
            (deltaH x y / (w.kH * w.sH)) ^ 2 := by positivity
    have hsum0 :
        (deltaL x y / (w.kL * w.sL)) ^ 2 +
        (deltaC x y / (w.kC * w.sC)) ^ 2 +
        (deltaH x y / (w.kH * w.sH)) ^ 2 = 0 :=
      (Real.sqrt_eq_zero hsum_nonneg).mp h
    have hLsq : (deltaL x y / (w.kL * w.sL)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (deltaL x y / (w.kL * w.sL)),
        sq_nonneg (deltaC x y / (w.kC * w.sC)), sq_nonneg (deltaH x y / (w.kH * w.sH))]
    have hCsq : (deltaC x y / (w.kC * w.sC)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (deltaL x y / (w.kL * w.sL)),
        sq_nonneg (deltaC x y / (w.kC * w.sC)), sq_nonneg (deltaH x y / (w.kH * w.sH))]
    have hHsq : (deltaH x y / (w.kH * w.sH)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (deltaL x y / (w.kL * w.sL)),
        sq_nonneg (deltaC x y / (w.kC * w.sC)), sq_nonneg (deltaH x y / (w.kH * w.sH))]
    have hL0 : deltaL x y = 0 := by
      have hdiv := sq_eq_zero_iff.mp hLsq
      exact (div_eq_zero_iff.mp hdiv).resolve_right hLpos.ne'
    have hC0 : deltaC x y = 0 := by
      have hdiv := sq_eq_zero_iff.mp hCsq
      exact (div_eq_zero_iff.mp hdiv).resolve_right hCpos.ne'
    have hH0 : deltaH x y = 0 := by
      have hdiv := sq_eq_zero_iff.mp hHsq
      exact (div_eq_zero_iff.mp hdiv).resolve_right hHpos.ne'
    have hab : (x.a - y.a) ^ 2 + (x.b - y.b) ^ 2 = 0 := by
      rw [← deltaC_sq_add_deltaH_sq, hC0, hH0]
      norm_num
    have ha : x.a - y.a = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x.a - y.a), sq_nonneg (x.b - y.b)])
    have hb : x.b - y.b = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x.a - y.a), sq_nonneg (x.b - y.b)])
    ext
    · exact sub_eq_zero.mp hL0
    · exact sub_eq_zero.mp ha
    · exact sub_eq_zero.mp hb
  · rintro rfl
    exact cie94DeltaE_self w x

/-- With unit weights (`K_L = S_L = K_C = S_C = K_H = S_H = 1`), Equation (2) coincides
identically with the Euclidean CIELAB distance `ΔE₇₆`. -/
theorem cie94DeltaE_unit_eq_cie76 (x y : CIELABPixel) :
    cie94DeltaE CIE94Params.unit x y = cie76DeltaE x y := by
  unfold cie94DeltaE cie76DeltaE CIE94Params.unit deltaL
  simp only [mul_one, div_one]
  congr 1
  linarith [deltaC_sq_add_deltaH_sq x y]

/-- Sharp bi-Lipschitz equivalence between CIE94 (`Equation (2)`) and Euclidean CIE76:
`ΔE₇₆(x, y) / M ≤ ΔE₉₄(x, y) ≤ ΔE₇₆(x, y) / m`, where `m` and `M` are the minimum and maximum
of the three positive denominators `K_L S_L`, `K_C S_C`, and `K_H S_H`. -/
theorem cie94DeltaE_bounds_cie76 {w : CIE94Params} (hw : w.Pos) (x y : CIELABPixel) :
    let m := min (w.kL * w.sL) (min (w.kC * w.sC) (w.kH * w.sH))
    let M := max (w.kL * w.sL) (max (w.kC * w.sC) (w.kH * w.sH))
    cie76DeltaE x y / M ≤ cie94DeltaE w x y ∧ cie94DeltaE w x y ≤ cie76DeltaE x y / m := by
  rcases hw with ⟨hLpos, hCpos, hHpos⟩
  set m := min (w.kL * w.sL) (min (w.kC * w.sC) (w.kH * w.sH))
  set M := max (w.kL * w.sL) (max (w.kC * w.sC) (w.kH * w.sH))
  have hm_pos : 0 < m := lt_min hLpos (lt_min hCpos hHpos)
  have hM_pos : 0 < M := lt_of_lt_of_le hLpos (le_max_left _ _)
  have hmL : m ≤ w.kL * w.sL := min_le_left _ _
  have hmC : m ≤ w.kC * w.sC := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmH : m ≤ w.kH * w.sH := le_trans (min_le_right _ _) (min_le_right _ _)
  have hLM : w.kL * w.sL ≤ M := le_max_left _ _
  have hCM : w.kC * w.sC ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hHM : w.kH * w.sH ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h76_eq : (x.L - y.L) ^ 2 + (x.a - y.a) ^ 2 + (x.b - y.b) ^ 2 =
      deltaL x y ^ 2 + deltaC x y ^ 2 + deltaH x y ^ 2 := by
    unfold deltaL
    linarith [deltaC_sq_add_deltaH_sq x y]
  constructor
  · have hdiv_L : deltaL x y ^ 2 / M ^ 2 ≤ (deltaL x y / (w.kL * w.sL)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hLpos)
        (sq_le_sq' (by linarith) hLM)
    have hdiv_C : deltaC x y ^ 2 / M ^ 2 ≤ (deltaC x y / (w.kC * w.sC)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hCpos)
        (sq_le_sq' (by linarith) hCM)
    have hdiv_H : deltaH x y ^ 2 / M ^ 2 ≤ (deltaH x y / (w.kH * w.sH)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hHpos)
        (sq_le_sq' (by linarith) hHM)
    have hrad :
        ((x.L - y.L) ^ 2 + (x.a - y.a) ^ 2 + (x.b - y.b) ^ 2) / M ^ 2 ≤
          (deltaL x y / (w.kL * w.sL)) ^ 2 + (deltaC x y / (w.kC * w.sC)) ^ 2 +
            (deltaH x y / (w.kH * w.sH)) ^ 2 := by
      rw [h76_eq]
      have hsplit : (deltaL x y ^ 2 + deltaC x y ^ 2 + deltaH x y ^ 2) / M ^ 2 =
          deltaL x y ^ 2 / M ^ 2 + deltaC x y ^ 2 / M ^ 2 + deltaH x y ^ 2 / M ^ 2 := by ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt hrad
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hM_pos.le] at hsqrt
    exact hsqrt
  · have hdiv_L : (deltaL x y / (w.kL * w.sL)) ^ 2 ≤ deltaL x y ^ 2 / m ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm_pos)
        (sq_le_sq' (by linarith) hmL)
    have hdiv_C : (deltaC x y / (w.kC * w.sC)) ^ 2 ≤ deltaC x y ^ 2 / m ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm_pos)
        (sq_le_sq' (by linarith) hmC)
    have hdiv_H : (deltaH x y / (w.kH * w.sH)) ^ 2 ≤ deltaH x y ^ 2 / m ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm_pos)
        (sq_le_sq' (by linarith) hmH)
    have hrad :
        (deltaL x y / (w.kL * w.sL)) ^ 2 + (deltaC x y / (w.kC * w.sC)) ^ 2 +
            (deltaH x y / (w.kH * w.sH)) ^ 2 ≤
          ((x.L - y.L) ^ 2 + (x.a - y.a) ^ 2 + (x.b - y.b) ^ 2) / m ^ 2 := by
      rw [h76_eq]
      have hsplit : (deltaL x y ^ 2 + deltaC x y ^ 2 + deltaH x y ^ 2) / m ^ 2 =
          deltaL x y ^ 2 / m ^ 2 + deltaC x y ^ 2 / m ^ 2 + deltaH x y ^ 2 / m ^ 2 := by ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt hrad
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le] at hsqrt
    exact hsqrt

/-- Standard CIE94 graphic-arts color difference is always bounded above by Euclidean CIE76. -/
theorem cie94DeltaE_graphicArts_le_cie76 (x y : CIELABPixel) :
    cie94DeltaE (CIE94Params.graphicArts x) x y ≤ cie76DeltaE x y := by
  have hbounds := cie94DeltaE_bounds_cie76 (CIE94Params.graphicArts_pos x) x y
  have hge := CIE94Params.graphicArts_denoms_ge_one x
  have hm_ge : (1 : ℝ) ≤ min ((CIE94Params.graphicArts x).kL * (CIE94Params.graphicArts x).sL)
      (min ((CIE94Params.graphicArts x).kC * (CIE94Params.graphicArts x).sC)
        ((CIE94Params.graphicArts x).kH * (CIE94Params.graphicArts x).sH)) :=
    le_min hge.1 (le_min hge.2.1 hge.2.2)
  have hdiv : cie76DeltaE x y /
      min ((CIE94Params.graphicArts x).kL * (CIE94Params.graphicArts x).sL)
        (min ((CIE94Params.graphicArts x).kC * (CIE94Params.graphicArts x).sC)
          ((CIE94Params.graphicArts x).kH * (CIE94Params.graphicArts x).sH)) ≤
      cie76DeltaE x y := by
    calc
      cie76DeltaE x y / _ ≤ cie76DeltaE x y / 1 :=
        div_le_div_of_nonneg_left (cie76DeltaE_nonneg x y) zero_lt_one hm_ge
      _ = cie76DeltaE x y := div_one _
  exact le_trans hbounds.2 hdiv

/-- Reference-dependent CIE94 graphic-arts color difference is genuinely asymmetric when the two
pixels have different chroma (`C₁* ≠ C₂*`). -/
theorem cie94DeltaE_graphicArts_not_symm :
    ∃ x y : CIELABPixel,
      cie94DeltaE (CIE94Params.graphicArts x) x y ≠
        cie94DeltaE (CIE94Params.graphicArts y) y x := by
  let x : CIELABPixel := ⟨50, 0, 0⟩
  let y : CIELABPixel := ⟨50, 100, 0⟩
  refine ⟨x, y, ?_⟩
  have hcx : chroma x = 0 := by simp [chroma, x]
  have hcy : chroma y = 100 := by
    unfold chroma
    dsimp [y]
    rw [show (100 : ℝ) ^ 2 + 0 ^ 2 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdLxy : deltaL x y = 0 := by simp [deltaL, x, y]
  have hdLyx : deltaL y x = 0 := by simp [deltaL, x, y]
  have hdCxy : deltaC x y = -100 := by unfold deltaC; linarith
  have hdCyx : deltaC y x = 100 := by unfold deltaC; linarith
  have hdHxy : deltaH x y = 0 := by
    unfold deltaH deltaHSq
    rw [hdCxy]
    dsimp [x, y]
    norm_num
  have hdHyx : deltaH y x = 0 := by
    rw [deltaH_symm]
    exact hdHxy
  have hxy : cie94DeltaE (CIE94Params.graphicArts x) x y = 100 := by
    unfold cie94DeltaE CIE94Params.graphicArts
    rw [hcx, hdLxy, hdCxy, hdHxy]
    rw [show (0 / (1 * 1) : ℝ) ^ 2 + (-100 / (1 * (1 + 9 / 200 * 0))) ^ 2 +
        (0 / (1 * (1 + 3 / 200 * 0))) ^ 2 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hyx : cie94DeltaE (CIE94Params.graphicArts y) y x = 200 / 11 := by
    unfold cie94DeltaE CIE94Params.graphicArts
    rw [hcy, hdLyx, hdCyx, hdHyx]
    rw [show (0 / (1 * 1) : ℝ) ^ 2 + (100 / (1 * (1 + 9 / 200 * 100))) ^ 2 +
        (0 / (1 * (1 + 3 / 200 * 100))) ^ 2 = (200 / 11) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hxy, hyx]
  norm_num

/-- Default normalization constant `MAX = 140` specified in Section 4.1.2 (L222) of
`arXiv:2112.14437`. -/
def defaultMaxDeltaE : ℝ := 140

/-- Equation (3) (`main.tex`, L219): normalized average CIE94
color difference `CL-MSE = (∑_{n=1}^N (ΔE_n / MAX)) / N`. The weight selector `w` supports both
fixed CIE94 weights (`fun _ ↦ w₀`) and reference-pixel-dependent CIE94 weights
(`CIE94Params.graphicArts`). -/
noncomputable def clMse {ι : Type*} [Fintype ι]
    (w : CIELABPixel → CIE94Params) (maxDeltaE : ℝ)
    (img₁ img₂ : ι → CIELABPixel) : ℝ :=
  (∑ i : ι, cie94DeltaE (w (img₁ i)) (img₁ i) (img₂ i) / maxDeltaE) / (Fintype.card ι : ℝ)

/-- Equation (4) (`main.tex`, L226): color-difference peak
signal-to-noise ratio `CL-PSNR = 10 * log₁₀ ((2^n - 1)² / CL-MSE)` for bit depth `n`. -/
noncomputable def clPsnr (bitDepth : ℕ) (mse : ℝ) : ℝ :=
  10 * Real.logb 10 (((2 : ℝ) ^ bitDepth - 1) ^ 2 / mse)

/-- End-to-end image-level `CL-PSNR` composing Equations (2), (3), and (4). -/
noncomputable def imageClPsnr {ι : Type*} [Fintype ι]
    (w : CIELABPixel → CIE94Params) (maxDeltaE : ℝ) (bitDepth : ℕ)
    (img₁ img₂ : ι → CIELABPixel) : ℝ :=
  clPsnr bitDepth (clMse w maxDeltaE img₁ img₂)

section CLMSETheory

variable {ι : Type*} [Fintype ι]

/-- Algebraic factorization of Equation (3):
`CL-MSE = (∑ i, ΔE_i) / (MAX * N)`. -/
theorem clMse_eq_sum_div (w : CIELABPixel → CIE94Params) (maxDeltaE : ℝ)
    (img₁ img₂ : ι → CIELABPixel) :
    clMse w maxDeltaE img₁ img₂ =
      (∑ i : ι, cie94DeltaE (w (img₁ i)) (img₁ i) (img₂ i)) /
        (maxDeltaE * (Fintype.card ι : ℝ)) := by
  unfold clMse
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- Equation (3) `CL-MSE` is nonnegative whenever `0 < MAX`. -/
theorem clMse_nonneg (w : CIELABPixel → CIE94Params) {maxDeltaE : ℝ} (hM : 0 < maxDeltaE)
    (img₁ img₂ : ι → CIELABPixel) :
    0 ≤ clMse w maxDeltaE img₁ img₂ := by
  unfold clMse
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
  exact div_nonneg (cie94DeltaE_nonneg _ _ _) hM.le

/-- Equation (3) `CL-MSE` vanishes on identical images. -/
@[simp]
theorem clMse_self (w : CIELABPixel → CIE94Params) (maxDeltaE : ℝ)
    (img : ι → CIELABPixel) :
    clMse w maxDeltaE img img = 0 := by
  simp [clMse]

/-- Faithfulness of Equation (3): on a nonempty pixel domain with `0 < MAX` and positive CIE94
weights, `CL-MSE(img₁, img₂) = 0 ↔ img₁ = img₂`. -/
theorem clMse_eq_zero_iff [Nonempty ι] {w : CIELABPixel → CIE94Params} {maxDeltaE : ℝ}
    (hM : 0 < maxDeltaE) {img₁ img₂ : ι → CIELABPixel}
    (hw : ∀ i, (w (img₁ i)).Pos) :
    clMse w maxDeltaE img₁ img₂ = 0 ↔ img₁ = img₂ := by
  rw [clMse_eq_sum_div]
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hden : maxDeltaE * (Fintype.card ι : ℝ) ≠ 0 := (mul_pos hM hcard).ne'
  rw [div_eq_zero_iff]
  simp only [hden, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ cie94DeltaE_nonneg _ _ _)]
  constructor
  · intro h
    ext i
    · exact congrArg CIELABPixel.L
        ((cie94DeltaE_eq_zero_iff (hw i) _ _).mp (h i (Finset.mem_univ i)))
    · exact congrArg CIELABPixel.a
        ((cie94DeltaE_eq_zero_iff (hw i) _ _).mp (h i (Finset.mem_univ i)))
    · exact congrArg CIELABPixel.b
        ((cie94DeltaE_eq_zero_iff (hw i) _ _).mp (h i (Finset.mem_univ i)))
  · rintro rfl i _
    exact cie94DeltaE_self _ _

/-- Any two distinct CIELAB images have strictly positive `CL-MSE`. -/
theorem clMse_pos_of_ne [Nonempty ι] {w : CIELABPixel → CIE94Params} {maxDeltaE : ℝ}
    (hM : 0 < maxDeltaE) {img₁ img₂ : ι → CIELABPixel}
    (hw : ∀ i, (w (img₁ i)).Pos) (hne : img₁ ≠ img₂) :
    0 < clMse w maxDeltaE img₁ img₂ := by
  have hnn := clMse_nonneg w hM img₁ img₂
  have hnz : clMse w maxDeltaE img₁ img₂ ≠ 0 := by
    intro h0
    exact hne ((clMse_eq_zero_iff hM hw).mp h0)
  exact lt_of_le_of_ne hnn hnz.symm

/-- Pointwise monotonicity of Equation (3) `CL-MSE`. -/
theorem clMse_mono_pointwise (w : CIELABPixel → CIE94Params) {maxDeltaE : ℝ} (hM : 0 < maxDeltaE)
    {cover s₁ s₂ : ι → CIELABPixel}
    (hle : ∀ i, cie94DeltaE (w (cover i)) (cover i) (s₁ i) ≤
      cie94DeltaE (w (cover i)) (cover i) (s₂ i)) :
    clMse w maxDeltaE cover s₁ ≤ clMse w maxDeltaE cover s₂ := by
  unfold clMse
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (hle i) hM.le

/-- Pointwise upper bound on `ΔE` implies the normalized upper bound `CL-MSE ≤ B / MAX`. -/
theorem clMse_le_of_forall_le [Nonempty ι] (w : CIELABPixel → CIE94Params)
    {maxDeltaE B : ℝ} (hM : 0 < maxDeltaE) {img₁ img₂ : ι → CIELABPixel}
    (hB : ∀ i, cie94DeltaE (w (img₁ i)) (img₁ i) (img₂ i) ≤ B) :
    clMse w maxDeltaE img₁ img₂ ≤ B / maxDeltaE := by
  unfold clMse
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  calc
    (∑ i : ι, cie94DeltaE (w (img₁ i)) (img₁ i) (img₂ i) / maxDeltaE) / (Fintype.card ι : ℝ)
        ≤ (∑ _i : ι, B / maxDeltaE) / (Fintype.card ι : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hcard.le
          exact div_le_div_of_nonneg_right (hB i) hM.le
    _ = ((Fintype.card ι : ℝ) * (B / maxDeltaE)) / (Fintype.card ι : ℝ) := by simp
    _ = B / maxDeltaE := mul_div_cancel_left₀ _ hcard.ne'

/-- When every pixel color difference satisfies `ΔE_i ≤ MAX`, the normalized `CL-MSE` lies in
`[0, 1]`. -/
theorem clMse_le_one [Nonempty ι] (w : CIELABPixel → CIE94Params)
    {maxDeltaE : ℝ} (hM : 0 < maxDeltaE) {img₁ img₂ : ι → CIELABPixel}
    (hbound : ∀ i, cie94DeltaE (w (img₁ i)) (img₁ i) (img₂ i) ≤ maxDeltaE) :
    clMse w maxDeltaE img₁ img₂ ≤ 1 := by
  simpa [div_self hM.ne'] using clMse_le_of_forall_le w hM hbound

end CLMSETheory

section CLPSNRTheory

private theorem two_pow_sub_one_pos {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
  have h2 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hn
  linarith [show (2 : ℝ) ^ (1 : ℕ) = 2 by norm_num]

/-- At degenerate bit depth `0`, `2 ^ 0 - 1 = 0`, so totalized `clPsnr 0 mse = 0`. -/
@[simp]
theorem clPsnr_zero_bitDepth (mse : ℝ) : clPsnr 0 mse = 0 := by
  simp [clPsnr]

/-- At zero distortion `mse = 0`, totalized division yields `clPsnr bitDepth 0 = 0` (guarding
why Equation (4) requires `0 < mse`). -/
@[simp]
theorem clPsnr_zero_mse (bitDepth : ℕ) : clPsnr bitDepth 0 = 0 := by
  simp [clPsnr]

/-- Logarithmic decomposition of Equation (4): for bit depth `1 ≤ n` and `0 < mse`,
`CL-PSNR(n, mse) = 20 * log₁₀(2^n - 1) - 10 * log₁₀(mse)`. -/
theorem clPsnr_eq_sub {bitDepth : ℕ} (hn : 1 ≤ bitDepth) {mse : ℝ} (hmse : 0 < mse) :
    clPsnr bitDepth mse =
      20 * Real.logb 10 ((2 : ℝ) ^ bitDepth - 1) - 10 * Real.logb 10 mse := by
  unfold clPsnr
  have hmax_pos : (0 : ℝ) < (2 : ℝ) ^ bitDepth - 1 := two_pow_sub_one_pos hn
  have hsq_ne : (((2 : ℝ) ^ bitDepth - 1) ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos hmax_pos).ne'
  rw [Real.logb_div hsq_ne hmse.ne', Real.logb_pow]
  push_cast
  ring

/-- Strict antitonicity of Equation (4): for fixed bit depth `1 ≤ n`, strictly smaller positive
`CL-MSE` produces strictly higher `CL-PSNR`. -/
theorem clPsnr_strictAnti_mse {bitDepth : ℕ} (hn : 1 ≤ bitDepth) {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hlt : m₁ < m₂) :
    clPsnr bitDepth m₂ < clPsnr bitDepth m₁ := by
  have hm₂ : 0 < m₂ := lt_trans hm₁ hlt
  rw [clPsnr_eq_sub hn hm₁, clPsnr_eq_sub hn hm₂]
  have hlog : Real.logb 10 m₁ < Real.logb 10 m₂ :=
    Real.logb_lt_logb (by norm_num) hm₁ hlt
  linarith

/-- Weak antitonicity of Equation (4) in positive `CL-MSE`. -/
theorem clPsnr_antitone_mse {bitDepth : ℕ} (hn : 1 ≤ bitDepth) {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂) :
    clPsnr bitDepth m₂ ≤ clPsnr bitDepth m₁ := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact (clPsnr_strictAnti_mse hn hm₁ hlt).le
  · exact le_rfl

/-- Monotonicity of Equation (4) in bit depth `n`. -/
theorem clPsnr_mono_bitDepth {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂)
    {mse : ℝ} (hmse : 0 < mse) :
    clPsnr n₁ mse ≤ clPsnr n₂ mse := by
  have hn₂ : 1 ≤ n₂ := le_trans hn₁ hle
  rw [clPsnr_eq_sub hn₁ hmse, clPsnr_eq_sub hn₂ hmse]
  have hpow : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) hle
  have hsub : (2 : ℝ) ^ n₁ - 1 ≤ (2 : ℝ) ^ n₂ - 1 := by linarith
  have hlog : Real.logb 10 ((2 : ℝ) ^ n₁ - 1) ≤ Real.logb 10 ((2 : ℝ) ^ n₂ - 1) :=
    Real.logb_le_logb_of_le (by norm_num) (two_pow_sub_one_pos hn₁) hsub
  linarith

/-- Scaling law for Equation (4): scaling `CL-MSE` by `0 < c` shifts `CL-PSNR` by
`-10 * log₁₀(c)`. -/
theorem clPsnr_scale_mse {bitDepth : ℕ} (hn : 1 ≤ bitDepth) {c mse : ℝ}
    (hc : 0 < c) (hmse : 0 < mse) :
    clPsnr bitDepth (c * mse) = clPsnr bitDepth mse - 10 * Real.logb 10 c := by
  rw [clPsnr_eq_sub hn (mul_pos hc hmse), clPsnr_eq_sub hn hmse,
    Real.logb_mul hc.ne' hmse.ne']
  ring

/-- Normalization lower bound: whenever `0 < CL-MSE ≤ 1`,
`CL-PSNR ≥ 20 * log₁₀(2^n - 1)`. -/
theorem clPsnr_ge_of_le_one {bitDepth : ℕ} (hn : 1 ≤ bitDepth) {mse : ℝ}
    (hmse : 0 < mse) (hle : mse ≤ 1) :
    20 * Real.logb 10 ((2 : ℝ) ^ bitDepth - 1) ≤ clPsnr bitDepth mse := by
  rw [clPsnr_eq_sub hn hmse]
  have hlog : Real.logb 10 mse ≤ 0 := by
    simpa [Real.logb_one] using Real.logb_le_logb_of_le (b := 10) (by norm_num) hmse hle
  linarith

/-- End-to-end monotonicity of `imageClPsnr`: if candidate stego image `s₁ ≠ cover` has
pointwise smaller CIE94 color difference from `cover` than `s₂`, then `s₁` achieves at least
as high `CL-PSNR` as `s₂`. -/
theorem imageClPsnr_antitone_of_pointwise_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : CIELABPixel → CIE94Params} {maxDeltaE : ℝ} {bitDepth : ℕ}
    (hM : 0 < maxDeltaE) (hn : 1 ≤ bitDepth) {cover s₁ s₂ : ι → CIELABPixel}
    (hw : ∀ i, (w (cover i)).Pos) (hne : cover ≠ s₁)
    (hle : ∀ i, cie94DeltaE (w (cover i)) (cover i) (s₁ i) ≤
      cie94DeltaE (w (cover i)) (cover i) (s₂ i)) :
    imageClPsnr w maxDeltaE bitDepth cover s₂ ≤
      imageClPsnr w maxDeltaE bitDepth cover s₁ := by
  unfold imageClPsnr
  exact clPsnr_antitone_mse hn (clMse_pos_of_ne hM hw hne) (clMse_mono_pointwise w hM hle)

/-- Unconditional concrete non-degenerate 4-pixel (`2 × 2`) 8-bit CIELAB witness jointly
inhabiting `CIE94Params.graphicArts`, `defaultMaxDeltaE = 140`, `clMse`, and strict `imageClPsnr`
comparison between two non-constant stego images. -/
theorem clPsnr_nonvacuity :
    ∃ (cover s₁ s₂ : Fin 2 × Fin 2 → CIELABPixel),
      cover (0, 0) ≠ cover (1, 1) ∧
      0 < clMse CIE94Params.graphicArts defaultMaxDeltaE cover s₁ ∧
      clMse CIE94Params.graphicArts defaultMaxDeltaE cover s₁ <
        clMse CIE94Params.graphicArts defaultMaxDeltaE cover s₂ ∧
      imageClPsnr CIE94Params.graphicArts defaultMaxDeltaE 8 cover s₂ <
        imageClPsnr CIE94Params.graphicArts defaultMaxDeltaE 8 cover s₁ := by
  let cover : Fin 2 × Fin 2 → CIELABPixel := fun p ↦ ⟨50 + 5 * (p.1 : ℝ), 10 * (p.2 : ℝ), 0⟩
  let s₁ : Fin 2 × Fin 2 → CIELABPixel := fun p ↦ ⟨(cover p).L + 1, (cover p).a, (cover p).b⟩
  let s₂ : Fin 2 × Fin 2 → CIELABPixel := fun p ↦ ⟨(cover p).L + 2, (cover p).a, (cover p).b⟩
  have hd1 : ∀ p, cie94DeltaE (CIE94Params.graphicArts (cover p)) (cover p) (s₁ p) = 1 := by
    intro p
    have hdL : deltaL (cover p) (s₁ p) = -1 := by simp [deltaL, s₁]
    have hdC : deltaC (cover p) (s₁ p) = 0 := by simp [deltaC, chroma, s₁]
    have hdH : deltaH (cover p) (s₁ p) = 0 := by
      unfold deltaH deltaHSq
      rw [hdC]
      simp [s₁]
    unfold cie94DeltaE CIE94Params.graphicArts
    rw [hdL, hdC, hdH]
    norm_num
  have hd2 : ∀ p, cie94DeltaE (CIE94Params.graphicArts (cover p)) (cover p) (s₂ p) = 2 := by
    intro p
    have hdL : deltaL (cover p) (s₂ p) = -2 := by simp [deltaL, s₂]
    have hdC : deltaC (cover p) (s₂ p) = 0 := by simp [deltaC, chroma, s₂]
    have hdH : deltaH (cover p) (s₂ p) = 0 := by
      unfold deltaH deltaHSq
      rw [hdC]
      simp [s₂]
    unfold cie94DeltaE CIE94Params.graphicArts
    rw [hdL, hdC, hdH]
    rw [show (-2 / (1 * 1) : ℝ) ^ 2 + (0 / (1 * (1 + 9 / 200 * chroma (cover p)))) ^ 2 +
        (0 / (1 * (1 + 3 / 200 * chroma (cover p)))) ^ 2 = 2 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hm1 : clMse CIE94Params.graphicArts defaultMaxDeltaE cover s₁ = 1 / 140 := by
    rw [clMse_eq_sum_div]
    simp only [hd1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, defaultMaxDeltaE]
    norm_num
  have hm2 : clMse CIE94Params.graphicArts defaultMaxDeltaE cover s₂ = 2 / 140 := by
    rw [clMse_eq_sum_div]
    simp only [hd2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, defaultMaxDeltaE]
    norm_num
  refine ⟨cover, s₁, s₂, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hL := congrArg CIELABPixel.L heq
    norm_num [cover] at hL
  · rw [hm1]
    norm_num
  · rw [hm1, hm2]
    norm_num
  · unfold imageClPsnr
    rw [hm1, hm2]
    exact clPsnr_strictAnti_mse (by norm_num) (by norm_num) (by norm_num)

end CLPSNRTheory

end Papers.arxiv_2112_14437
