module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saksham Bhushan, Sai Teja Suggala, Arzad A.
   Kherani, Sreejith T. V., "Dimensioning an Indoor SISO RIS-system: Approximations and Equivalence
   Models", arXiv:2105.07383 (v1), https://arxiv.org/abs/2105.07383. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07383.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Continuous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.OrderClosed

/-!
# Exact Calculus and Extremum Classification of Normalized RIS Power

This module formalizes the exact derivative, critical-point characterizations, and monotonicity and
extremum classifications of the normalized single-RIS additional received power
$\widehat{P}_{\mathrm{RIS}}^{Av}(q; p)$ across both the subcritical ('M'-shape, $0 < q < 1/2$)
and supercritical ($\Lambda$-shape, $q \ge 1/2$) height regimes.

## Main declarations

* **Optimal RIS peak geometry**: `one_sub_leftPeakPos`, `one_sub_rightPeakPos`,
  `leftPeakPos_add_rightPeakPos`, `leftPeakPos_nonneg`, `leftPeakPos_le_half`,
  `half_le_rightPeakPos`, `rightPeakPos_le_one`, `leftPeakPos_pos`, `leftPeakPos_lt_half`,
  `half_lt_rightPeakPos`, `rightPeakPos_lt_one`, `strictMonoOn_leftPeakPos`, and
  `strictAntiOn_rightPeakPos`.
* **Derivative, continuity, and node evaluations**: `normalizedExactPower_denom_pos`,
  `hasDerivAt_normalizedExactPower`, `continuous_normalizedExactPower`,
  `normalizedExactPower_zero`, `normalizedExactPower_one`, `normalizedExactPower_midpoint`,
  `normalizedExactPower_leftPeak`, and `normalizedExactPower_rightPeak`.
* **Subcritical ('M'-shape) critical points, monotonicity, and extrema**:
  `deriv_normalizedExactPower_eq_zero_iff_subcritical`,
  `strictMonoOn_normalizedExactPower_Iic_leftPeak`,
  `strictAntiOn_normalizedExactPower_Icc_leftPeak_half`,
  `strictMonoOn_normalizedExactPower_Icc_half_rightPeak`,
  `strictAntiOn_normalizedExactPower_Ici_rightPeak`, `normalizedExactPower_le_peak`,
  `normalizedExactPower_eq_peak_iff`, `normalizedExactPower_midpoint_lt_peak`,
  `normalizedExactPower_strictLocalMin_midpoint`, and `normalizedExactPower_midpoint_le_on_Icc`.
* **Supercritical ($\Lambda$-shape) critical points, extrema, and regime separation**:
  `deriv_normalizedExactPower_eq_zero_iff_supercritical`,
  `strictMonoOn_normalizedExactPower_Iic_half`, `strictAntiOn_normalizedExactPower_Ici_half`,
  `normalizedExactPower_le_midpoint_of_half_le`, `normalizedExactPower_eq_midpoint_iff_of_half_le`,
  `normalizedExactPower_le_four_mul_of_half_le`, `four_mul_lt_normalizedExactPower_leftPeak`, and
  `normalizedExactPower_peak_gt_supercritical`.

## Source correspondence

`arXiv:2105.07383v1` (`main.tex`, Section III):
* Lines 220–222 and 590: extremum locations, 'M'-shape vs. $\Lambda$-shape regime
  classification, and normalized height monotonicity across all declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_07383

/-! ### 1. Peak Positions and Subcritical Geometry -/

/-- Midpoint reflection identity `1 - leftPeakPos q = rightPeakPos q`. -/
@[simp, grind =]
theorem one_sub_leftPeakPos (q : ℝ) : 1 - leftPeakPos q = rightPeakPos q := by
  rw [leftPeakPos_def, rightPeakPos_def]
  ring

/-- Midpoint reflection identity `1 - rightPeakPos q = leftPeakPos q`. -/
@[simp, grind =]
theorem one_sub_rightPeakPos (q : ℝ) : 1 - rightPeakPos q = leftPeakPos q := by
  rw [leftPeakPos_def, rightPeakPos_def]
  ring

/-- Sum of the symmetric peak coordinates `leftPeakPos q + rightPeakPos q = 1`. -/
theorem leftPeakPos_add_rightPeakPos (q : ℝ) :
    leftPeakPos q + rightPeakPos q = 1 := by
  rw [leftPeakPos_def, rightPeakPos_def]
  ring

/-- Nonnegativity of `leftPeakPos q` for every `q : ℝ`. -/
theorem leftPeakPos_nonneg (q : ℝ) : 0 ≤ leftPeakPos q := by
  rw [leftPeakPos_def]
  have hle : Real.sqrt (1 - 4 * q ^ 2) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    nlinarith [sq_nonneg q]
  linarith

/-- Upper bound `leftPeakPos q ≤ 1 / 2` for every `q : ℝ`. -/
theorem leftPeakPos_le_half (q : ℝ) : leftPeakPos q ≤ 1 / 2 := by
  rw [leftPeakPos_def]
  linarith [Real.sqrt_nonneg (1 - 4 * q ^ 2)]

/-- Lower bound `1 / 2 ≤ rightPeakPos q` for every `q : ℝ`. -/
theorem half_le_rightPeakPos (q : ℝ) : 1 / 2 ≤ rightPeakPos q := by
  rw [rightPeakPos_def]
  linarith [Real.sqrt_nonneg (1 - 4 * q ^ 2)]

/-- Upper bound `rightPeakPos q ≤ 1` for every `q : ℝ`. -/
theorem rightPeakPos_le_one (q : ℝ) : rightPeakPos q ≤ 1 := by
  rw [← one_sub_leftPeakPos]
  linarith [leftPeakPos_nonneg q]

/-- Strict positivity `0 < leftPeakPos q` for `0 < q ≤ 1 / 2`. -/
theorem leftPeakPos_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    0 < leftPeakPos q := by
  rw [leftPeakPos_def]
  have hlt : Real.sqrt (1 - 4 * q ^ 2) < 1 := by
    rw [Real.sqrt_lt (by nlinarith) zero_le_one]
    nlinarith [sq_pos_of_pos hq0]
  linarith

/-- Strict midpoint separation `leftPeakPos q < 1 / 2` in the subcritical regime `0 < q < 1 / 2`. -/
theorem leftPeakPos_lt_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    leftPeakPos q < 1 / 2 := by
  rw [leftPeakPos_def]
  have hPos : 0 < Real.sqrt (1 - 4 * q ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith
  linarith

/-- Strict midpoint separation `1 / 2 < rightPeakPos q` in the subcritical regime
`0 < q < 1 / 2`. -/
theorem half_lt_rightPeakPos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    1 / 2 < rightPeakPos q := by
  rw [← one_sub_leftPeakPos]
  linarith [leftPeakPos_lt_half hq0 hq1]

/-- Strict endpoint separation `rightPeakPos q < 1` for `0 < q ≤ 1 / 2`. -/
theorem rightPeakPos_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    rightPeakPos q < 1 := by
  rw [← one_sub_leftPeakPos]
  linarith [leftPeakPos_pos hq0 hq1]

/-- Strict monotonicity of `leftPeakPos` on `(0, 1 / 2)`: as the normalized height `q` decreases
toward `0`, the left peak `leftPeakPos q` moves strictly toward the transmitter endpoint `0`. -/
theorem strictMonoOn_leftPeakPos :
    StrictMonoOn leftPeakPos (Set.Ioo 0 (1 / 2)) := by
  rintro q₁ ⟨hq₁0, hq₁1⟩ q₂ ⟨hq₂0, hq₂1⟩ hq
  rw [leftPeakPos_def, leftPeakPos_def]
  have hSqLt : q₁ ^ 2 < q₂ ^ 2 := by nlinarith
  have hRadNonneg : 0 ≤ 1 - 4 * q₂ ^ 2 := by nlinarith
  have hSqrtLt : Real.sqrt (1 - 4 * q₂ ^ 2) < Real.sqrt (1 - 4 * q₁ ^ 2) :=
    Real.sqrt_lt_sqrt hRadNonneg (by linarith)
  linarith

/-- Strict antitonicity of `rightPeakPos` on `(0, 1 / 2)`: as the normalized height `q` decreases
toward `0`, the right peak `rightPeakPos q` moves strictly toward the receiver endpoint `1`. -/
theorem strictAntiOn_rightPeakPos :
    StrictAntiOn rightPeakPos (Set.Ioo 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hq
  rw [← one_sub_leftPeakPos, ← one_sub_leftPeakPos]
  linarith [strictMonoOn_leftPeakPos hq₁ hq₂ hq]

/-- Quadratic identity `leftPeakPos q ^ 2 + q ^ 2 = leftPeakPos q` for `4 * q ^ 2 ≤ 1`. -/
theorem leftPeakPos_sq_add_sq {q : ℝ} (hq : 4 * q ^ 2 ≤ 1) :
    leftPeakPos q ^ 2 + q ^ 2 = leftPeakPos q := by
  rw [leftPeakPos_def]
  have hsq : Real.sqrt (1 - 4 * q ^ 2) ^ 2 = 1 - 4 * q ^ 2 :=
    Real.sq_sqrt (by linarith)
  nlinarith

/-- Reflected quadratic identity `(1 - leftPeakPos q) ^ 2 + q ^ 2 = 1 - leftPeakPos q` for
`4 * q ^ 2 ≤ 1`. -/
theorem one_sub_leftPeakPos_sq_add_sq {q : ℝ} (hq : 4 * q ^ 2 ≤ 1) :
    (1 - leftPeakPos q) ^ 2 + q ^ 2 = 1 - leftPeakPos q := by
  have h := leftPeakPos_sq_add_sq hq
  linarith

/-- Vieta product identity `leftPeakPos q * (1 - leftPeakPos q) = q ^ 2` for `4 * q ^ 2 ≤ 1`. -/
theorem leftPeakPos_mul_one_sub {q : ℝ} (hq : 4 * q ^ 2 ≤ 1) :
    leftPeakPos q * (1 - leftPeakPos q) = q ^ 2 := by
  have h := leftPeakPos_sq_add_sq hq
  linarith

/-- Factored quadratic identity `4 * (p - leftPeakPos q) * (p - rightPeakPos q) =
4 * p ^ 2 - 4 * p + 4 * q ^ 2` for `4 * q ^ 2 ≤ 1`. -/
theorem four_mul_sub_peaks_eq {q : ℝ} (hq : 4 * q ^ 2 ≤ 1) (p : ℝ) :
    4 * (p - leftPeakPos q) * (p - rightPeakPos q) = 4 * p ^ 2 - 4 * p + 4 * q ^ 2 := by
  rw [leftPeakPos_def, rightPeakPos_def]
  have hsq : Real.sqrt (1 - 4 * q ^ 2) ^ 2 = 1 - 4 * q ^ 2 :=
    Real.sq_sqrt (by linarith)
  nlinarith

/-- Upper bound `q < 1 / 2` whenever `q ≤ 1 / (2 * Real.sqrt 2)`. -/
private lemma lt_half_of_le_inv_two_sqrt_two {q : ℝ} (hq : q ≤ 1 / (2 * Real.sqrt 2)) :
    q < 1 / 2 := by
  have hSqrtGt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hInvLt : 1 / (2 * Real.sqrt 2) < 1 / 2 :=
    one_div_lt_one_div_of_lt zero_lt_two (by linarith)
  exact lt_of_le_of_lt hq hInvLt

/-! ### 2. Exact Denominator Algebra, Derivative, and Node Evaluations -/

private lemma normalizedExactPower_symm_aux (S q p : ℝ) :
    normalizedExactPower S q (1 - p) = normalizedExactPower S q p := by
  simp only [normalizedExactPower_eq]
  ring

private lemma normalizedExactPower_denom_eq (q p : ℝ) :
    (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) = (p * (1 - p) - q ^ 2) ^ 2 + q ^ 2 := by
  ring

private lemma normalizedExactPower_denom_midpoint_sub (q p : ℝ) :
    (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) - (4 * q ^ 2 + 1) ^ 2 / 16 =
      (p - 1 / 2) ^ 4 + (4 * q ^ 2 - 1) / 2 * (p - 1 / 2) ^ 2 := by
  ring

/-- Strict positivity of the normalized path-loss denominator whenever `q ≠ 0`. -/
theorem normalizedExactPower_denom_pos {q : ℝ} (hq : q ≠ 0) (p : ℝ) :
    0 < (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) := by
  rw [normalizedExactPower_denom_eq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hq)

private lemma normalizedExactPower_denom_ne_zero {q : ℝ} (hq : q ≠ 0) (p : ℝ) :
    (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) ≠ 0 :=
  (normalizedExactPower_denom_pos hq p).ne'

/-- Exact derivative of `p ↦ normalizedExactPower S q p` for `q ≠ 0`. -/
theorem hasDerivAt_normalizedExactPower (S : ℝ) {q : ℝ} (hq : q ≠ 0) (p : ℝ) :
    HasDerivAt (fun p ↦ normalizedExactPower S q p)
      (-S * (p - 1 / 2) * (4 * p ^ 2 - 4 * p + 4 * q ^ 2) /
        ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2) p := by
  have hFun :
      (fun x ↦ normalizedExactPower S q x) =
        fun x ↦ S / ((x ^ 2 + q ^ 2) * ((1 - x) ^ 2 + q ^ 2)) :=
    funext fun x ↦ normalizedExactPower_eq S q x
  rw [hFun]
  have hp1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + q ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).add_const (q ^ 2)
  have hp2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2 + q ^ 2) (-2 * (1 - p)) p := by
    have hSub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    have hPow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - p) ^ 1 * (-1)) p :=
      (hasDerivAt_pow 2 (1 - p)).comp p hSub
    convert hPow.add_const (q ^ 2) using 1
    ring
  have hDen :
      HasDerivAt (fun x : ℝ ↦ (x ^ 2 + q ^ 2) * ((1 - x) ^ 2 + q ^ 2))
        ((p - 1 / 2) * (4 * p ^ 2 - 4 * p + 4 * q ^ 2)) p := by
    convert hp1.mul hp2 using 1
    ring
  convert (hasDerivAt_const p S).div hDen (normalizedExactPower_denom_ne_zero hq p) using 1
  ring

private lemma deriv_normalizedExactPower (S : ℝ) {q : ℝ} (hq : q ≠ 0) (p : ℝ) :
    deriv (fun p ↦ normalizedExactPower S q p) p =
      -S * (p - 1 / 2) * (4 * p ^ 2 - 4 * p + 4 * q ^ 2) /
        ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 :=
  (hasDerivAt_normalizedExactPower S hq p).deriv

/-- Global continuity of `p ↦ normalizedExactPower S q p` on `ℝ` whenever `q ≠ 0`. -/
theorem continuous_normalizedExactPower (S : ℝ) {q : ℝ} (hq : q ≠ 0) :
    Continuous (fun p ↦ normalizedExactPower S q p) :=
  continuous_iff_continuousAt.mpr fun p ↦
    (hasDerivAt_normalizedExactPower S hq p).continuousAt

/-- Exact value of `normalizedExactPower S q` at the transmitter endpoint `p = 0` for `q ≠ 0`. -/
theorem normalizedExactPower_zero (S : ℝ) {q : ℝ} (hq : q ≠ 0) :
    normalizedExactPower S q 0 = S / (q ^ 2 * (q ^ 2 + 1)) := by
  rw [normalizedExactPower_eq]
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have h1q : q ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact value of `normalizedExactPower S q` at the receiver endpoint `p = 1` for `q ≠ 0`. -/
theorem normalizedExactPower_one (S : ℝ) {q : ℝ} (hq : q ≠ 0) :
    normalizedExactPower S q 1 = S / (q ^ 2 * (q ^ 2 + 1)) := by
  rw [← normalizedExactPower_symm_aux, sub_self, normalizedExactPower_zero S hq]

/-- Exact value of `normalizedExactPower S q` at the corridor midpoint `p = 1 / 2`. -/
theorem normalizedExactPower_midpoint (S q : ℝ) :
    normalizedExactPower S q (1 / 2) = 16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  rw [normalizedExactPower_eq]
  have hNe : ((1 / 2 : ℝ) ^ 2 + q ^ 2) * ((1 - 1 / 2 : ℝ) ^ 2 + q ^ 2) ≠ 0 := by positivity
  have hNe2 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact value of `normalizedExactPower S q` at the left peak `leftPeakPos q` for
`0 < q < 1 / 2`. -/
theorem normalizedExactPower_leftPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    normalizedExactPower S q (leftPeakPos q) = S / q ^ 2 := by
  have h4q : 4 * q ^ 2 ≤ 1 := by nlinarith
  rw [normalizedExactPower_eq, leftPeakPos_sq_add_sq h4q,
    one_sub_leftPeakPos_sq_add_sq h4q, leftPeakPos_mul_one_sub h4q]

/-- Exact value of `normalizedExactPower S q` at the right peak `rightPeakPos q` for
`0 < q < 1 / 2`. -/
theorem normalizedExactPower_rightPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    normalizedExactPower S q (rightPeakPos q) = S / q ^ 2 := by
  rw [← one_sub_leftPeakPos, normalizedExactPower_symm_aux,
    normalizedExactPower_leftPeak S hq0 hq1]

/-! ### 3. Subcritical ('M'-Shape) Extremum Classification (`0 < q < 1 / 2`) -/

/-- Exact critical-point characterization of `normalizedExactPower S q` in the subcritical
('M'-shape) regime `0 < q < 1 / 2` with `S ≠ 0`: `deriv (normalizedExactPower S q) p = 0` iff
`p = leftPeakPos q`, `p = 1 / 2`, or `p = rightPeakPos q`. -/
theorem deriv_normalizedExactPower_eq_zero_iff_subcritical {S q : ℝ}
    (hS : S ≠ 0) (hq0 : 0 < q) (hq1 : q < 1 / 2) (p : ℝ) :
    deriv (normalizedExactPower S q) p = 0 ↔
      p = leftPeakPos q ∨ p = 1 / 2 ∨ p = rightPeakPos q := by
  have hDeriv :
      deriv (normalizedExactPower S q) p =
        -S * (p - 1 / 2) * (4 * p ^ 2 - 4 * p + 4 * q ^ 2) /
          ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 :=
    deriv_normalizedExactPower S hq0.ne' p
  have h4q : 4 * q ^ 2 ≤ 1 := by nlinarith
  have hDenNe : ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (normalizedExactPower_denom_pos hq0.ne' p)).ne'
  rw [hDeriv, ← four_mul_sub_peaks_eq h4q p, div_eq_zero_iff]
  have hFour : (4 : ℝ) ≠ 0 := by norm_num
  simp only [hDenNe, or_false, mul_eq_zero, neg_eq_zero, hS, hFour, false_or, sub_eq_zero]
  tauto

/-- Strict monotonicity of `normalizedExactPower S q` on `(-∞, leftPeakPos q]` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictMonoOn_normalizedExactPower_Iic_leftPeak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictMonoOn (fun p ↦ normalizedExactPower S q p) (Set.Iic (leftPeakPos q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_normalizedExactPower S hq0.ne').continuousOn
  intro p hp
  rw [interior_Iic, Set.mem_Iio] at hp
  rw [deriv_normalizedExactPower S hq0.ne' p]
  have hDenPos : 0 < ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 :=
    sq_pos_of_pos (normalizedExactPower_denom_pos hq0.ne' p)
  refine div_pos ?_ hDenPos
  have h4q : 4 * q ^ 2 ≤ 1 := by nlinarith
  rw [← four_mul_sub_peaks_eq h4q p]
  have hL : leftPeakPos q < 1 / 2 := leftPeakPos_lt_half hq0 hq1
  have hR : 1 / 2 < rightPeakPos q := half_lt_rightPeakPos hq0 hq1
  have h1 : 0 < -S * (p - 1 / 2) := by nlinarith
  have h2 : 0 < 4 * (p - leftPeakPos q) * (p - rightPeakPos q) := by nlinarith
  exact mul_pos h1 h2

/-- Strict antitonicity of `normalizedExactPower S q` on `[leftPeakPos q, 1 / 2]` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictAntiOn_normalizedExactPower_Icc_leftPeak_half {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictAntiOn (fun p ↦ normalizedExactPower S q p) (Set.Icc (leftPeakPos q) (1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_normalizedExactPower S hq0.ne').continuousOn
  intro p hp
  rw [interior_Icc, Set.mem_Ioo] at hp
  rw [deriv_normalizedExactPower S hq0.ne' p]
  have hDenPos : 0 < ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 :=
    sq_pos_of_pos (normalizedExactPower_denom_pos hq0.ne' p)
  refine div_neg_of_neg_of_pos ?_ hDenPos
  have h4q : 4 * q ^ 2 ≤ 1 := by nlinarith
  rw [← four_mul_sub_peaks_eq h4q p]
  have hR : 1 / 2 < rightPeakPos q := half_lt_rightPeakPos hq0 hq1
  have h1 : 0 < -S * (p - 1 / 2) := by nlinarith [hp.2]
  have h2 : 4 * (p - leftPeakPos q) * (p - rightPeakPos q) < 0 := by nlinarith [hp.1, hp.2]
  exact mul_neg_of_pos_of_neg h1 h2

/-- Strict monotonicity of `normalizedExactPower S q` on `[1 / 2, rightPeakPos q]` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictMonoOn_normalizedExactPower_Icc_half_rightPeak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictMonoOn (fun p ↦ normalizedExactPower S q p) (Set.Icc (1 / 2) (rightPeakPos q)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  have hs1 := normalizedExactPower_symm_aux S q p₁
  have hs2 := normalizedExactPower_symm_aux S q p₂
  rw [← hs1, ← hs2]
  have hAnti := strictAntiOn_normalizedExactPower_Icc_leftPeak_half hS hq0 hq1
  have h1 : 1 - p₁ ∈ Set.Icc (leftPeakPos q) (1 / 2) :=
    ⟨by rw [← one_sub_rightPeakPos]; linarith [hp₁.2], by linarith [hp₁.1]⟩
  have h2 : 1 - p₂ ∈ Set.Icc (leftPeakPos q) (1 / 2) :=
    ⟨by rw [← one_sub_rightPeakPos]; linarith [hp₂.2], by linarith [hp₂.1]⟩
  exact hAnti h2 h1 (by linarith)

/-- Strict antitonicity of `normalizedExactPower S q` on `[rightPeakPos q, +∞)` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictAntiOn_normalizedExactPower_Ici_rightPeak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictAntiOn (fun p ↦ normalizedExactPower S q p) (Set.Ici (rightPeakPos q)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  have hs1 := normalizedExactPower_symm_aux S q p₁
  have hs2 := normalizedExactPower_symm_aux S q p₂
  rw [← hs1, ← hs2]
  have hMono := strictMonoOn_normalizedExactPower_Iic_leftPeak hS hq0 hq1
  have h1 : 1 - p₁ ∈ Set.Iic (leftPeakPos q) := by
    rw [Set.mem_Iic, ← one_sub_rightPeakPos]
    linarith [Set.mem_Ici.mp hp₁]
  have h2 : 1 - p₂ ∈ Set.Iic (leftPeakPos q) := by
    rw [Set.mem_Iic, ← one_sub_rightPeakPos]
    linarith [Set.mem_Ici.mp hp₂]
  exact hMono h2 h1 (by linarith)

/-- Global upper bound `normalizedExactPower S q p ≤ S / q ^ 2` for all `p : ℝ` when `0 ≤ S` and
`0 < q`. -/
theorem normalizedExactPower_le_peak {S q : ℝ} (hS : 0 ≤ S) (hq0 : 0 < q) (p : ℝ) :
    normalizedExactPower S q p ≤ S / q ^ 2 := by
  rw [normalizedExactPower_eq]
  have hDenGe : q ^ 2 ≤ (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) := by
    rw [normalizedExactPower_denom_eq]
    linarith [sq_nonneg (p * (1 - p) - q ^ 2)]
  exact div_le_div_of_nonneg_left hS (sq_pos_of_pos hq0) hDenGe

/-- Exact characterization of global maximizers of `normalizedExactPower S q` in the subcritical
regime `0 < q < 1 / 2` with `0 < S`: equality `normalizedExactPower S q p = S / q ^ 2` holds iff
`p = leftPeakPos q` or `p = rightPeakPos q`. -/
theorem normalizedExactPower_eq_peak_iff {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) (p : ℝ) :
    normalizedExactPower S q p = S / q ^ 2 ↔ p = leftPeakPos q ∨ p = rightPeakPos q := by
  constructor
  · intro hEq
    rw [normalizedExactPower_eq] at hEq
    have hDenPos : 0 < (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) :=
      normalizedExactPower_denom_pos hq0.ne' p
    have hQPos : 0 < q ^ 2 := sq_pos_of_pos hq0
    have hDenEq : (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) = q ^ 2 := by
      field_simp at hEq
      linarith
    rw [normalizedExactPower_denom_eq] at hDenEq
    have hSqZero : (p * (1 - p) - q ^ 2) ^ 2 = 0 := by linarith
    have hQuad : 4 * p ^ 2 - 4 * p + 4 * q ^ 2 = 0 := by
      have hInner : p * (1 - p) - q ^ 2 = 0 := sq_eq_zero_iff.mp hSqZero
      linarith
    have h4q : 4 * q ^ 2 ≤ 1 := by nlinarith
    rw [← four_mul_sub_peaks_eq h4q p] at hQuad
    rcases mul_eq_zero.mp hQuad with hLeft | hRight
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl)
    · exact normalizedExactPower_leftPeak S hq0 hq1
    · exact normalizedExactPower_rightPeak S hq0 hq1

/-- Strict local-minimum separation at the corridor midpoint `p = 1 / 2` in the subcritical regime
`0 < q < 1 / 2` with `0 < S`: `normalizedExactPower S q (1 / 2) < S / q ^ 2`. -/
theorem normalizedExactPower_midpoint_lt_peak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    normalizedExactPower S q (1 / 2) < S / q ^ 2 := by
  refine lt_of_le_of_ne (normalizedExactPower_le_peak hS.le hq0 (1 / 2)) ?_
  intro hEq
  rcases (normalizedExactPower_eq_peak_iff hS hq0 hq1 (1 / 2)).mp hEq with hL | hR
  · linarith [leftPeakPos_lt_half hq0 hq1]
  · linarith [half_lt_rightPeakPos hq0 hq1]

/-- Strict local minimality of the corridor midpoint `p = 1 / 2` across the entire open
interior valley `(leftPeakPos q, rightPeakPos q)` in the subcritical regime `0 < q < 1 / 2`
with `0 < S`. -/
theorem normalizedExactPower_strictLocalMin_midpoint {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Ioo (leftPeakPos q) (rightPeakPos q)) (hpNe : p ≠ 1 / 2) :
    normalizedExactPower S q (1 / 2) < normalizedExactPower S q p := by
  rcases lt_or_gt_of_ne hpNe with hpLt | hpGt
  · exact strictAntiOn_normalizedExactPower_Icc_leftPeak_half hS hq0 hq1
      ⟨hp.1.le, hpLt.le⟩ ⟨(leftPeakPos_lt_half hq0 hq1).le, le_rfl⟩ hpLt
  · exact strictMonoOn_normalizedExactPower_Icc_half_rightPeak hS hq0 hq1
      ⟨le_rfl, (half_lt_rightPeakPos hq0 hq1).le⟩ ⟨hpGt.le, hp.2.le⟩ hpGt

/-- Global minimality of the corridor midpoint `p = 1 / 2` on `[0, 1]` for
`normalizedExactPower S q` whenever `0 < q ≤ 1 / (2 * Real.sqrt 2)` and `0 ≤ S`. -/
theorem normalizedExactPower_midpoint_le_on_Icc {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq : q ≤ 1 / (2 * Real.sqrt 2))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    normalizedExactPower S q (1 / 2) ≤ normalizedExactPower S q p := by
  rw [normalizedExactPower_midpoint, normalizedExactPower_eq]
  have hDenPos : 0 < (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) :=
    normalizedExactPower_denom_pos hq0.ne' p
  have hQPos : 0 < 2 * Real.sqrt 2 := by positivity
  have hMul : 2 * Real.sqrt 2 * q ≤ 1 := (le_div_iff₀' hQPos).mp hq
  have h8q : 8 * q ^ 2 ≤ 1 := by
    have hSq : (2 * Real.sqrt 2 * q) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMul 2
    have hSqrtSq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hDenLe : (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) ≤ (4 * q ^ 2 + 1) ^ 2 / 16 := by
    have hU1 : 0 ≤ 1 / 4 - p * (1 - p) := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hU0 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hU2 : 0 ≤ 1 / 4 + p * (1 - p) - 2 * q ^ 2 := by linarith
    have hProd : 0 ≤ (1 / 4 - p * (1 - p)) * (1 / 4 + p * (1 - p) - 2 * q ^ 2) :=
      mul_nonneg hU1 hU2
    have hId :
        (4 * q ^ 2 + 1) ^ 2 / 16 - (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) =
          (1 / 4 - p * (1 - p)) * (1 / 4 + p * (1 - p) - 2 * q ^ 2) := by
      ring
    linarith
  have hDiv :
      S / ((4 * q ^ 2 + 1) ^ 2 / 16) ≤ S / ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) :=
    div_le_div_of_nonneg_left hS hDenPos hDenLe
  have hEq16 : 16 * S / (4 * q ^ 2 + 1) ^ 2 = S / ((4 * q ^ 2 + 1) ^ 2 / 16) := by
    have h4q1 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  linarith

/-! ### 4. Supercritical ($\Lambda$-Shape) Extremum Classification (`1 / 2 ≤ q`) -/

/-- Exact critical-point characterization of `normalizedExactPower S q` in the supercritical
($\Lambda$-shape) regime `1 / 2 ≤ q` with `S ≠ 0`: `p = 1 / 2` is the unique critical point. -/
theorem deriv_normalizedExactPower_eq_zero_iff_supercritical {S q : ℝ}
    (hS : S ≠ 0) (hq : 1 / 2 ≤ q) (p : ℝ) :
    deriv (normalizedExactPower S q) p = 0 ↔ p = 1 / 2 := by
  have hqPos : 0 < q := by linarith
  have hDeriv :
      deriv (normalizedExactPower S q) p =
        -S * (p - 1 / 2) * (4 * p ^ 2 - 4 * p + 4 * q ^ 2) /
          ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 :=
    deriv_normalizedExactPower S hqPos.ne' p
  have hDenNe : ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (normalizedExactPower_denom_pos hqPos.ne' p)).ne'
  rw [hDeriv, div_eq_zero_iff]
  simp only [hDenNe, or_false, mul_eq_zero, neg_eq_zero, hS, false_or]
  constructor
  · rintro (hMid | hPoly)
    · exact sub_eq_zero.mp hMid
    · have h4q : 0 ≤ 4 * q ^ 2 - 1 := by nlinarith
      have hId : 4 * p ^ 2 - 4 * p + 4 * q ^ 2 = 4 * (p - 1 / 2) ^ 2 + (4 * q ^ 2 - 1) := by
        ring
      have hSqLe : (p - 1 / 2) ^ 2 ≤ 0 := by nlinarith
      have hSqZero : (p - 1 / 2) ^ 2 = 0 := le_antisymm hSqLe (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSqZero)
  · rintro rfl
    exact Or.inl (sub_self _)

/-- Strict monotonicity of `normalizedExactPower S q` on `(-∞, 1 / 2]` in the supercritical regime
`1 / 2 ≤ q` with `0 < S`. -/
theorem strictMonoOn_normalizedExactPower_Iic_half {S q : ℝ}
    (hS : 0 < S) (hq : 1 / 2 ≤ q) :
    StrictMonoOn (fun p ↦ normalizedExactPower S q p) (Set.Iic (1 / 2)) := by
  have hqPos : 0 < q := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_normalizedExactPower S hqPos.ne').continuousOn
  intro p hp
  rw [interior_Iic, Set.mem_Iio] at hp
  rw [deriv_normalizedExactPower S hqPos.ne' p]
  have hDenPos : 0 < ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ^ 2 :=
    sq_pos_of_pos (normalizedExactPower_denom_pos hqPos.ne' p)
  refine div_pos ?_ hDenPos
  have h4q : 0 ≤ 4 * q ^ 2 - 1 := by nlinarith
  have hPoly : 0 < 4 * p ^ 2 - 4 * p + 4 * q ^ 2 := by
    have hId : 4 * p ^ 2 - 4 * p + 4 * q ^ 2 = 4 * (p - 1 / 2) ^ 2 + (4 * q ^ 2 - 1) := by ring
    have hSq : 0 < (p - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp.ne)
    linarith
  have h1 : 0 < -S * (p - 1 / 2) := by nlinarith
  exact mul_pos h1 hPoly

/-- Strict antitonicity of `normalizedExactPower S q` on `[1 / 2, +∞)` in the supercritical regime
`1 / 2 ≤ q` with `0 < S`. -/
theorem strictAntiOn_normalizedExactPower_Ici_half {S q : ℝ}
    (hS : 0 < S) (hq : 1 / 2 ≤ q) :
    StrictAntiOn (fun p ↦ normalizedExactPower S q p) (Set.Ici (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  have hs1 := normalizedExactPower_symm_aux S q p₁
  have hs2 := normalizedExactPower_symm_aux S q p₂
  rw [← hs1, ← hs2]
  have h1 : (1 / 2 : ℝ) ≤ p₁ := hp₁
  have h2 : (1 / 2 : ℝ) ≤ p₂ := hp₂
  have hm1 : 1 - p₂ ≤ 1 / 2 := by linarith
  have hm2 : 1 - p₁ ≤ 1 / 2 := by linarith
  exact strictMonoOn_normalizedExactPower_Iic_half hS hq hm1 hm2 (by linarith)

/-- Global upper bound `normalizedExactPower S q p ≤ 16 * S / (4 * q ^ 2 + 1) ^ 2` for all `p : ℝ`
in the supercritical regime `1 / 2 ≤ q` with `0 ≤ S`. -/
theorem normalizedExactPower_le_midpoint_of_half_le {S q : ℝ}
    (hS : 0 ≤ S) (hq : 1 / 2 ≤ q) (p : ℝ) :
    normalizedExactPower S q p ≤ 16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  have h4qPos : 0 < (4 * q ^ 2 + 1) ^ 2 / 16 := by positivity
  have hDenGe : (4 * q ^ 2 + 1) ^ 2 / 16 ≤ (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) := by
    have hId := normalizedExactPower_denom_midpoint_sub q p
    have h4q : 0 ≤ (4 * q ^ 2 - 1) / 2 := by nlinarith
    have hNonneg : 0 ≤ (p - 1 / 2) ^ 4 + (4 * q ^ 2 - 1) / 2 * (p - 1 / 2) ^ 2 :=
      add_nonneg (by positivity) (mul_nonneg h4q (sq_nonneg _))
    linarith
  rw [normalizedExactPower_eq]
  have hDiv :
      S / ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) ≤ S / ((4 * q ^ 2 + 1) ^ 2 / 16) :=
    div_le_div_of_nonneg_left hS h4qPos hDenGe
  have hEq16 : S / ((4 * q ^ 2 + 1) ^ 2 / 16) = 16 * S / (4 * q ^ 2 + 1) ^ 2 := by
    have h4q1 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  linarith

/-- Uniqueness of the global maximum at `p = 1 / 2` in the supercritical regime `1 / 2 ≤ q` with
`0 < S`: `normalizedExactPower S q p = 16 * S / (4 * q ^ 2 + 1) ^ 2 ↔ p = 1 / 2`. -/
theorem normalizedExactPower_eq_midpoint_iff_of_half_le {S q : ℝ}
    (hS : 0 < S) (hq : 1 / 2 ≤ q) (p : ℝ) :
    normalizedExactPower S q p = 16 * S / (4 * q ^ 2 + 1) ^ 2 ↔ p = 1 / 2 := by
  constructor
  · intro hEq
    rw [normalizedExactPower_eq] at hEq
    have hqPos : 0 < q := by linarith
    have hDenPos : 0 < (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) :=
      normalizedExactPower_denom_pos hqPos.ne' p
    have h4q1Pos : 0 < (4 * q ^ 2 + 1) ^ 2 := by positivity
    have hDenEq : (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) = (4 * q ^ 2 + 1) ^ 2 / 16 := by
      field_simp at hEq
      linarith
    have hId := normalizedExactPower_denom_midpoint_sub q p
    have h4q : 0 ≤ (4 * q ^ 2 - 1) / 2 := by nlinarith
    have hTerm2 : 0 ≤ (4 * q ^ 2 - 1) / 2 * (p - 1 / 2) ^ 2 :=
      mul_nonneg h4q (sq_nonneg _)
    have hPow4 : (p - 1 / 2) ^ 4 = 0 := by
      have hPow4Nonneg : 0 ≤ (p - 1 / 2) ^ 4 := by positivity
      linarith
    have hSub : p - 1 / 2 = 0 := eq_zero_of_pow_eq_zero hPow4
    linarith
  · rintro rfl
    exact normalizedExactPower_midpoint S q

/-- Every supercritical value of `normalizedExactPower S q` (`1 / 2 ≤ q`, `0 ≤ S`) is bounded above
by `4 * S`. -/
theorem normalizedExactPower_le_four_mul_of_half_le {S q : ℝ}
    (hS : 0 ≤ S) (hq : 1 / 2 ≤ q) (p : ℝ) :
    normalizedExactPower S q p ≤ 4 * S := by
  have hMid := normalizedExactPower_le_midpoint_of_half_le hS hq p
  have h4q : 1 ≤ 4 * q ^ 2 := by nlinarith
  have hDenGe : (4 : ℝ) ≤ (4 * q ^ 2 + 1) ^ 2 := by nlinarith
  have hDiv : 16 * S / (4 * q ^ 2 + 1) ^ 2 ≤ 16 * S / 4 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hDenGe
  linarith

/-- In the subcritical regime `0 < q < 1 / 2` with `0 < S`, the optimal RIS peak strictly exceeds
`4 * S`. -/
theorem four_mul_lt_normalizedExactPower_leftPeak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    4 * S < normalizedExactPower S q (leftPeakPos q) := by
  rw [normalizedExactPower_leftPeak S hq0 hq1]
  have hQLt : q ^ 2 < 1 / 4 := by nlinarith
  have hDiv : S / (1 / 4) < S / q ^ 2 :=
    div_lt_div_of_pos_left hS (sq_pos_of_pos hq0) hQLt
  linarith

/-- Strict regime separation between subcritical (`0 < q₁ < 1 / 2`) peak power and supercritical
(`1 / 2 ≤ q₂`) midpoint power for `0 < S`. -/
theorem normalizedExactPower_peak_gt_supercritical {S q₁ q₂ : ℝ}
    (hS : 0 < S) (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1 / 2) (hq₂ : 1 / 2 ≤ q₂) :
    normalizedExactPower S q₂ (1 / 2) < normalizedExactPower S q₁ (leftPeakPos q₁) :=
  (normalizedExactPower_le_four_mul_of_half_le hS.le hq₂ (1 / 2)).trans_lt
    (four_mul_lt_normalizedExactPower_leftPeak hS hq₁0 hq₁1)

/-- Pointwise strict antitonicity of `q ↦ normalizedExactPower S q p` on `(0, ∞)` for `0 < S`
and every fixed `p : ℝ`. -/
theorem normalizedExactPower_strictAntiOn_q {S : ℝ} (hS : 0 < S) (p : ℝ) :
    StrictAntiOn (fun q ↦ normalizedExactPower S q p) (Set.Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hq
  dsimp only
  rw [normalizedExactPower_eq, normalizedExactPower_eq]
  have h1 : p ^ 2 + q₁ ^ 2 < p ^ 2 + q₂ ^ 2 := by nlinarith [Set.mem_Ioi.mp hq₁]
  have h2 : (1 - p) ^ 2 + q₁ ^ 2 < (1 - p) ^ 2 + q₂ ^ 2 := by nlinarith [Set.mem_Ioi.mp hq₁]
  have hp1 : 0 < p ^ 2 + q₁ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hq₁)
  have hp2 : 0 < (1 - p) ^ 2 + q₁ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hq₁)
  have hDenLt :
      (p ^ 2 + q₁ ^ 2) * ((1 - p) ^ 2 + q₁ ^ 2) <
        (p ^ 2 + q₂ ^ 2) * ((1 - p) ^ 2 + q₂ ^ 2) :=
    mul_lt_mul h1 h2.le hp2 (hp1.trans h1).le
  exact div_lt_div_of_pos_left hS (mul_pos hp1 hp2) hDenLt

end Papers.arxiv_2105_07383
