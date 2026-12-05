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

public import PaperLib.MeasureTheory.Integral.SuperlevelInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_07383.Defs
public import Papers.arxiv_2105_07383.ExtremaAnalysis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Analytical Level-Set Scheduler, Superlevel Optimality, and Usable-Span Monotonicity

Extrema and threshold relations, the exact analytical level-set scheduler (`exactRightOffset`,
`exactLeftOffset`, `exactSpan`, `exactAssignedPower`), target-power threshold uniqueness, and the
Section V superlevel optimality and universal usable-span monotonicity theorems powered by
`PaperLib.MeasureTheory.Integral.SuperlevelInterval`.

## Main declarations

* **Extrema values and normalized threshold ratio**: `normalizedExactPower_leftPeak_eq_pMax`,
  `normalizedExactPower_midpoint_eq_pMin`, `normalizedExactPower_zero_eq_pEdge`, `pMax_scale`,
  `pMin_scale`, `pEdge_scale`, `pMin_lt_pMax`, `pMin_le_pEdge`, `pEdge_lt_pMax`,
  `thresholdLevel_scale`, `normalizedThreshold_thresholdLevel`,
  `thresholdLevel_normalizedThreshold`, `normalizedThreshold_scale_invariant`,
  `criticalThreshold_nonneg`, `criticalThreshold_lt_one`, and `strictAntiOn_pMax`.
* **Exact analytical level-set scheduler**: `exactRightOffset`, `exactLeftOffset`, `exactSpan`,
  `normalizedExactPower_rightEndpoint`, `normalizedExactPower_leftEndpoint_interior`,
  `normalizedThreshold_normalizedExactPower_leftEndpoint`,
  `normalizedThreshold_normalizedExactPower_rightEndpoint`,
  `exactLeftOffset_eq_leftPeakPos_of_le_critical`, `exactAssignedPower`,
  `exactAssignedPower_scale`, `exactAssignedInterval_bounds`, `exactAssignedPower_at_one`,
  `strictAntiOn_exactAssignedPower`, and `existsUnique_xStar_exact_for_targetPower`.
* **Superlevel optimality and usable-span monotonicity**:
  `integral_le_exactAssignedPower_of_span_le` and `exactSpan_lt_of_targetPower_eq`.

## Source correspondence

`arXiv:2105.07383v1` (`main.tex`, Section V):
* Lines 864–1014 (level-set threshold equations, Figs. 5–6 / `delta_percent_all.eps`,
  `delta_all.eps`): all declarations in this module.

## Formalization notes

* Because $P(0, q) > P_{\min}(q)$ for $0 < q < 1 / (2\sqrt{2})$, `exactLeftOffset` incorporates
  the transmitter-boundary clamp $\Delta_l \le p^*(q)$ whenever $x^*(q) \le x_{\mathrm{crit}}(q)$
  (`exactLeftOffset_eq_leftPeakPos_of_le_critical`).
-/

public section

namespace Papers.arxiv_2105_07383

/-! ### 1. Extrema Values and Normalized Level Ratio -/

/-- Agreement of `normalizedExactPower S q (leftPeakPos q)` with `pMax S q` for `0 < q < 1 / 2`. -/
theorem normalizedExactPower_leftPeak_eq_pMax (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    normalizedExactPower S q (leftPeakPos q) = pMax S q := by
  rw [normalizedExactPower_leftPeak S hq0 hq1, pMax_def]

/-- Agreement of `normalizedExactPower S q (1 / 2)` with `pMin S q`. -/
theorem normalizedExactPower_midpoint_eq_pMin (S q : ℝ) :
    normalizedExactPower S q (1 / 2) = pMin S q := by
  rw [normalizedExactPower_midpoint S q, pMin_def]

/-- Agreement of `normalizedExactPower S q 0` with `pEdge S q` for `q ≠ 0`. -/
theorem normalizedExactPower_zero_eq_pEdge (S : ℝ) {q : ℝ} (hq : q ≠ 0) :
    normalizedExactPower S q 0 = pEdge S q := by
  rw [normalizedExactPower_zero S hq, pEdge_def]

/-- Scale homogeneity `pMax S q = S * pMax 1 q`. -/
theorem pMax_scale (S q : ℝ) : pMax S q = S * pMax 1 q := by rw [pMax_def, pMax_def]; ring

/-- Scale homogeneity `pMin S q = S * pMin 1 q`. -/
theorem pMin_scale (S q : ℝ) : pMin S q = S * pMin 1 q := by rw [pMin_def, pMin_def]; ring

/-- Scale homogeneity `pEdge S q = S * pEdge 1 q`. -/
theorem pEdge_scale (S q : ℝ) : pEdge S q = S * pEdge 1 q := by rw [pEdge_def, pEdge_def]; ring

private lemma eight_sq_le_one {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / (2 * Real.sqrt 2)) :
    8 * q ^ 2 ≤ 1 := by
  have hPos : 0 < 2 * Real.sqrt 2 := mul_pos two_pos (Real.sqrt_pos.mpr two_pos)
  have hMul : 2 * Real.sqrt 2 * q ≤ 1 := (le_div_iff₀' hPos).mp hq
  have hSq : (2 * Real.sqrt 2 * q) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hPos.le hq0.le) hMul 2
  have hSqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Strict bound `1 / (2 * Real.sqrt 2) < 1 / 2`. -/
theorem inv_two_sqrt_two_lt_half : 1 / (2 * Real.sqrt 2) < 1 / 2 := by
  have hSqrtGt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact one_div_lt_one_div_of_lt zero_lt_two (by linarith)

/-- Strict separation `pMin S q < pMax S q` in the subcritical regime `0 < q < 1 / 2` with
`0 < S`. -/
theorem pMin_lt_pMax {S q : ℝ} (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    pMin S q < pMax S q := by
  rw [pMin_def, pMax_def]
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h4qNe : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  have hDiff : S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2 =
      S * (1 - 4 * q ^ 2) ^ 2 / (q ^ 2 * (4 * q ^ 2 + 1) ^ 2) := by field_simp; ring
  have hPolyPos : 0 < (1 - 4 * q ^ 2) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
  linarith [div_pos (mul_pos hS hPolyPos) (by positivity : 0 < q ^ 2 * (4 * q ^ 2 + 1) ^ 2)]

/-- Ordering `pMin S q ≤ pEdge S q` whenever `0 ≤ S` and `0 < q ≤ 1 / (2 * Real.sqrt 2)`. -/
theorem pMin_le_pEdge {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq : q ≤ 1 / (2 * Real.sqrt 2)) :
    pMin S q ≤ pEdge S q := by
  rw [pMin_def, pEdge_def]
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h1qNe : q ^ 2 + 1 ≠ 0 := by positivity
  have h4qNe : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  have hDiff : S / (q ^ 2 * (q ^ 2 + 1)) - 16 * S / (4 * q ^ 2 + 1) ^ 2 =
      S * (1 - 8 * q ^ 2) / (q ^ 2 * (q ^ 2 + 1) * (4 * q ^ 2 + 1) ^ 2) := by
    field_simp; ring
  have h8q : 8 * q ^ 2 ≤ 1 := eight_sq_le_one hq0 hq
  have hNonneg : 0 ≤ S * (1 - 8 * q ^ 2) / (q ^ 2 * (q ^ 2 + 1) * (4 * q ^ 2 + 1) ^ 2) :=
    div_nonneg (mul_nonneg hS (by linarith)) (by positivity)
  linarith

/-- Strict ordering `pEdge S q < pMax S q` for `0 < S` and `0 < q`. -/
theorem pEdge_lt_pMax {S q : ℝ} (hS : 0 < S) (hq0 : 0 < q) :
    pEdge S q < pMax S q := by
  rw [pEdge_def, pMax_def]
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h1qNe : q ^ 2 + 1 ≠ 0 := by positivity
  have hDiff : S / q ^ 2 - S / (q ^ 2 * (q ^ 2 + 1)) = S / (q ^ 2 + 1) := by field_simp; ring
  linarith [div_pos hS (by positivity : 0 < q ^ 2 + 1)]

/-- Scale homogeneity `thresholdLevel S q x = S * thresholdLevel 1 q x`. -/
theorem thresholdLevel_scale (S q x : ℝ) :
    thresholdLevel S q x = S * thresholdLevel 1 q x := by
  rw [thresholdLevel_def, thresholdLevel_def, pMin_scale S q, pMax_scale S q]; ring

/-- Nonvanishing peak-to-valley gap `pMax S q - pMin S q ≠ 0` for `S ≠ 0` and `0 < q < 1 / 2`. -/
theorem pMax_sub_pMin_ne_zero {S q : ℝ} (hS : S ≠ 0) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    pMax S q - pMin S q ≠ 0 := by
  rcases lt_or_gt_of_ne hS with hNeg | hPos
  · rw [pMax_scale S q, pMin_scale S q, ← mul_sub]
    exact mul_ne_zero hS (sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)).ne'
  · exact (sub_pos.mpr (pMin_lt_pMax hPos hq0 hq1)).ne'

/-- Left-inverse identity `normalizedThreshold S q (thresholdLevel S q x) = x` for `S ≠ 0` and
`0 < q < 1 / 2`. -/
theorem normalizedThreshold_thresholdLevel {S q : ℝ}
    (hS : S ≠ 0) (hq0 : 0 < q) (hq1 : q < 1 / 2) (x : ℝ) :
    normalizedThreshold S q (thresholdLevel S q x) = x := by
  rw [normalizedThreshold_def, thresholdLevel_def, add_sub_cancel_left]
  exact mul_div_cancel_right₀ x (pMax_sub_pMin_ne_zero hS hq0 hq1)

/-- Right-inverse identity `thresholdLevel S q (normalizedThreshold S q L) = L` for `S ≠ 0` and
`0 < q < 1 / 2`. -/
theorem thresholdLevel_normalizedThreshold {S q : ℝ}
    (hS : S ≠ 0) (hq0 : 0 < q) (hq1 : q < 1 / 2) (L : ℝ) :
    thresholdLevel S q (normalizedThreshold S q L) = L := by
  rw [thresholdLevel_def, normalizedThreshold_def,
    div_mul_cancel₀ _ (pMax_sub_pMin_ne_zero hS hq0 hq1)]
  ring

/-- Scale invariance `normalizedThreshold S q (S * L) = normalizedThreshold 1 q L` for `S ≠ 0`. -/
theorem normalizedThreshold_scale_invariant {S : ℝ} (hS : S ≠ 0) (q L : ℝ) :
    normalizedThreshold S q (S * L) = normalizedThreshold 1 q L := by
  rw [normalizedThreshold_def, normalizedThreshold_def, pMin_scale S q, pMax_scale S q,
    ← mul_sub, ← mul_sub]
  exact mul_div_mul_left (L - pMin 1 q) (pMax 1 q - pMin 1 q) hS

/-- Nonnegativity `0 ≤ criticalThreshold q` for `0 < q ≤ 1 / (2 * Real.sqrt 2)`. -/
theorem criticalThreshold_nonneg {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / (2 * Real.sqrt 2)) :
    0 ≤ criticalThreshold q := by
  rw [criticalThreshold_def, normalizedThreshold_def]
  exact div_nonneg (sub_nonneg.mpr (pMin_le_pEdge zero_le_one hq0 hq))
    (sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 (lt_of_le_of_lt hq inv_two_sqrt_two_lt_half))).le

/-- Strict upper bound `criticalThreshold q < 1` for `0 < q ≤ 1 / (2 * Real.sqrt 2)`. -/
theorem criticalThreshold_lt_one {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / (2 * Real.sqrt 2)) :
    criticalThreshold q < 1 := by
  rw [criticalThreshold_def, normalizedThreshold_def]
  have hq1 : q < 1 / 2 := lt_of_le_of_lt hq inv_two_sqrt_two_lt_half
  rw [div_lt_one (sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1))]
  linarith [pEdge_lt_pMax zero_lt_one hq0]

/-- Strict antitonicity of peak additional power `pMax S` on `(0, 1 / 2)` for `0 < S`. -/
theorem strictAntiOn_pMax {S : ℝ} (hS : 0 < S) :
    StrictAntiOn (pMax S) (Set.Ioo 0 (1 / 2)) := by
  rintro q₁ ⟨hq₁0, _⟩ q₂ ⟨_, _⟩ hq
  rw [pMax_def, pMax_def]
  exact div_lt_div_of_pos_left hS (sq_pos_of_pos hq₁0) (sq_lt_sq' (by linarith) hq)

/-- Strict positivity `0 < thresholdLevel 1 q x` for `0 < q < 1 / 2` and `0 ≤ x`. -/
theorem thresholdLevel_one_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) :
    0 < thresholdLevel 1 q x := by
  rw [thresholdLevel_def]
  have hMinPos : 0 < pMin 1 q := by rw [pMin_def]; positivity
  linarith [mul_nonneg hx0 (sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)).le]

/-! ### 2. Exact Analytical Level-Set Scheduler -/

/-- Exact analytical right level-set offset `Δ_r(q, x)` from `leftPeakPos q` solving
`normalizedExactPower S q (leftPeakPos q + Δ_r) = thresholdLevel S q x`. -/
noncomputable def exactRightOffset (q x : ℝ) : ℝ :=
  (1 / 2 - Real.sqrt
    (1 / 4 - q ^ 2 - Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2))) -
    leftPeakPos q

/-- Definitional unfolding of `exactRightOffset`. -/
theorem exactRightOffset_def (q x : ℝ) :
    exactRightOffset q x =
      (1 / 2 - Real.sqrt
        (1 / 4 - q ^ 2 - Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2))) -
        leftPeakPos q := by rw [exactRightOffset]

/-- Exact analytical transmitter-boundary-clamped left level-set offset `Δ_l(q, x)` from
`leftPeakPos q`. -/
noncomputable def exactLeftOffset (q x : ℝ) : ℝ :=
  leftPeakPos q -
    max 0 (1 / 2 - Real.sqrt
      (1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)))

/-- Definitional unfolding of `exactLeftOffset`. -/
theorem exactLeftOffset_def (q x : ℝ) :
    exactLeftOffset q x =
      leftPeakPos q -
        max 0 (1 / 2 - Real.sqrt
          (1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2))) := by
  rw [exactLeftOffset]

/-- Total usable normalized corridor span `Δ(q, x) = exactLeftOffset q x + exactRightOffset q x`
in the exact analytical model. -/
noncomputable def exactSpan (q x : ℝ) : ℝ :=
  exactLeftOffset q x + exactRightOffset q x

/-- Definitional unfolding of `exactSpan`. -/
theorem exactSpan_def (q x : ℝ) :
    exactSpan q x = exactLeftOffset q x + exactRightOffset q x := by rw [exactSpan]

private lemma sq_le_inv_thresholdLevel_one {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    q ^ 2 ≤ 1 / thresholdLevel 1 q x := by
  have hLPos : 0 < thresholdLevel 1 q x := thresholdLevel_one_pos hq0 hq1 hx0
  have hDiffPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hLle : thresholdLevel 1 q x ≤ 1 / q ^ 2 := by
    rw [thresholdLevel_def, ← pMax_def 1 q]; nlinarith
  rw [le_div_iff₀ hLPos]
  linarith [mul_le_mul_of_nonneg_left hLle (sq_nonneg q),
    mul_one_div_cancel (sq_pos_of_pos hq0).ne']

private lemma sqrt_inv_thresholdLevel_sub_sq_le {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) :
    Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) ≤ 1 / 4 - q ^ 2 := by
  have hLPos : 0 < thresholdLevel 1 q x := thresholdLevel_one_pos hq0 hq1 hx0
  have hMinLe : 16 / (4 * q ^ 2 + 1) ^ 2 ≤ thresholdLevel 1 q x := by
    rw [thresholdLevel_def, ← mul_one 16, ← pMin_def 1 q]
    linarith [mul_nonneg hx0 (sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)).le]
  have hInvLe : 1 / thresholdLevel 1 q x ≤ (4 * q ^ 2 + 1) ^ 2 / 16 := by
    rw [div_le_div_iff₀ hLPos (by positivity)]
    linarith [(div_le_iff₀ (by positivity : 0 < (4 * q ^ 2 + 1) ^ 2)).mp hMinLe]
  have hId : (4 * q ^ 2 + 1) ^ 2 / 16 - q ^ 2 = (1 / 4 - q ^ 2) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨by nlinarith, by linarith⟩

private lemma normalizedExactPower_of_sub_half_sq {S q p L : ℝ}
    (hS : 0 < S) (hL : 0 < L) (hqL : q ^ 2 ≤ 1 / L)
    (hp : (1 / 2 - p) ^ 2 = 1 / 4 - q ^ 2 + Real.sqrt (1 / L - q ^ 2) ∨
          (1 / 2 - p) ^ 2 = 1 / 4 - q ^ 2 - Real.sqrt (1 / L - q ^ 2)) :
    normalizedExactPower S q p = S * L := by
  have hSqrtSq : Real.sqrt (1 / L - q ^ 2) ^ 2 = 1 / L - q ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hqL)
  have hInnerSq : (p * (1 - p) - q ^ 2) ^ 2 = 1 / L - q ^ 2 := by
    rw [show p * (1 - p) - q ^ 2 = (1 / 4 - q ^ 2) - (1 / 2 - p) ^ 2 by ring]
    rcases hp with hEq | hEq
    · rw [hEq]
      calc
        (1 / 4 - q ^ 2 - (1 / 4 - q ^ 2 + Real.sqrt (1 / L - q ^ 2))) ^ 2
            = Real.sqrt (1 / L - q ^ 2) ^ 2 := by ring
        _ = 1 / L - q ^ 2 := hSqrtSq
    · rw [hEq]
      calc
        (1 / 4 - q ^ 2 - (1 / 4 - q ^ 2 - Real.sqrt (1 / L - q ^ 2))) ^ 2
            = Real.sqrt (1 / L - q ^ 2) ^ 2 := by ring
        _ = 1 / L - q ^ 2 := hSqrtSq
  have hDen : (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) = 1 / L := by
    rw [show (p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2) =
      (p * (1 - p) - q ^ 2) ^ 2 + q ^ 2 by ring, hInnerSq]; ring
  rw [normalizedExactPower_eq, hDen]
  field_simp [hS.ne', hL.ne']

private lemma thresholdLevel_one_le_pEdge {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx : x ≤ criticalThreshold q) :
    thresholdLevel 1 q x ≤ pEdge 1 q := by
  have hDenPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hx' : x ≤ (pEdge 1 q - pMin 1 q) / (pMax 1 q - pMin 1 q) := hx
  rw [thresholdLevel_def]
  linarith [(le_div_iff₀ hDenPos).mp hx']

private lemma pEdge_le_thresholdLevel_one {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx : criticalThreshold q ≤ x) :
    pEdge 1 q ≤ thresholdLevel 1 q x := by
  have hDenPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hx' : (pEdge 1 q - pMin 1 q) / (pMax 1 q - pMin 1 q) ≤ x := hx
  rw [thresholdLevel_def]
  linarith [(div_le_iff₀ hDenPos).mp hx']

/-- Exact right level-set identity
`normalizedExactPower S q (leftPeakPos q + exactRightOffset q x) = thresholdLevel S q x`
for `0 < q < 1 / 2`, `0 ≤ x ≤ 1`, and `0 < S`. -/
theorem normalizedExactPower_rightEndpoint (S : ℝ) {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hS : 0 < S) :
    normalizedExactPower S q (leftPeakPos q + exactRightOffset q x) = thresholdLevel S q x := by
  have hLPos : 0 < thresholdLevel 1 q x := thresholdLevel_one_pos hq0 hq1 hx0
  have hqL : q ^ 2 ≤ 1 / thresholdLevel 1 q x := sq_le_inv_thresholdLevel_one hq0 hq1 hx0 hx1
  have hRad : 0 ≤ 1 / 4 - q ^ 2 - Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) :=
    sub_nonneg.mpr (sqrt_inv_thresholdLevel_sub_sq_le hq0 hq1 hx0)
  have hSubHalf : 1 / 2 - (leftPeakPos q + exactRightOffset q x) =
      Real.sqrt (1 / 4 - q ^ 2 - Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) := by
    rw [exactRightOffset_def]; ring
  have hSq : (1 / 2 - (leftPeakPos q + exactRightOffset q x)) ^ 2 =
      1 / 4 - q ^ 2 - Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) := by
    rw [hSubHalf, Real.sq_sqrt hRad]
  rw [normalizedExactPower_of_sub_half_sq hS hLPos hqL (Or.inr hSq), thresholdLevel_scale S q x]

/-- Exact interior left level-set identity
`normalizedExactPower S q (leftPeakPos q - exactLeftOffset q x) = thresholdLevel S q x`
for `0 < q < 1 / 2`, `0 ≤ x`, `criticalThreshold q ≤ x ≤ 1`, and `0 < S`. -/
theorem normalizedExactPower_leftEndpoint_interior (S : ℝ) {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx0 : 0 ≤ x) (hxCrit : criticalThreshold q ≤ x) (hx1 : x ≤ 1) (hS : 0 < S) :
    normalizedExactPower S q (leftPeakPos q - exactLeftOffset q x) = thresholdLevel S q x := by
  have hLPos : 0 < thresholdLevel 1 q x := thresholdLevel_one_pos hq0 hq1 hx0
  have hqL : q ^ 2 ≤ 1 / thresholdLevel 1 q x := sq_le_inv_thresholdLevel_one hq0 hq1 hx0 hx1
  have hEdgeLe := pEdge_le_thresholdLevel_one hq0 hq1 hxCrit
  rw [pEdge_def] at hEdgeLe
  have hInvLe : 1 / thresholdLevel 1 q x ≤ q ^ 2 * (q ^ 2 + 1) := by
    rw [div_le_iff₀ hLPos]
    linarith [(div_le_iff₀ (by positivity : 0 < q ^ 2 * (q ^ 2 + 1))).mp hEdgeLe]
  have hId : q ^ 2 * (q ^ 2 + 1) - q ^ 2 = (q ^ 2) ^ 2 := by ring
  have hSqrtLeQ2 : Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) ≤ q ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨sq_nonneg q, by linarith⟩
  have hOuterLe :
      Real.sqrt (1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hSubHalf : 1 / 2 - (leftPeakPos q - exactLeftOffset q x) =
      Real.sqrt (1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) := by
    rw [exactLeftOffset_def, max_eq_right (sub_nonneg.mpr hOuterLe)]; ring
  have hOuterNonneg : 0 ≤ 1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) := by
    have hQuarter : 0 ≤ 1 / 4 - q ^ 2 := by nlinarith
    linarith [Real.sqrt_nonneg (1 / thresholdLevel 1 q x - q ^ 2)]
  have hSq : (1 / 2 - (leftPeakPos q - exactLeftOffset q x)) ^ 2 =
      1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) := by
    rw [hSubHalf, Real.sq_sqrt hOuterNonneg]
  rw [normalizedExactPower_of_sub_half_sq hS hLPos hqL (Or.inl hSq), thresholdLevel_scale S q x]

/-- Normalized threshold recovery on the interior left branch for `0 < S` and `0 < q < 1 / 2`. -/
theorem normalizedThreshold_normalizedExactPower_leftEndpoint {S q x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx0 : 0 ≤ x) (hxCrit : criticalThreshold q ≤ x) (hx1 : x ≤ 1) :
    normalizedThreshold S q
      (normalizedExactPower S q (leftPeakPos q - exactLeftOffset q x)) = x := by
  rw [normalizedExactPower_leftEndpoint_interior S hq0 hq1 hx0 hxCrit hx1 hS]
  exact normalizedThreshold_thresholdLevel hS.ne' hq0 hq1 x

/-- Normalized threshold recovery on the right branch for `0 < S` and `0 < q < 1 / 2`. -/
theorem normalizedThreshold_normalizedExactPower_rightEndpoint {S q x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    normalizedThreshold S q
      (normalizedExactPower S q (leftPeakPos q + exactRightOffset q x)) = x := by
  rw [normalizedExactPower_rightEndpoint S hq0 hq1 hx0 hx1 hS]
  exact normalizedThreshold_thresholdLevel hS.ne' hq0 hq1 x

/-- Transmitter-boundary clamping of `exactLeftOffset q x` when `0 ≤ x ≤ criticalThreshold q`. -/
theorem exactLeftOffset_eq_leftPeakPos_of_le_critical {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx0 : 0 ≤ x) (hx : x ≤ criticalThreshold q) :
    exactLeftOffset q x = leftPeakPos q := by
  have hLPos : 0 < thresholdLevel 1 q x := thresholdLevel_one_pos hq0 hq1 hx0
  have hLeEdge := thresholdLevel_one_le_pEdge hq0 hq1 hx
  rw [pEdge_def] at hLeEdge
  have hGeInv : q ^ 2 * (q ^ 2 + 1) ≤ 1 / thresholdLevel 1 q x := by
    rw [le_div_iff₀ hLPos]
    linarith [(le_div_iff₀ (by positivity : 0 < q ^ 2 * (q ^ 2 + 1))).mp hLeEdge]
  have hId : q ^ 2 * (q ^ 2 + 1) - q ^ 2 = (q ^ 2) ^ 2 := by ring
  have hQ2LeSqrt : q ^ 2 ≤ Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hHalfLeOuter :
      1 / 2 ≤ Real.sqrt (1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [exactLeftOffset_def, max_eq_left (sub_nonpos.mpr hHalfLeOuter), sub_zero]

/-- Total additional RIS-scattered power `P^*(S, q, x)` obtained by integrating
`normalizedExactPower S q` over the assigned corridor interval
`[leftPeakPos q - exactLeftOffset q x, leftPeakPos q + exactRightOffset q x]`. -/
noncomputable def exactAssignedPower (S q x : ℝ) : ℝ :=
  ∫ p in (leftPeakPos q - exactLeftOffset q x)..(leftPeakPos q + exactRightOffset q x),
    normalizedExactPower S q p

/-- Definitional unfolding of `exactAssignedPower`. -/
theorem exactAssignedPower_def (S q x : ℝ) :
    exactAssignedPower S q x =
      ∫ p in (leftPeakPos q - exactLeftOffset q x)..(leftPeakPos q + exactRightOffset q x),
        normalizedExactPower S q p := by
  rw [exactAssignedPower]

/-- Scale homogeneity `exactAssignedPower S q x = S * exactAssignedPower 1 q x`. -/
theorem exactAssignedPower_scale (S q x : ℝ) :
    exactAssignedPower S q x = S * exactAssignedPower 1 q x := by
  rw [exactAssignedPower_def, exactAssignedPower_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  rw [normalizedExactPower_eq, normalizedExactPower_eq]
  ring

private lemma half_sub_sqrt_quarter_sub_sq (q : ℝ) :
    1 / 2 - Real.sqrt (1 / 4 - q ^ 2) = leftPeakPos q := by
  rw [leftPeakPos_def, show (1 / 4 - q ^ 2 : ℝ) = (1 - 4 * q ^ 2) / 2 ^ 2 by ring,
    Real.sqrt_div' _ (by norm_num), Real.sqrt_sq zero_le_two]
  ring

private lemma thresholdLevel_one_at_one {q : ℝ} (hq0 : 0 < q) :
    thresholdLevel 1 q 1 = 1 / q ^ 2 := by
  rw [thresholdLevel_def, pMin_def, pMax_def]
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h4q : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Strict positivity `0 < exactRightOffset q x` for `0 < q < 1 / 2` and `0 ≤ x < 1`. -/
theorem exactRightOffset_pos {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < exactRightOffset q x := by
  have hLPos : 0 < thresholdLevel 1 q x := thresholdLevel_one_pos hq0 hq1 hx0
  have hDiffPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hLLt : thresholdLevel 1 q x < 1 / q ^ 2 := by
    rw [thresholdLevel_def, ← pMax_def 1 q]; nlinarith only [hDiffPos, hx1]
  have hInvGt : q ^ 2 < 1 / thresholdLevel 1 q x := by
    rw [lt_div_iff₀ hLPos]
    linarith [mul_lt_mul_of_pos_left hLLt (sq_pos_of_pos hq0),
      mul_one_div_cancel (sq_pos_of_pos hq0).ne']
  have hRadPos : 0 < Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hInvGt)
  have hSqrtLt :
      Real.sqrt (1 / 4 - q ^ 2 - Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) <
        Real.sqrt (1 / 4 - q ^ 2) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr (sqrt_inv_thresholdLevel_sub_sq_le hq0 hq1 hx0))
      (sub_lt_self _ hRadPos)
  rw [exactRightOffset_def]
  linarith [hSqrtLt, half_sub_sqrt_quarter_sub_sq q]

/-- Containment and endpoint ordering of the exact level-set interval
`[leftPeakPos q - exactLeftOffset q x, leftPeakPos q + exactRightOffset q x] ⊆ [0, 1 / 2]`
around `leftPeakPos q` for `0 < q < 1 / 2` and `0 ≤ x ≤ 1`. -/
theorem exactAssignedInterval_bounds {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ leftPeakPos q - exactLeftOffset q x ∧
      leftPeakPos q - exactLeftOffset q x ≤ leftPeakPos q ∧
      leftPeakPos q ≤ leftPeakPos q + exactRightOffset q x ∧
      leftPeakPos q + exactRightOffset q x ≤ 1 / 2 := by
  have hLeftLePeak : exactLeftOffset q x ≤ leftPeakPos q := by
    rw [exactLeftOffset_def]
    exact sub_le_self _ (le_max_left _ _)
  have hLeftNonneg : 0 ≤ exactLeftOffset q x := by
    have hSqrtLe :
        Real.sqrt (1 / 4 - q ^ 2) ≤
          Real.sqrt (1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) :=
      Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (1 / thresholdLevel 1 q x - q ^ 2)])
    have hSubLe :
        1 / 2 - Real.sqrt (1 / 4 - q ^ 2 + Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) ≤
          leftPeakPos q := by
      linarith [half_sub_sqrt_quarter_sub_sq q]
    rw [exactLeftOffset_def]
    exact sub_nonneg.mpr (max_le (leftPeakPos_pos hq0 hq1.le).le hSubLe)
  have hRightNonneg : 0 ≤ exactRightOffset q x := by
    rcases eq_or_lt_of_le hx1 with rfl | hx1Lt
    · rw [exactRightOffset_def, thresholdLevel_one_at_one hq0, one_div_one_div, sub_self,
        Real.sqrt_zero, sub_zero, half_sub_sqrt_quarter_sub_sq, sub_self]
    · exact (exactRightOffset_pos hq0 hq1 hx0 hx1Lt).le
  have hRightLeHalf : leftPeakPos q + exactRightOffset q x ≤ 1 / 2 := by
    rw [exactRightOffset_def]
    linarith [Real.sqrt_nonneg (1 / 4 - q ^ 2 - Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2))]
  exact ⟨sub_nonneg.mpr hLeftLePeak, sub_le_self _ hLeftNonneg,
    le_add_of_nonneg_right hRightNonneg, hRightLeHalf⟩

/-- Vanishing of `exactAssignedPower S q 1` at the peak threshold `x = 1` for
`0 < q < 1 / 2`. -/
theorem exactAssignedPower_at_one (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    exactAssignedPower S q 1 = 0 := by
  have hRad0 : Real.sqrt (1 / thresholdLevel 1 q 1 - q ^ 2) = 0 := by
    rw [thresholdLevel_one_at_one hq0, one_div_one_div, sub_self, Real.sqrt_zero]
  have hR0 : exactRightOffset q 1 = 0 := by
    rw [exactRightOffset_def, hRad0, sub_zero, half_sub_sqrt_quarter_sub_sq, sub_self]
  have hL0 : exactLeftOffset q 1 = 0 := by
    rw [exactLeftOffset_def, hRad0, add_zero, half_sub_sqrt_quarter_sub_sq,
      max_eq_right (leftPeakPos_pos hq0 hq1.le).le, sub_self]
  rw [exactAssignedPower_def, hL0, hR0, sub_zero, add_zero, intervalIntegral.integral_same]

/-- Strict antitonicity of `exactAssignedPower S q` on `[0, 1]` for `0 < S` and `0 < q < 1 / 2`. -/
theorem strictAntiOn_exactAssignedPower {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictAntiOn (exactAssignedPower S q) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hx
  have hL1Pos : 0 < thresholdLevel 1 q x₁ := thresholdLevel_one_pos hq0 hq1 hx₁.1
  have hDiffPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hLLt : thresholdLevel 1 q x₁ < thresholdLevel 1 q x₂ := by
    rw [thresholdLevel_def, thresholdLevel_def]; nlinarith
  have hInvLt : 1 / thresholdLevel 1 q x₂ < 1 / thresholdLevel 1 q x₁ :=
    div_lt_div_of_pos_left zero_lt_one hL1Pos hLLt
  have hSubNonneg : 0 ≤ 1 / thresholdLevel 1 q x₂ - q ^ 2 :=
    sub_nonneg.mpr (sq_le_inv_thresholdLevel_one hq0 hq1 hx₂.1 hx₂.2)
  set r₁ : ℝ := Real.sqrt (1 / thresholdLevel 1 q x₁ - q ^ 2)
  set r₂ : ℝ := Real.sqrt (1 / thresholdLevel 1 q x₂ - q ^ 2)
  have hrLt : r₂ < r₁ := Real.sqrt_lt_sqrt hSubNonneg (by linarith)
  have hr1Le : r₁ ≤ 1 / 4 - q ^ 2 := sqrt_inv_thresholdLevel_sub_sq_le hq0 hq1 hx₁.1
  have hRightLt : exactRightOffset q x₂ < exactRightOffset q x₁ := by
    rw [exactRightOffset_def, exactRightOffset_def]
    linarith [Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 / 4 - q ^ 2 - r₁ < 1 / 4 - q ^ 2 -
      r₂)]
  have hLeftLe : exactLeftOffset q x₂ ≤ exactLeftOffset q x₁ := by
    rw [exactLeftOffset_def, exactLeftOffset_def]
    have hQuarter : 0 ≤ 1 / 4 - q ^ 2 := by nlinarith
    exact sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left
      (Real.sqrt_le_sqrt (by linarith)) _)) _
  set a₁ : ℝ := leftPeakPos q - exactLeftOffset q x₁
  set b₁ : ℝ := leftPeakPos q + exactRightOffset q x₁
  set a₂ : ℝ := leftPeakPos q - exactLeftOffset q x₂
  set b₂ : ℝ := leftPeakPos q + exactRightOffset q x₂
  have ha₁₂ : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith only [hLeftLe]
  have hb₂₁ : b₂ < b₁ := by dsimp [b₂, b₁]; linarith only [hRightLt]
  have hCont := continuous_normalizedExactPower S hq0.ne'
  have hSplit1 : (∫ p in a₁..b₁, normalizedExactPower S q p) =
      (∫ p in a₁..a₂, normalizedExactPower S q p) +
        (∫ p in a₂..b₁, normalizedExactPower S q p) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hCont.intervalIntegrable a₁ a₂) (hCont.intervalIntegrable a₂ b₁)).symm
  have hSplit2 : (∫ p in a₂..b₁, normalizedExactPower S q p) =
      (∫ p in a₂..b₂, normalizedExactPower S q p) +
        (∫ p in b₂..b₁, normalizedExactPower S q p) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hCont.intervalIntegrable a₂ b₂) (hCont.intervalIntegrable b₂ b₁)).symm
  have hNonneg : ∀ p : ℝ, 0 ≤ normalizedExactPower S q p := fun p ↦ by
    rw [normalizedExactPower_eq]
    exact div_nonneg hS.le (mul_nonneg (by positivity) (by positivity))
  have hLeftNonneg : 0 ≤ ∫ p in a₁..a₂, normalizedExactPower S q p :=
    intervalIntegral.integral_nonneg ha₁₂ fun p _ ↦ hNonneg p
  have hRightPos : 0 < ∫ p in b₂..b₁, normalizedExactPower S q p :=
    intervalIntegral.integral_pos hb₂₁ hCont.continuousOn (fun p _ ↦ hNonneg p)
      ⟨b₂, ⟨le_rfl, hb₂₁.le⟩, by
        rw [normalizedExactPower_eq]; exact div_pos hS (normalizedExactPower_denom_pos hq0.ne' b₂)⟩
  rw [exactAssignedPower_def, exactAssignedPower_def]
  change (∫ p in a₂..b₂, normalizedExactPower S q p) < ∫ p in a₁..b₁, normalizedExactPower S q p
  linarith only [hSplit1, hSplit2, hLeftNonneg, hRightPos]

/-- Existence and uniqueness of the normalized threshold ratio `x^* ∈ [0, 1]` achieving any target
constant power `P^* ∈ [0, exactAssignedPower S q 0]` in the exact analytical scheduler. -/
theorem existsUnique_xStar_exact_for_targetPower {S q Pstar : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hP0 : 0 ≤ Pstar) (hP1 : Pstar ≤ exactAssignedPower S q 0) :
    ∃! xStar ∈ Set.Icc (0 : ℝ) 1, exactAssignedPower S q xStar = Pstar := by
  have hCont := continuous_normalizedExactPower S hq0.ne'
  have hThreshCont : Continuous (fun x : ℝ ↦ thresholdLevel 1 q x) := by
    simp_rw [thresholdLevel_def]; fun_prop
  have hThreshNe : ∀ x ∈ Set.Icc (0 : ℝ) 1, thresholdLevel 1 q x ≠ 0 :=
    fun x hx ↦ (thresholdLevel_one_pos hq0 hq1 hx.1).ne'
  have hRadCont : ContinuousOn
      (fun x : ℝ ↦ Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2)) (Set.Icc 0 1) :=
    ((continuousOn_const.div hThreshCont.continuousOn hThreshNe).sub continuousOn_const).sqrt
  have hRightCont : ContinuousOn (exactRightOffset q) (Set.Icc 0 1) := by
    rw [show exactRightOffset q = fun x ↦ (1 / 2 - Real.sqrt (1 / 4 - q ^ 2 -
      Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2))) - leftPeakPos q from
      funext (exactRightOffset_def q)]
    exact (continuousOn_const.sub ((continuousOn_const.sub hRadCont).sqrt)).sub continuousOn_const
  have hLeftCont : ContinuousOn (exactLeftOffset q) (Set.Icc 0 1) := by
    rw [show exactLeftOffset q = fun x ↦ leftPeakPos q - max 0 (1 / 2 - Real.sqrt (1 / 4 - q ^ 2 +
      Real.sqrt (1 / thresholdLevel 1 q x - q ^ 2))) from funext (exactLeftOffset_def q)]
    exact continuousOn_const.sub (ContinuousOn.sup continuousOn_const
      (continuousOn_const.sub ((continuousOn_const.add hRadCont).sqrt)))
  let F : ℝ → ℝ := fun u ↦ ∫ p in (0 : ℝ)..u, normalizedExactPower S q p
  have hFCont : Continuous F := continuous_iff_continuousAt.mpr fun u ↦
    (intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable 0 u)
      (hCont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u))
      hCont.continuousAt).continuousAt
  have hAssignCont : ContinuousOn (exactAssignedPower S q) (Set.Icc 0 1) := by
    refine ContinuousOn.congr (f := fun x ↦ F (leftPeakPos q + exactRightOffset q x) -
        F (leftPeakPos q - exactLeftOffset q x)) ?_ fun x _ ↦ ?_
    · exact (hFCont.comp_continuousOn (continuousOn_const.add hRightCont)).sub
        (hFCont.comp_continuousOn (continuousOn_const.sub hLeftCont))
    · rw [exactAssignedPower_def]
      exact (intervalIntegral.integral_interval_sub_left
        (hCont.intervalIntegrable 0 _) (hCont.intervalIntegrable 0 _)).symm
  have hMem : Pstar ∈ Set.Icc (exactAssignedPower S q 1) (exactAssignedPower S q 0) := by
    rw [exactAssignedPower_at_one S hq0 hq1]; exact ⟨hP0, hP1⟩
  obtain ⟨xStar, hxStar, hEq⟩ := intermediate_value_Icc' zero_le_one hAssignCont hMem
  exact ⟨xStar, ⟨hxStar, hEq⟩, fun y ⟨hy, hyEq⟩ ↦
    (strictAntiOn_exactAssignedPower hS hq0 hq1).injOn hy hxStar (hyEq.trans hEq.symm)⟩

/-! ### 3. Superlevel Optimality and Universal Usable-Span Monotonicity -/

private lemma exactLeftEndpoint_cond {S q x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (leftPeakPos q - exactLeftOffset q x = 0 ∧
      thresholdLevel S q x ≤ normalizedExactPower S q 0) ∨
      normalizedExactPower S q (leftPeakPos q - exactLeftOffset q x) = thresholdLevel S q x := by
  rcases le_total x (criticalThreshold q) with hxCrit | hxCrit
  · refine Or.inl ⟨?_, ?_⟩
    · rw [exactLeftOffset_eq_leftPeakPos_of_le_critical hq0 hq1 hx0 hxCrit, sub_self]
    · rw [normalizedExactPower_zero_eq_pEdge S hq0.ne', thresholdLevel_scale S q x,
        pEdge_scale S q]
      exact mul_le_mul_of_nonneg_left (thresholdLevel_one_le_pEdge hq0 hq1 hxCrit) hS.le
  · exact Or.inr (normalizedExactPower_leftEndpoint_interior S hq0 hq1 hx0 hxCrit hx1 hS)

/-- Bathtub / superlevel optimality of the exact analytical RIS assignment on `[0, 1 / 2]`: among
all subintervals `[a, b] ⊆ [0, 1 / 2]` of span `b - a ≤ exactSpan q x`, the assigned level-set
interval maximizes the integrated RIS power `∫ p in a..b, normalizedExactPower S q p`. -/
theorem integral_le_exactAssignedPower_of_span_le {S q x a b : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hSpan : b - a ≤ exactSpan q x) :
    (∫ p in a..b, normalizedExactPower S q p) ≤ exactAssignedPower S q x := by
  have hL : 0 ≤ thresholdLevel S q x := by
    rw [thresholdLevel_scale]
    exact mul_nonneg hS.le (thresholdLevel_one_pos hq0 hq1 hx0).le
  obtain ⟨hB0, hBL, hBR, hBH⟩ := exactAssignedInterval_bounds hq0 hq1 hx0 hx1
  rw [exactAssignedPower_def]
  exact MeasureTheory.intervalIntegral_le_of_levelSet_unimodal
    hB0 hBL hBR hBH
    ha0 hab hb ((continuous_normalizedExactPower S hq0.ne').intervalIntegrable 0 (1 / 2)) hL
    ((strictMonoOn_normalizedExactPower_Iic_leftPeak hS hq0 hq1).monotoneOn.mono
      Set.Icc_subset_Iic_self)
    (strictAntiOn_normalizedExactPower_Icc_leftPeak_half hS hq0 hq1).antitoneOn
    (exactLeftEndpoint_cond hS hq0 hq1 hx0 hx1)
    (Or.inr (normalizedExactPower_rightEndpoint S hq0 hq1 hx0 hx1 hS))
    (by linarith only [exactSpan_def q x, hSpan])

/-- Universal usable-span monotonicity across normalized RIS heights: for any
`0 < q₁ < q₂ < 1 / 2` and any positive constant target power `0 < Pstar`, the usable span
`exactSpan q x` required to deliver `Pstar` strictly increases with `q`. -/
theorem exactSpan_lt_of_targetPower_eq {S q₁ q₂ x₁ x₂ Pstar : ℝ}
    (hS : 0 < S) (hq₁0 : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂1 : q₂ < 1 / 2)
    (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1) (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ ≤ 1)
    (hP : 0 < Pstar)
    (hEq₁ : exactAssignedPower S q₁ x₁ = Pstar)
    (hEq₂ : exactAssignedPower S q₂ x₂ = Pstar) :
    exactSpan q₁ x₁ < exactSpan q₂ x₂ := by
  by_contra hNot
  have hSpanLe : exactSpan q₂ x₂ ≤ exactSpan q₁ x₁ := le_of_not_gt hNot
  have hq₁1 : q₁ < 1 / 2 := hq₁₂.trans hq₂1
  have hq₂0 : 0 < q₂ := hq₁0.trans hq₁₂
  set a₁ : ℝ := leftPeakPos q₁ - exactLeftOffset q₁ x₁
  set b₁ : ℝ := leftPeakPos q₁ + exactRightOffset q₁ x₁
  set a₂ : ℝ := leftPeakPos q₂ - exactLeftOffset q₂ x₂
  set b₂ : ℝ := leftPeakPos q₂ + exactRightOffset q₂ x₂
  obtain ⟨hB₁0, hB₁L, hB₁R, hB₁H⟩ := exactAssignedInterval_bounds hq₁0 hq₁1 hx₁0 hx₁1
  obtain ⟨hB₂0, hB₂L, _, hB₂H⟩ := exactAssignedInterval_bounds hq₂0 hq₂1 hx₂0 hx₂1
  have hx₂Lt : x₂ < 1 := lt_of_le_of_ne hx₂1 fun hOne ↦ by
    have hZero : exactAssignedPower S q₂ x₂ = 0 :=
      hOne ▸ exactAssignedPower_at_one S hq₂0 hq₂1
    linarith only [hZero, hEq₂, hP]
  have ha₂b₂ : a₂ < b₂ := by
    dsimp only [a₂, b₂]
    linarith only [hB₂L, exactRightOffset_pos hq₂0 hq₂1 hx₂0 hx₂Lt]
  have hL : 0 ≤ thresholdLevel S q₁ x₁ := by
    rw [thresholdLevel_scale]
    exact mul_nonneg hS.le (thresholdLevel_one_pos hq₁0 hq₁1 hx₁0).le
  have hLt :
      (∫ p in a₂..b₂, normalizedExactPower S q₂ p) <
        ∫ p in a₁..b₁, normalizedExactPower S q₁ p :=
    MeasureTheory.intervalIntegral_lt_of_levelSet_unimodal
      hB₁0 hB₁L hB₁R hB₁H hB₂0 ha₂b₂ hB₂H
      ((continuous_normalizedExactPower S hq₁0.ne').intervalIntegrable 0 (1 / 2))
      ((continuous_normalizedExactPower S hq₂0.ne').intervalIntegrable a₂ b₂)
      hL
      ((strictMonoOn_normalizedExactPower_Iic_leftPeak hS hq₁0 hq₁1).monotoneOn.mono
        Set.Icc_subset_Iic_self)
      (strictAntiOn_normalizedExactPower_Icc_leftPeak_half hS hq₁0 hq₁1).antitoneOn
      (exactLeftEndpoint_cond hS hq₁0 hq₁1 hx₁0 hx₁1)
      (Or.inr (normalizedExactPower_rightEndpoint S hq₁0 hq₁1 hx₁0 hx₁1 hS))
      (fun p _ ↦ normalizedExactPower_strictAntiOn_q hS p hq₁0 hq₂0 hq₁₂)
      (by dsimp only [a₁, b₁, a₂, b₂]; linarith only [exactSpan_def q₁ x₁, exactSpan_def q₂ x₂,
        hSpanLe])
  rw [← exactAssignedPower_def, ← exactAssignedPower_def, hEq₁, hEq₂] at hLt
  exact lt_irrefl Pstar hLt

end Papers.arxiv_2105_07383
