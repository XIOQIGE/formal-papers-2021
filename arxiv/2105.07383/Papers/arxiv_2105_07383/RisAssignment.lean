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
public import Papers.arxiv_2105_07383.PiecewiseApproximation
public import Papers.arxiv_2105_07383.ExactAssignment

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise Linear Level-Set Scheduler, Superlevel Optimality, and Section V Benchmarks

This module formalizes the piecewise linear RIS level-set scheduler and Section V benchmarks in
Lean with standard axioms, covering interior and boundary-clamped level sets (`pwDeltaLeft`,
`pwDeltaRight`, `pwSpan`), constant-power scheduling (`pwAssignedPower`, `pwAssignedPower_scale`,
`existsUnique_xStar_for_targetPower`), strict antitonicity of `piecewiseApproxPower` in $q$,
superlevel optimality and universal usable-span monotonicity via
`PaperLib.MeasureTheory.Integral.SuperlevelInterval`, the boundary-clamping counterexample,
the compiled $(q, x^*) = (1/25, 85/100)$ benchmark, an unconditional scheduler non-vacuity
witness, a two-height constant-power span-monotonicity witness
(`section5_span_monotonicity_witness`), and the Section V operating-point verification showing
that increasing `q` from `1 / 25` to `1 / 20` at constant target power strictly decreases `x*`
below `85 / 100` while strictly increasing the usable span
(`section5_operating_point_xStar_decrease`).

## Main declarations

* **Piecewise linear level-set scheduler and constant-power scheduling**:
  `pwDeltaRight`, `pwDeltaLeft`, `pwSpan`, `piecewiseApproxPower_rightEndpoint`,
  `piecewiseApproxPower_leftEndpoint_interior`,
  `normalizedThreshold_piecewiseApproxPower_leftEndpoint`,
  `normalizedThreshold_piecewiseApproxPower_rightEndpoint`,
  `pwDeltaLeft_eq_leftPeakPos_of_le_critical`, `piecewiseApproxPower_leftEndpoint_clamped`,
  `pwAssignedPower`, `pwAssignedPower_scale`, `integral_piecewiseApproxPower_assigned`, and
  `existsUnique_xStar_for_targetPower`.
* **Piecewise superlevel optimality, span monotonicity, and trade-offs**:
  `strictAntiOn_piecewiseApproxPower_q`, `integral_le_pwAssignedPower_of_span_le`,
  `pwSpan_lt_of_targetPower_eq`, `strictMonoOn_pwSpan_clamped_formula`, and
  `pwSpan_eq_clamped_of_le_critical`.
* **Boundary-clamping counterexample, numerical benchmarks, and witnesses**:
  `section5_errata_boundary_clamping_counterexample`, `section5_benchmark_q_one_div_25`,
  `section5_scheduler_nonvacuity_witness`, `section5_span_monotonicity_witness`, and
  `section5_operating_point_xStar_decrease`.

## Source correspondence

`arXiv:2105.07383v1` (`main.tex`):
* Section V (`RIS Assignment Algorithm`, lines 839–1014): all declarations in this module.

## Formalization notes

* In Section V (lines 864–874), the level-set equations
  $P(p^*(q) - \Delta_l, q) = P(p^*(q) + \Delta_r, q) =
  P_{\min}(q) + x^*(q)(P_{\max}(q) - P_{\min}(q))$
  omit the transmitter-boundary clamp $\Delta_l \le p^*(q)$ when $x^*(q)$ falls below the
  boundary ratio $x_{\mathrm{crit}}(q) = (P(0, q) - P_{\min}(q)) / (P_{\max}(q) - P_{\min}(q))$.
  At the compiled operating point $(q, x^*) = (0.04, 0.85) = (1/25, 85/100)$ ($z = 1\text{ m},
  r = 25\text{ m}$, where $x_{\mathrm{crit}}(1/25) \approx 0.998361$),
  `section5_errata_boundary_clamping_counterexample` proves that both the exact power and the
  piecewise linear approximation strictly exceed the threshold level across all of
  $[0, p^*(1/25)]$, whereas clamping $\Delta_l = p^*(1/25)$ yields the clamped spans verified in
  `section5_benchmark_q_one_div_25`.
-/

public section

namespace Papers.arxiv_2105_07383

/-! ### 1. Piecewise Linear Level-Set Scheduler and Constant-Power Scheduling -/

/-- Right level-set offset `Δ_r(q, x) = (1 - x) * (1 / 2 - leftPeakPos q)` in the piecewise linear
approximation. -/
noncomputable def pwDeltaRight (q x : ℝ) : ℝ := (1 - x) * (1 / 2 - leftPeakPos q)

/-- Definitional unfolding of `pwDeltaRight`. -/
theorem pwDeltaRight_def (q x : ℝ) :
    pwDeltaRight q x = (1 - x) * (1 / 2 - leftPeakPos q) := by rw [pwDeltaRight]

/-- Transmitter-boundary-clamped left level-set offset `Δ_l(q, x)` in the piecewise linear
approximation. -/
noncomputable def pwDeltaLeft (q x : ℝ) : ℝ :=
  min (leftPeakPos q)
    ((1 - x) * (pMax 1 q - pMin 1 q) / (pMax 1 q - pEdge 1 q) * leftPeakPos q)

/-- Definitional unfolding of `pwDeltaLeft`. -/
theorem pwDeltaLeft_def (q x : ℝ) :
    pwDeltaLeft q x =
      min (leftPeakPos q)
        ((1 - x) * (pMax 1 q - pMin 1 q) / (pMax 1 q - pEdge 1 q) * leftPeakPos q) := by
  rw [pwDeltaLeft]

/-- Total usable normalized corridor span `Δ(q, x) = pwDeltaLeft q x + pwDeltaRight q x` in the
piecewise linear approximation. -/
noncomputable def pwSpan (q x : ℝ) : ℝ := pwDeltaLeft q x + pwDeltaRight q x

/-- Definitional unfolding of `pwSpan`. -/
theorem pwSpan_def (q x : ℝ) : pwSpan q x = pwDeltaLeft q x + pwDeltaRight q x := by rw [pwSpan]

/-- Nonnegativity `0 ≤ pwDeltaLeft q x` for `0 < q < 1 / 2` and `x ≤ 1`. -/
theorem pwDeltaLeft_nonneg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx1 : x ≤ 1) :
    0 ≤ pwDeltaLeft q x := by
  rw [pwDeltaLeft_def]; refine le_min (leftPeakPos_nonneg q) ?_
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h2 : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have h3 : 0 < pMax 1 q - pEdge 1 q := sub_pos.mpr (pEdge_lt_pMax zero_lt_one hq0)
  have h4 : 0 ≤ leftPeakPos q := leftPeakPos_nonneg q
  positivity

/-- Upper bound `pwDeltaLeft q x ≤ leftPeakPos q` for all `q, x : ℝ`. -/
theorem pwDeltaLeft_le_leftPeakPos (q x : ℝ) : pwDeltaLeft q x ≤ leftPeakPos q := by
  rw [pwDeltaLeft_def]; exact min_le_left _ _

/-- Transmitter-boundary nonnegativity `0 ≤ leftPeakPos q - pwDeltaLeft q x` for all `q, x : ℝ`. -/
theorem leftPeakPos_sub_pwDeltaLeft_nonneg (q x : ℝ) : 0 ≤ leftPeakPos q - pwDeltaLeft q x :=
  sub_nonneg.mpr (pwDeltaLeft_le_leftPeakPos q x)

/-- Nonnegativity `0 ≤ pwDeltaRight q x` for `x ≤ 1`. -/
theorem pwDeltaRight_nonneg (q : ℝ) {x : ℝ} (hx1 : x ≤ 1) : 0 ≤ pwDeltaRight q x := by
  rw [pwDeltaRight_def]; exact mul_nonneg (sub_nonneg.mpr hx1)
    (sub_nonneg.mpr (leftPeakPos_le_half q))

/-- Midpoint containment `leftPeakPos q + pwDeltaRight q x ≤ 1 / 2` for `0 ≤ x`. -/
theorem leftPeakPos_add_pwDeltaRight_le_half (q : ℝ) {x : ℝ} (hx0 : 0 ≤ x) :
    leftPeakPos q + pwDeltaRight q x ≤ 1 / 2 := by
  rw [pwDeltaRight_def]; linarith [mul_nonneg hx0 (sub_nonneg.mpr (leftPeakPos_le_half q))]

private lemma piecewiseApproxPower_of_Icc_leftPeak_half (S : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) {p : ℝ} (hp : p ∈ Set.Icc (leftPeakPos q) (1 / 2)) :
    piecewiseApproxPower S q p =
      2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p) /
        (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
        16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  rcases eq_or_lt_of_le hp.1 with rfl | hpLt
  · rw [piecewiseApproxPower_eq_leftPeak S hq0 hq1, leftPeakPos_def]
    set s : ℝ := Real.sqrt (1 - 4 * q ^ 2)
    have hsPos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
    have h4q1 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · exact piecewiseApproxPower_of_leftPeak_lt_le_half S q hpLt hp.2

/-- Exact right level-set identity
`piecewiseApproxPower S q (leftPeakPos q + pwDeltaRight q x) = thresholdLevel S q x`
for `0 < q < 1 / 2` and `0 ≤ x ≤ 1`. -/
theorem piecewiseApproxPower_rightEndpoint (S : ℝ) {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    piecewiseApproxPower S q (leftPeakPos q + pwDeltaRight q x) = thresholdLevel S q x := by
  have hMem : leftPeakPos q + pwDeltaRight q x ∈ Set.Icc (leftPeakPos q) (1 / 2) :=
    ⟨le_add_of_nonneg_right (pwDeltaRight_nonneg q hx1), leftPeakPos_add_pwDeltaRight_le_half q hx0⟩
  rw [piecewiseApproxPower_of_Icc_leftPeak_half S hq0 hq1 hMem, pwDeltaRight_def, leftPeakPos_def,
    thresholdLevel_def, pMin_def, pMax_def]
  set s : ℝ := Real.sqrt (1 - 4 * q ^ 2)
  have hsPos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h4q1 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma one_sub_criticalThreshold_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    1 - criticalThreshold q = (pMax 1 q - pEdge 1 q) / (pMax 1 q - pMin 1 q) := by
  rw [criticalThreshold_def, normalizedThreshold_def]
  have hDenNe : pMax 1 q - pMin 1 q ≠ 0 := pMax_sub_pMin_ne_zero one_ne_zero hq0 hq1
  field_simp; ring

private lemma pwDeltaLeft_interior_eq {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx : criticalThreshold q ≤ x) :
    pwDeltaLeft q x =
      (1 - x) * (pMax 1 q - pMin 1 q) / (pMax 1 q - pEdge 1 q) * leftPeakPos q := by
  rw [pwDeltaLeft_def]; refine min_eq_right ?_
  have hSub : 1 - x ≤ 1 - criticalThreshold q := by linarith
  rw [one_sub_criticalThreshold_eq hq0 hq1] at hSub
  have hNumPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hDenPos : 0 < pMax 1 q - pEdge 1 q := sub_pos.mpr (pEdge_lt_pMax zero_lt_one hq0)
  have hRatio : (1 - x) * (pMax 1 q - pMin 1 q) / (pMax 1 q - pEdge 1 q) ≤ 1 := by
    rw [div_le_one hDenPos]
    exact (mul_le_mul_of_nonneg_right hSub hNumPos.le).trans_eq (div_mul_cancel₀ _ hNumPos.ne')
  simpa using mul_le_mul_of_nonneg_right hRatio (leftPeakPos_nonneg q)

private lemma branch1_slope_mul_leftPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) :
    2 * S * leftPeakPos q / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) =
      pMax S q - pEdge S q := by
  rw [leftPeakPos_def, pMax_def, pEdge_def]
  have hsLt : Real.sqrt (1 - 4 * q ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_pos hq0]
  have h1s : 1 - Real.sqrt (1 - 4 * q ^ 2) ≠ 0 := by linarith
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h1q : 1 + q ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact interior left level-set identity
`piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x) = thresholdLevel S q x`
when `criticalThreshold q ≤ x ≤ 1`. -/
theorem piecewiseApproxPower_leftEndpoint_interior (S : ℝ) {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hxCrit : criticalThreshold q ≤ x) (hx1 : x ≤ 1) :
    piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x) = thresholdLevel S q x := by
  have hLe : leftPeakPos q - pwDeltaLeft q x ≤ leftPeakPos q := by
    linarith [pwDeltaLeft_nonneg hq0 hq1 hx1]
  rw [piecewiseApproxPower_of_le_leftPeak S q hLe, pwDeltaLeft_interior_eq hq0 hq1 hxCrit]
  have hDenPos : 0 < pMax 1 q - pEdge 1 q := sub_pos.mpr (pEdge_lt_pMax zero_lt_one hq0)
  set r : ℝ := (1 - x) * (pMax 1 q - pMin 1 q) / (pMax 1 q - pEdge 1 q)
  have hSplit :
      2 * S * (leftPeakPos q - r * leftPeakPos q) /
          ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) + S / (q ^ 2 * (q ^ 2 + 1)) =
        (1 - r) * (2 * S * leftPeakPos q / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2)))) +
          pEdge S q := by rw [pEdge_def]; ring
  rw [hSplit, branch1_slope_mul_leftPeak S hq0, pMax_scale S q, pEdge_scale S q]
  have hProd : r * (S * pMax 1 q - S * pEdge 1 q) = S * ((1 - x) * (pMax 1 q - pMin 1 q)) := by
    dsimp only [r]
    rw [show S * pMax 1 q - S * pEdge 1 q = S * (pMax 1 q - pEdge 1 q) by ring]
    field_simp
  rw [thresholdLevel_def, pMin_scale S q, pMax_scale S q]; linarith

/-- Normalized threshold recovery on the interior left branch for `0 < S`. -/
theorem normalizedThreshold_piecewiseApproxPower_leftEndpoint {S q x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hxCrit : criticalThreshold q ≤ x) (hx1 : x ≤ 1) :
    normalizedThreshold S q (piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x)) = x := by
  rw [piecewiseApproxPower_leftEndpoint_interior S hq0 hq1 hxCrit hx1]
  exact normalizedThreshold_thresholdLevel hS.ne' hq0 hq1 x

/-- Normalized threshold recovery on the right branch for `0 < S`. -/
theorem normalizedThreshold_piecewiseApproxPower_rightEndpoint {S q x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    normalizedThreshold S q (piecewiseApproxPower S q (leftPeakPos q + pwDeltaRight q x)) = x := by
  rw [piecewiseApproxPower_rightEndpoint S hq0 hq1 hx0 hx1]
  exact normalizedThreshold_thresholdLevel hS.ne' hq0 hq1 x

/-- Transmitter-boundary clamping identity `pwDeltaLeft q x = leftPeakPos q` whenever
`x ≤ criticalThreshold q` and `0 < q < 1 / 2`. -/
theorem pwDeltaLeft_eq_leftPeakPos_of_le_critical {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx : x ≤ criticalThreshold q) :
    pwDeltaLeft q x = leftPeakPos q := by
  rw [pwDeltaLeft_def]; refine min_eq_left ?_
  have hSub : 1 - criticalThreshold q ≤ 1 - x := by linarith
  rw [one_sub_criticalThreshold_eq hq0 hq1] at hSub
  have hNumPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hDenPos : 0 < pMax 1 q - pEdge 1 q := sub_pos.mpr (pEdge_lt_pMax zero_lt_one hq0)
  have hRatio : 1 ≤ (1 - x) * (pMax 1 q - pMin 1 q) / (pMax 1 q - pEdge 1 q) := by
    rw [le_div_iff₀ hDenPos, one_mul]
    exact (div_mul_cancel₀ _ hNumPos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hSub hNumPos.le)
  simpa using mul_le_mul_of_nonneg_right hRatio (leftPeakPos_nonneg q)

/-- Transmitter-boundary clamping behavior when `x < criticalThreshold q`: `pwDeltaLeft q x`
clamps at `leftPeakPos q` (left endpoint `0`), and `piecewiseApproxPower S q` strictly exceeds
`thresholdLevel S q x` across the entire left interval `[0, leftPeakPos q]`. -/
theorem piecewiseApproxPower_leftEndpoint_clamped {S q x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx : x < criticalThreshold q) :
    pwDeltaLeft q x = leftPeakPos q ∧
      ∀ p ∈ Set.Icc 0 (leftPeakPos q), thresholdLevel S q x < piecewiseApproxPower S q p := by
  refine ⟨pwDeltaLeft_eq_leftPeakPos_of_le_critical hq0 hq1 hx.le, fun p hp ↦ ?_⟩
  have hDenPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
  have hx' : x < (pEdge 1 q - pMin 1 q) / (pMax 1 q - pMin 1 q) := hx
  have hThresh1 : thresholdLevel 1 q x < pEdge 1 q := by
    rw [thresholdLevel_def]; linarith [(lt_div_iff₀ hDenPos).mp hx']
  have hThreshS : thresholdLevel S q x < piecewiseApproxPower S q 0 := by
    rw [piecewiseApproxPower_zero S hq0 hq1, normalizedExactPower_zero_eq_pEdge S hq0.ne',
      thresholdLevel_scale S q x, pEdge_scale S q]
    exact mul_lt_mul_of_pos_left hThresh1 hS
  exact lt_of_lt_of_le hThreshS
    ((strictMonoOn_piecewiseApproxPower_Iic_leftPeak hS hq0 hq1).monotoneOn
      (leftPeakPos_nonneg q) hp.2 hp.1)

/-- Constant-power trapezoidal integral `P^*(S, q, x)` of `piecewiseApproxPower S q` over the
assigned RIS interval `[leftPeakPos q - pwDeltaLeft q x, leftPeakPos q + pwDeltaRight q x]`. -/
noncomputable def pwAssignedPower (S q x : ℝ) : ℝ :=
  ((piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x) + pMax S q) / 2) *
      pwDeltaLeft q x +
    ((pMax S q + thresholdLevel S q x) / 2) * pwDeltaRight q x

/-- Definitional unfolding of `pwAssignedPower`. -/
theorem pwAssignedPower_def (S q x : ℝ) :
    pwAssignedPower S q x =
      ((piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x) + pMax S q) / 2) *
          pwDeltaLeft q x +
        ((pMax S q + thresholdLevel S q x) / 2) * pwDeltaRight q x := by rw [pwAssignedPower]

/-- Scale homogeneity `pwAssignedPower S q x = S * pwAssignedPower 1 q x`. -/
theorem pwAssignedPower_scale (S q x : ℝ) :
    pwAssignedPower S q x = S * pwAssignedPower 1 q x := by
  have hPwScale : ∀ p : ℝ, piecewiseApproxPower S q p = S * piecewiseApproxPower 1 q p := by
    intro p
    simp only [piecewiseApproxPower_def, piecewiseLeftHalf_def]
    split_ifs <;> ring
  rw [pwAssignedPower_def, pwAssignedPower_def, hPwScale, pMax_scale S q,
    thresholdLevel_scale S q x]
  ring

private lemma integral_affine (m c a b : ℝ) :
    ∫ p in a..b, (m * p + c) = (((m * a + c) + (m * b + c)) / 2) * (b - a) := by
  have hDeriv : ∀ p ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ m * x ^ 2 / 2 + c * x) (m * p + c) p := fun p _ ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hEq : slope (fun x : ℝ ↦ m * x ^ 2 / 2 + c * x) p =ᶠ[nhdsWithin p {p}ᶜ]
        fun x : ℝ ↦ m * (x + p) / 2 + c := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field]
      have hne : x - p ≠ 0 := sub_ne_zero.mpr hx
      field_simp
      ring
    have hLim : Filter.Tendsto (fun x : ℝ ↦ m * (x + p) / 2 + c)
        (nhdsWithin p {p}ᶜ) (nhds (m * p + c)) := by
      have hCont : Continuous (fun x : ℝ ↦ m * (x + p) / 2 + c) := by fun_prop
      have hAt : m * (p + p) / 2 + c = m * p + c := by ring
      rw [← hAt]
      exact hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hLim.congr' hEq.symm
  have hInt : IntervalIntegrable (fun p : ℝ ↦ m * p + c) MeasureTheory.volume a b :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  ring

/-- Exact interval-integral identity for the assigned RIS corridor segment in the piecewise
linear model for `0 < q < 1 / 2` and `0 ≤ x ≤ 1`. -/
theorem integral_piecewiseApproxPower_assigned (S : ℝ) {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ p in (leftPeakPos q - pwDeltaLeft q x)..(leftPeakPos q + pwDeltaRight q x),
        piecewiseApproxPower S q p =
      pwAssignedPower S q x := by
  set a : ℝ := leftPeakPos q - pwDeltaLeft q x
  set m : ℝ := leftPeakPos q
  set b : ℝ := leftPeakPos q + pwDeltaRight q x
  have ham : a ≤ m := by dsimp [a, m]; linarith [pwDeltaLeft_nonneg hq0 hq1 hx1]
  have hmb : m ≤ b := by dsimp [m, b]; linarith [pwDeltaRight_nonneg q hx1]
  have hbHalf : b ≤ 1 / 2 := leftPeakPos_add_pwDeltaRight_le_half q hx0
  have hCont := continuous_piecewiseApproxPower S hq0 hq1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable a m) (hCont.intervalIntegrable m b), pwAssignedPower_def]
  set slope1 : ℝ := 2 * S / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2)))
  set const1 : ℝ := S / (q ^ 2 * (q ^ 2 + 1))
  have hEq1 : Set.EqOn (fun p ↦ piecewiseApproxPower S q p) (fun p ↦ slope1 * p + const1)
      (Set.uIcc a m) := fun p hp ↦ by
    rw [Set.uIcc_of_le ham] at hp
    dsimp only
    rw [piecewiseApproxPower_of_le_leftPeak S q hp.2]
    dsimp only [slope1, const1]; ring
  have hVal1a : slope1 * a + const1 = piecewiseApproxPower S q a :=
    (hEq1 Set.left_mem_uIcc).symm
  have hVal1m : slope1 * m + const1 = pMax S q := by
    rw [pMax_def, ← piecewiseApproxPower_eq_leftPeak S hq0 hq1]
    exact (hEq1 Set.right_mem_uIcc).symm
  have hLeftInt :
      ∫ p in a..m, piecewiseApproxPower S q p =
        ((piecewiseApproxPower S q a + pMax S q) / 2) * pwDeltaLeft q x := by
    rw [intervalIntegral.integral_congr hEq1, integral_affine, hVal1a, hVal1m,
      show m - a = pwDeltaLeft q x by dsimp [m, a]; ring]
  set slope2 : ℝ := -(2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) /
    (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2))
  set const2 : ℝ := S * (16 * q ^ 4 - 8 * q ^ 2 + 1) /
    (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) + 16 * S / (4 * q ^ 2 + 1) ^ 2
  have hEq2 : Set.EqOn (fun p ↦ piecewiseApproxPower S q p) (fun p ↦ slope2 * p + const2)
      (Set.uIcc m b) := fun p hp ↦ by
    rw [Set.uIcc_of_le hmb] at hp
    dsimp only
    rw [piecewiseApproxPower_of_Icc_leftPeak_half S hq0 hq1 ⟨hp.1, hp.2.trans hbHalf⟩]
    dsimp only [slope2, const2]; ring
  have hVal2m : slope2 * m + const2 = pMax S q := by
    rw [pMax_def, ← piecewiseApproxPower_eq_leftPeak S hq0 hq1]
    exact (hEq2 Set.left_mem_uIcc).symm
  have hVal2b : slope2 * b + const2 = thresholdLevel S q x := by
    rw [← piecewiseApproxPower_rightEndpoint S hq0 hq1 hx0 hx1]
    exact (hEq2 Set.right_mem_uIcc).symm
  have hRightInt :
      ∫ p in m..b, piecewiseApproxPower S q p =
        ((pMax S q + thresholdLevel S q x) / 2) * pwDeltaRight q x := by
    rw [intervalIntegral.integral_congr hEq2, integral_affine, hVal2m, hVal2b,
      show b - m = pwDeltaRight q x by dsimp [b, m]; ring]
  rw [hLeftInt, hRightInt]

private lemma pwAssignedPower_at_one (S q : ℝ) : pwAssignedPower S q 1 = 0 := by
  rw [pwAssignedPower_def, pwDeltaRight_def, pwDeltaLeft_def]
  have hZero :
      (1 - (1 : ℝ)) * (pMax 1 q - pMin 1 q) / (pMax 1 q - pEdge 1 q) * leftPeakPos q = 0 := by
    ring
  rw [hZero, min_eq_right (leftPeakPos_nonneg q)]; ring

private lemma strictAntiOn_pwAssignedPower {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictAntiOn (pwAssignedPower S q) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hx
  rw [pwAssignedPower_def, pwAssignedPower_def]
  set slope : ℝ := 2 * S / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2)))
  have hLeftExpr : ∀ x : ℝ, x ≤ 1 →
      ((piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x) + pMax S q) / 2) *
          pwDeltaLeft q x =
        (pMax S q - slope / 2 * pwDeltaLeft q x) * pwDeltaLeft q x := fun x hx1 ↦ by
    rw [piecewiseApproxPower_of_le_leftPeak S q (by linarith [pwDeltaLeft_nonneg hq0 hq1 hx1])]
    have hPeak : slope * leftPeakPos q + S / (q ^ 2 * (q ^ 2 + 1)) = pMax S q := by
      rw [pMax_def, ← piecewiseApproxPower_eq_leftPeak S hq0 hq1,
        piecewiseApproxPower_of_le_leftPeak S q le_rfl]; dsimp only [slope]; ring
    have hVal : 2 * S * (leftPeakPos q - pwDeltaLeft q x) /
        ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) + S / (q ^ 2 * (q ^ 2 + 1)) =
        pMax S q - slope * pwDeltaLeft q x := by rw [← hPeak]; dsimp only [slope]; ring
    rw [hVal]; ring
  rw [hLeftExpr x₁ hx₁.2, hLeftExpr x₂ hx₂.2]
  have hdLe : pwDeltaLeft q x₂ ≤ pwDeltaLeft q x₁ := by
    rw [pwDeltaLeft_def, pwDeltaLeft_def]; refine min_le_min le_rfl ?_
    have hNumPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
    have hDenPos : 0 < pMax 1 q - pEdge 1 q := sub_pos.mpr (pEdge_lt_pMax zero_lt_one hq0)
    have hLPos : 0 < leftPeakPos q := leftPeakPos_pos hq0 hq1.le
    have hSub : 1 - x₂ ≤ 1 - x₁ := by linarith
    gcongr
  have hSlopePos : 0 < slope := by
    have hsLt : Real.sqrt (1 - 4 * q ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_pos hq0]
    exact div_pos (by positivity) (mul_pos (by positivity) (by linarith))
  have hMidPos : 0 < pMax S q - slope / 2 * (pwDeltaLeft q x₁ + pwDeltaLeft q x₂) := by
    have hSumLe : pwDeltaLeft q x₁ + pwDeltaLeft q x₂ ≤ 2 * leftPeakPos q := by
      linarith [pwDeltaLeft_le_leftPeakPos q x₁, pwDeltaLeft_le_leftPeakPos q x₂]
    have hSlopePeak : pMax S q - slope * leftPeakPos q = pEdge S q := by
      rw [pMax_def, ← piecewiseApproxPower_eq_leftPeak S hq0 hq1,
        piecewiseApproxPower_of_le_leftPeak S q le_rfl, pEdge_def]; dsimp only [slope]; ring
    have hEdgePos : 0 < pEdge S q := by rw [pEdge_def]; positivity
    nlinarith
  have hLeftLe : (pMax S q - slope / 2 * pwDeltaLeft q x₂) * pwDeltaLeft q x₂ ≤
      (pMax S q - slope / 2 * pwDeltaLeft q x₁) * pwDeltaLeft q x₁ := by
    have hDiff : (pMax S q - slope / 2 * pwDeltaLeft q x₁) * pwDeltaLeft q x₁ -
        (pMax S q - slope / 2 * pwDeltaLeft q x₂) * pwDeltaLeft q x₂ =
        (pwDeltaLeft q x₁ - pwDeltaLeft q x₂) *
          (pMax S q - slope / 2 * (pwDeltaLeft q x₁ + pwDeltaLeft q x₂)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hdLe) hMidPos.le]
  have hMinMax : 0 < pMax S q - pMin S q := sub_pos.mpr (pMin_lt_pMax hS hq0 hq1)
  have hMinPos : 0 < pMin S q := by rw [pMin_def]; positivity
  have hHalfSubPos : 0 < 1 / 2 - leftPeakPos q := sub_pos.mpr (leftPeakPos_lt_half hq0 hq1)
  have hQuadPos : 0 < (x₂ - x₁) * (2 * pMin S q + (pMax S q - pMin S q) * (x₁ + x₂)) :=
    mul_pos (sub_pos.mpr hx) (by nlinarith [hx₁.1, hx₂.1])
  have hRightDiff : ((pMax S q + thresholdLevel S q x₁) / 2) * pwDeltaRight q x₁ -
      ((pMax S q + thresholdLevel S q x₂) / 2) * pwDeltaRight q x₂ =
      (1 / 2 - leftPeakPos q) / 2 *
        ((x₂ - x₁) * (2 * pMin S q + (pMax S q - pMin S q) * (x₁ + x₂))) := by
    rw [thresholdLevel_def, thresholdLevel_def, pwDeltaRight_def, pwDeltaRight_def]; ring
  linarith [mul_pos (half_pos hHalfSubPos) hQuadPos]

/-- Existence and uniqueness of the normalized threshold ratio `x^* ∈ [0, 1]` achieving any target
constant power `P^* ∈ [0, pwAssignedPower S q 0]` in the piecewise linear scheduler. -/
theorem existsUnique_xStar_for_targetPower {S q Pstar : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hP0 : 0 ≤ Pstar) (hP1 : Pstar ≤ pwAssignedPower S q 0) :
    ∃! xStar ∈ Set.Icc (0 : ℝ) 1, pwAssignedPower S q xStar = Pstar := by
  have hCont : Continuous (pwAssignedPower S q) := by
    have hL : Continuous (fun x ↦ pwDeltaLeft q x) := by simp_rw [pwDeltaLeft_def]; fun_prop
    have hR : Continuous (fun x ↦ pwDeltaRight q x) := by simp_rw [pwDeltaRight_def]; fun_prop
    have hT : Continuous (fun x ↦ thresholdLevel S q x) := by simp_rw [thresholdLevel_def]; fun_prop
    have hComp : Continuous (fun x ↦ piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x)) :=
      (continuous_piecewiseApproxPower S hq0 hq1).comp (continuous_const.sub hL)
    change Continuous (fun x ↦ pwAssignedPower S q x)
    simp_rw [pwAssignedPower_def]
    exact (((hComp.add continuous_const).div_const 2).mul hL).add
      (((continuous_const.add hT).div_const 2).mul hR)
  have hMem : Pstar ∈ Set.Icc (pwAssignedPower S q 1) (pwAssignedPower S q 0) := by
    rw [pwAssignedPower_at_one]; exact ⟨hP0, hP1⟩
  obtain ⟨xStar, hxStar, hEq⟩ := intermediate_value_Icc' zero_le_one hCont.continuousOn hMem
  exact ⟨xStar, ⟨hxStar, hEq⟩, fun y ⟨hy, hyEq⟩ ↦
    (strictAntiOn_pwAssignedPower hS hq0 hq1).injOn hy hxStar (hyEq.trans hEq.symm)⟩

/-! ### 2. Superlevel Optimality, Monotonicity in `q`, and Trade-off Laws -/

private lemma piecewiseApproxPower_branch1_lt {S p q₁ q₂ : ℝ}
    (hS : 0 < S) (hp0 : 0 ≤ p) (hq₁0 : 0 < q₁) (hq₂1 : q₂ < 1 / 2) (hq : q₁ < q₂)
    (hp₁ : p ≤ leftPeakPos q₁) (hp₂ : p ≤ leftPeakPos q₂) :
    piecewiseApproxPower S q₂ p < piecewiseApproxPower S q₁ p := by
  rw [piecewiseApproxPower_of_le_leftPeak S q₁ hp₁, piecewiseApproxPower_of_le_leftPeak S q₂ hp₂]
  have hq₂0 : 0 < q₂ := hq₁0.trans hq
  have hq₁1 : q₁ < 1 / 2 := hq.trans hq₂1
  have hsLt : Real.sqrt (1 - 4 * q₂ ^ 2) < Real.sqrt (1 - 4 * q₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hSlopeEq : ∀ q : ℝ, 0 < q → q < 1 / 2 →
      2 * S * p / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) =
        S * p * ((1 + Real.sqrt (1 - 4 * q ^ 2)) / (2 * q ^ 2 * (1 + q ^ 2))) := by
    intro q hq0 hq1
    set s : ℝ := Real.sqrt (1 - 4 * q ^ 2)
    have hsLt' : s < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_pos hq0]
    have hsNonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hSq : s ^ 2 = 1 - 4 * q ^ 2 := Real.sq_sqrt (by nlinarith)
    have hConj : (1 - s) * (1 + s) = 4 * q ^ 2 := by nlinarith [hSq]
    have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
    have h1q : 1 + q ^ 2 ≠ 0 := by positivity
    calc
      2 * S * p / ((1 + q ^ 2) * (1 - s))
          = 2 * S * p * (1 + s) / (((1 + q ^ 2) * (1 - s)) * (1 + s)) := by
            rw [mul_div_mul_right _ _ (by positivity)]
      _ = 2 * S * p * (1 + s) / ((1 + q ^ 2) * (4 * q ^ 2)) := by
            rw [mul_assoc (1 + q ^ 2), hConj]
      _ = S * p * ((1 + s) / (2 * q ^ 2 * (1 + q ^ 2))) := by field_simp; ring
  rw [hSlopeEq q₁ hq₁0 hq₁1, hSlopeEq q₂ hq₂0 hq₂1]
  have hs₂Nonneg : 0 ≤ Real.sqrt (1 - 4 * q₂ ^ 2) := Real.sqrt_nonneg _
  have hqSq : q₁ ^ 2 < q₂ ^ 2 := by nlinarith
  have hDen1 : q₁ ^ 2 * (1 + q₁ ^ 2) < q₂ ^ 2 * (1 + q₂ ^ 2) :=
    mul_lt_mul'' hqSq (by linarith) (sq_nonneg q₁) (by positivity)
  have hDen2 : q₁ ^ 2 * (q₁ ^ 2 + 1) < q₂ ^ 2 * (q₂ ^ 2 + 1) := by linarith
  have hFrac1 : (1 + Real.sqrt (1 - 4 * q₂ ^ 2)) / (2 * q₂ ^ 2 * (1 + q₂ ^ 2)) <
      (1 + Real.sqrt (1 - 4 * q₁ ^ 2)) / (2 * q₁ ^ 2 * (1 + q₁ ^ 2)) :=
    (div_lt_div_of_pos_right (by linarith) (by positivity)).trans
      (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith))
  have hTerm1 := mul_le_mul_of_nonneg_left hFrac1.le (mul_nonneg hS.le hp0)
  have hTerm2 : S / (q₂ ^ 2 * (q₂ ^ 2 + 1)) < S / (q₁ ^ 2 * (q₁ ^ 2 + 1)) :=
    div_lt_div_of_pos_left hS (by positivity) hDen2
  linarith

private lemma piecewiseApproxPower_branch2_lt {S p q₁ q₂ : ℝ}
    (hS : 0 < S) (hpHalf : p ≤ 1 / 2) (hq₁0 : 0 < q₁) (hq₂1 : q₂ < 1 / 2) (hq : q₁ < q₂)
    (hp₁ : leftPeakPos q₁ ≤ p) (hp₂ : leftPeakPos q₂ ≤ p) :
    piecewiseApproxPower S q₂ p < piecewiseApproxPower S q₁ p := by
  have hq₂0 : 0 < q₂ := hq₁0.trans hq
  have hq₁1 : q₁ < 1 / 2 := hq.trans hq₂1
  rw [piecewiseApproxPower_of_Icc_leftPeak_half S hq₁0 hq₁1 ⟨hp₁, hpHalf⟩,
    piecewiseApproxPower_of_Icc_leftPeak_half S hq₂0 hq₂1 ⟨hp₂, hpHalf⟩]
  have hRewrite : ∀ q : ℝ, 0 < q → q < 1 / 2 →
      2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p) /
          (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
        16 * S / (4 * q ^ 2 + 1) ^ 2 =
      8 * S / (2 - Real.sqrt (1 - 4 * q ^ 2) ^ 2) ^ 2 *
        (2 + Real.sqrt (1 - 4 * q ^ 2) ^ 3 * (1 / 2 - p) /
          (1 - Real.sqrt (1 - 4 * q ^ 2) ^ 2)) := by
    intro q hq0 hq1
    set u : ℝ := Real.sqrt (1 - 4 * q ^ 2)
    have huPos : 0 < u := Real.sqrt_pos.mpr (by nlinarith)
    have huSq : u ^ 2 = 1 - 4 * q ^ 2 := Real.sq_sqrt (by nlinarith)
    have huLt1 : u < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_pos hq0]
    have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
    have h4q1 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith
    have h2u : 2 - u ^ 2 ≠ 0 := by nlinarith
    have hq2 : q ^ 2 = (1 - u ^ 2) / 4 := by linarith
    field_simp; rw [hq2]; ring
  rw [hRewrite q₁ hq₁0 hq₁1, hRewrite q₂ hq₂0 hq₂1]
  set u₁ : ℝ := Real.sqrt (1 - 4 * q₁ ^ 2)
  set u₂ : ℝ := Real.sqrt (1 - 4 * q₂ ^ 2)
  have hu₁Pos : 0 < u₁ := Real.sqrt_pos.mpr (by nlinarith)
  have hu₂Pos : 0 < u₂ := Real.sqrt_pos.mpr (by nlinarith)
  have hu₁Lt : u₁ < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_pos hq₁0]
  have huLt : u₂ < u₁ := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have h2u₁Pos : 0 < 2 - u₁ ^ 2 := by nlinarith
  have hFac1 : 8 * S / (2 - u₂ ^ 2) ^ 2 < 8 * S / (2 - u₁ ^ 2) ^ 2 :=
    div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos h2u₁Pos)
      (sq_lt_sq' (by nlinarith) (by nlinarith))
  have h1u₁Pos : 0 < 1 - u₁ ^ 2 := by nlinarith
  have h1u₂Pos : 0 < 1 - u₂ ^ 2 := by nlinarith
  have hCubeLt : u₂ ^ 3 < u₁ ^ 3 := pow_lt_pow_left₀ huLt hu₂Pos.le (by norm_num)
  have hFracLt : u₂ ^ 3 / (1 - u₂ ^ 2) < u₁ ^ 3 / (1 - u₁ ^ 2) :=
    (div_lt_div_of_pos_right hCubeLt h1u₂Pos).trans
      (div_lt_div_of_pos_left (pow_pos hu₁Pos 3) h1u₁Pos (by nlinarith))
  have hFac2 : 2 + u₂ ^ 3 * (1 / 2 - p) / (1 - u₂ ^ 2) ≤
      2 + u₁ ^ 3 * (1 / 2 - p) / (1 - u₁ ^ 2) := by
    have hMul := mul_le_mul_of_nonneg_right hFracLt.le (sub_nonneg.mpr hpHalf)
    linarith [show u₁ ^ 3 * (1 / 2 - p) / (1 - u₁ ^ 2) = u₁ ^ 3 / (1 - u₁ ^ 2) * (1 / 2 - p) by
      ring, show u₂ ^ 3 * (1 / 2 - p) / (1 - u₂ ^ 2) = u₂ ^ 3 / (1 - u₂ ^ 2) * (1 / 2 - p) by ring]
  calc
    8 * S / (2 - u₂ ^ 2) ^ 2 * (2 + u₂ ^ 3 * (1 / 2 - p) / (1 - u₂ ^ 2))
        ≤ 8 * S / (2 - u₂ ^ 2) ^ 2 * (2 + u₁ ^ 3 * (1 / 2 - p) / (1 - u₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left hFac2 (by positivity)
    _ < 8 * S / (2 - u₁ ^ 2) ^ 2 * (2 + u₁ ^ 3 * (1 / 2 - p) / (1 - u₁ ^ 2)) :=
          mul_lt_mul_of_pos_right hFac1 (by positivity)

private lemma strictAntiOn_piecewiseApproxPower_q_left {S : ℝ} (hS : 0 < S) {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    StrictAntiOn (fun q ↦ piecewiseApproxPower S q p) (Set.Ioo 0 (1 / 2)) := by
  rintro q₁ ⟨hq₁0, hq₁1⟩ q₂ ⟨hq₂0, hq₂1⟩ hq
  dsimp only
  rcases le_total p (leftPeakPos q₁) with hp₁ | hp₁
  · exact piecewiseApproxPower_branch1_lt hS hp0 hq₁0 hq₂1 hq hp₁
      (hp₁.trans (strictMonoOn_leftPeakPos ⟨hq₁0, hq₁1⟩ ⟨hq₂0, hq₂1⟩ hq).le)
  · rcases le_total (leftPeakPos q₂) p with hp₂ | hp₂
    · exact piecewiseApproxPower_branch2_lt hS hpHalf hq₁0 hq₂1 hq hp₁ hp₂
    · rcases eq_or_lt_of_le hp₁ with rfl | hp₁Lt
      · exact piecewiseApproxPower_branch1_lt hS hp0 hq₁0 hq₂1 hq le_rfl hp₂
      · rcases eq_or_lt_of_le hp₂ with rfl | hp₂Lt
        · exact piecewiseApproxPower_branch2_lt hS hpHalf hq₁0 hq₂1 hq hp₁ le_rfl
        · have hpPos : 0 < p := (leftPeakPos_nonneg q₁).trans_lt hp₁Lt
          have hpLtHalf : p < 1 / 2 := hp₂Lt.trans (leftPeakPos_lt_half hq₂0 hq₂1)
          set q₀ : ℝ := Real.sqrt (p * (1 - p))
          have hProdPos : 0 < p * (1 - p) := mul_pos hpPos (by linarith)
          have hq₀Pos : 0 < q₀ := Real.sqrt_pos.mpr hProdPos
          have hq₀Sq : q₀ ^ 2 = p * (1 - p) := Real.sq_sqrt hProdPos.le
          have hDiff1 : q₀ ^ 2 - q₁ ^ 2 = (1 / 2 - leftPeakPos q₁) ^ 2 - (1 / 2 - p) ^ 2 := by
            rw [hq₀Sq, ← leftPeakPos_mul_one_sub (by nlinarith)]; ring
          have hDiff2 : q₂ ^ 2 - q₀ ^ 2 = (1 / 2 - p) ^ 2 - (1 / 2 - leftPeakPos q₂) ^ 2 := by
            rw [hq₀Sq, ← leftPeakPos_mul_one_sub (by nlinarith)]; ring
          have hq₁Sq : q₁ ^ 2 < p * (1 - p) := by
            rw [← hq₀Sq]
            linarith [hDiff1, sq_lt_sq' (by linarith)
              (by linarith : 1 / 2 - p < 1 / 2 - leftPeakPos q₁)]
          have hq₂Sq : p * (1 - p) < q₂ ^ 2 := by
            rw [← hq₀Sq]
            linarith [hDiff2, sq_lt_sq' (by linarith [leftPeakPos_le_half q₂])
              (by linarith : 1 / 2 - leftPeakPos q₂ < 1 / 2 - p)]
          have hq₁₀ : q₁ < q₀ := by
            rw [← Real.sqrt_sq hq₁0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg q₁) hq₁Sq
          have hq₀₂ : q₀ < q₂ := by
            rw [← Real.sqrt_sq hq₂0.le]; exact Real.sqrt_lt_sqrt hProdPos.le hq₂Sq
          have hPeak₀ : leftPeakPos q₀ = p := by
            rw [leftPeakPos_def, hq₀Sq, show 1 - 4 * (p * (1 - p)) = (1 - 2 * p) ^ 2 by ring,
              Real.sqrt_sq (by linarith)]
            ring
          exact (piecewiseApproxPower_branch1_lt hS hp0 hq₀Pos hq₂1 hq₀₂ hPeak₀.symm.le
            hp₂Lt.le).trans
            (piecewiseApproxPower_branch2_lt hS hpHalf hq₁0 (hq₀₂.trans hq₂1) hq₁₀ hp₁Lt.le
              hPeak₀.le)

/-- Strict antitonicity of `q ↦ piecewiseApproxPower S q p` on `(0, 1 / 2)` for `0 < S` and
every fixed `p ∈ [0, 1]`. -/
theorem strictAntiOn_piecewiseApproxPower_q {S : ℝ} (hS : 0 < S) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    StrictAntiOn (fun q ↦ piecewiseApproxPower S q p) (Set.Ioo 0 (1 / 2)) := by
  rcases le_total p (1 / 2) with hpHalf | hpHalf
  · exact strictAntiOn_piecewiseApproxPower_q_left hS hp0 hpHalf
  · intro q₁ hq₁ q₂ hq₂ hq
    dsimp only
    rw [← piecewiseApproxPower_symm S q₁ p, ← piecewiseApproxPower_symm S q₂ p]
    exact strictAntiOn_piecewiseApproxPower_q_left hS (sub_nonneg.mpr hp1) (by linarith)
      hq₁ hq₂ hq

private lemma pwLeftEndpoint_cond {S q x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx1 : x ≤ 1) :
    (leftPeakPos q - pwDeltaLeft q x = 0 ∧
      thresholdLevel S q x ≤ piecewiseApproxPower S q 0) ∨
      piecewiseApproxPower S q (leftPeakPos q - pwDeltaLeft q x) = thresholdLevel S q x := by
  rcases le_total x (criticalThreshold q) with hxCrit | hxCrit
  · refine Or.inl ⟨by rw [pwDeltaLeft_eq_leftPeakPos_of_le_critical hq0 hq1 hxCrit, sub_self], ?_⟩
    have hDenPos : 0 < pMax 1 q - pMin 1 q := sub_pos.mpr (pMin_lt_pMax zero_lt_one hq0 hq1)
    have hx' : x ≤ (pEdge 1 q - pMin 1 q) / (pMax 1 q - pMin 1 q) := hxCrit
    have hLeEdge : thresholdLevel 1 q x ≤ pEdge 1 q := by
      rw [thresholdLevel_def]; linarith [(le_div_iff₀ hDenPos).mp hx']
    rw [piecewiseApproxPower_zero S hq0 hq1, normalizedExactPower_zero_eq_pEdge S hq0.ne',
      thresholdLevel_scale S q x, pEdge_scale S q]
    exact mul_le_mul_of_nonneg_left hLeEdge hS.le
  · exact Or.inr (piecewiseApproxPower_leftEndpoint_interior S hq0 hq1 hxCrit hx1)

/-- Bathtub / superlevel optimality of the piecewise linear RIS assignment on `[0, 1 / 2]`: among
all subintervals `[a, b] ⊆ [0, 1 / 2]` of span `b - a ≤ pwSpan q x`, the assigned level-set
interval maximizes the integrated RIS power `∫ p in a..b, piecewiseApproxPower S q p`. -/
theorem integral_le_pwAssignedPower_of_span_le {S q x a b : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hSpan : b - a ≤ pwSpan q x) :
    (∫ p in a..b, piecewiseApproxPower S q p) ≤ pwAssignedPower S q x := by
  have hL : 0 ≤ thresholdLevel S q x := by
    rw [thresholdLevel_scale]; exact mul_nonneg hS.le (thresholdLevel_one_pos hq0 hq1 hx0).le
  rw [← integral_piecewiseApproxPower_assigned S hq0 hq1 hx0 hx1]
  exact MeasureTheory.intervalIntegral_le_of_levelSet_unimodal
    (leftPeakPos_sub_pwDeltaLeft_nonneg q x) (sub_le_self _ (pwDeltaLeft_nonneg hq0 hq1 hx1))
    (le_add_of_nonneg_right (pwDeltaRight_nonneg q hx1))
    (leftPeakPos_add_pwDeltaRight_le_half q hx0)
    ha0 hab hb ((continuous_piecewiseApproxPower S hq0 hq1).intervalIntegrable 0 (1 / 2)) hL
    ((strictMonoOn_piecewiseApproxPower_Iic_leftPeak hS hq0 hq1).monotoneOn.mono
      Set.Icc_subset_Iic_self)
    (strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hS hq0 hq1).antitoneOn
    (pwLeftEndpoint_cond hS hq0 hq1 hx1)
    (Or.inr (piecewiseApproxPower_rightEndpoint S hq0 hq1 hx0 hx1))
    (by linarith only [pwSpan_def q x, hSpan])

/-- Universal usable-span monotonicity across normalized RIS heights in the piecewise linear
scheduler: for any `0 < q₁ < q₂ < 1 / 2` and any positive constant target power
`0 < Pstar`, the usable span `pwSpan q x` delivering `Pstar` strictly increases with `q`. -/
theorem pwSpan_lt_of_targetPower_eq {S q₁ q₂ x₁ x₂ Pstar : ℝ}
    (hS : 0 < S) (hq₁0 : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂1 : q₂ < 1 / 2)
    (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1) (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ ≤ 1)
    (hP : 0 < Pstar)
    (hEq₁ : pwAssignedPower S q₁ x₁ = Pstar) (hEq₂ : pwAssignedPower S q₂ x₂ = Pstar) :
    pwSpan q₁ x₁ < pwSpan q₂ x₂ := by
  by_contra hNot
  have hSpanLe : pwSpan q₂ x₂ ≤ pwSpan q₁ x₁ := le_of_not_gt hNot
  have hq₁1 : q₁ < 1 / 2 := hq₁₂.trans hq₂1
  have hq₂0 : 0 < q₂ := hq₁0.trans hq₁₂
  set a₁ := leftPeakPos q₁ - pwDeltaLeft q₁ x₁; set b₁ := leftPeakPos q₁ + pwDeltaRight q₁ x₁
  set a₂ := leftPeakPos q₂ - pwDeltaLeft q₂ x₂; set b₂ := leftPeakPos q₂ + pwDeltaRight q₂ x₂
  have hx₂Lt : x₂ < 1 := lt_of_le_of_ne hx₂1 fun hOne ↦ by
    linarith only [hOne ▸ pwAssignedPower_at_one S q₂, hEq₂, hP]
  have hRightPos : 0 < pwDeltaRight q₂ x₂ := by
    rw [pwDeltaRight_def]; exact mul_pos (sub_pos.mpr hx₂Lt)
      (sub_pos.mpr (leftPeakPos_lt_half hq₂0 hq₂1))
  have ha₂b₂ : a₂ < b₂ := by
    dsimp [a₂, b₂]; linarith only [pwDeltaLeft_nonneg hq₂0 hq₂1 hx₂1, hRightPos]
  have ha₂0 : 0 ≤ a₂ := leftPeakPos_sub_pwDeltaLeft_nonneg q₂ x₂
  have hb₂Half : b₂ ≤ 1 / 2 := leftPeakPos_add_pwDeltaRight_le_half q₂ hx₂0
  have hL : 0 ≤ thresholdLevel S q₁ x₁ := by
    rw [thresholdLevel_scale]; exact mul_nonneg hS.le (thresholdLevel_one_pos hq₁0 hq₁1 hx₁0).le
  have hLt : (∫ p in a₂..b₂, piecewiseApproxPower S q₂ p) <
      ∫ p in a₁..b₁, piecewiseApproxPower S q₁ p :=
    MeasureTheory.intervalIntegral_lt_of_levelSet_unimodal
      (leftPeakPos_sub_pwDeltaLeft_nonneg q₁ x₁) (sub_le_self _ (pwDeltaLeft_nonneg hq₁0 hq₁1 hx₁1))
      (le_add_of_nonneg_right (pwDeltaRight_nonneg q₁ hx₁1))
      (leftPeakPos_add_pwDeltaRight_le_half q₁ hx₁0) ha₂0 ha₂b₂ hb₂Half
      ((continuous_piecewiseApproxPower S hq₁0 hq₁1).intervalIntegrable 0 (1 / 2))
      ((continuous_piecewiseApproxPower S hq₂0 hq₂1).intervalIntegrable a₂ b₂) hL
      ((strictMonoOn_piecewiseApproxPower_Iic_leftPeak hS hq₁0 hq₁1).monotoneOn.mono
        Set.Icc_subset_Iic_self)
      (strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hS hq₁0 hq₁1).antitoneOn
      (pwLeftEndpoint_cond hS hq₁0 hq₁1 hx₁1)
      (Or.inr (piecewiseApproxPower_rightEndpoint S hq₁0 hq₁1 hx₁0 hx₁1))
      (fun p hp ↦ strictAntiOn_piecewiseApproxPower_q hS (ha₂0.trans hp.1)
        (hp.2.trans (hb₂Half.trans (by norm_num))) ⟨hq₁0, hq₁1⟩ ⟨hq₂0, hq₂1⟩ hq₁₂)
      (by dsimp [a₁, b₁, a₂, b₂]; linarith only [pwSpan_def q₁ x₁, pwSpan_def q₂ x₂, hSpanLe])
  rw [integral_piecewiseApproxPower_assigned S hq₁0 hq₁1 hx₁0 hx₁1,
    integral_piecewiseApproxPower_assigned S hq₂0 hq₂1 hx₂0 hx₂1, hEq₁, hEq₂] at hLt
  exact lt_irrefl Pstar hLt

/-- Strict monotonicity of the boundary-clamped span formula
`q ↦ (1 - x) / 2 + x * leftPeakPos q` on `(0, 1 / 2)` for `0 < x`. -/
theorem strictMonoOn_pwSpan_clamped_formula {x : ℝ} (hx0 : 0 < x) :
    StrictMonoOn (fun q ↦ (1 - x) / 2 + x * leftPeakPos q) (Set.Ioo 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hq; dsimp only
  linarith [mul_lt_mul_of_pos_left (strictMonoOn_leftPeakPos hq₁ hq₂ hq) hx0]

/-- Closed form `pwSpan q x = (1 - x) / 2 + x * leftPeakPos q` in the transmitter-boundary-clamped
regime `0 < q < 1 / 2` and `x ≤ criticalThreshold q`. -/
theorem pwSpan_eq_clamped_of_le_critical {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx : x ≤ criticalThreshold q) :
    pwSpan q x = (1 - x) / 2 + x * leftPeakPos q := by
  rw [pwSpan_def, pwDeltaLeft_eq_leftPeakPos_of_le_critical hq0 hq1 hx, pwDeltaRight_def]; ring

/-! ### 3. Erratum Counterexample, Numerical Benchmarks, and Non-Vacuity Witnesses -/

private lemma benchmark_lt_criticalThreshold : (85 / 100 : ℝ) < criticalThreshold (1 / 25) := by
  rw [criticalThreshold_def, normalizedThreshold_def, pEdge_def, pMin_def, pMax_def]; norm_num

/-- Counterexample witnessing the transmitter-boundary-clamping omission at the compiled operating
point `q = 0.04 = 1 / 25`, `x = 85 / 100`, `S = 1`: because `85 / 100 < criticalThreshold (1 / 25)`,
both `normalizedExactPower 1 (1 / 25) p` and `piecewiseApproxPower 1 (1 / 25) p` strictly exceed
`thresholdLevel 1 (1 / 25) (85 / 100)` across the entire left interval `[0, leftPeakPos (1 / 25)]`,
so no unclamped interior left level-set point exists. -/
theorem section5_errata_boundary_clamping_counterexample :
    ∀ p ∈ Set.Icc 0 (leftPeakPos (1 / 25)),
      thresholdLevel 1 (1 / 25) (85 / 100) < normalizedExactPower 1 (1 / 25) p ∧
        thresholdLevel 1 (1 / 25) (85 / 100) < piecewiseApproxPower 1 (1 / 25) p := by
  intro p hp
  refine ⟨?_, (piecewiseApproxPower_leftEndpoint_clamped zero_lt_one (by norm_num)
    (by norm_num : (1 / 25 : ℝ) < 1 / 2) benchmark_lt_criticalThreshold).2 p hp⟩
  have hThresh : thresholdLevel 1 (1 / 25) (85 / 100) < normalizedExactPower 1 (1 / 25) 0 := by
    rw [normalizedExactPower_zero 1 (by norm_num), thresholdLevel_def, pMin_def, pMax_def]
    norm_num
  exact lt_of_lt_of_le hThresh ((strictMonoOn_normalizedExactPower_Iic_leftPeak
    zero_lt_one (by norm_num) (by norm_num)).monotoneOn (leftPeakPos_nonneg (1 / 25)) hp.2 hp.1)

/-- Numerical benchmark verification at the compiled operating point `q = 0.04 = 1 / 25` (`z = 1` m,
`r = 25` m) and `x = 85 / 100`, certifying the clamped usable corridor spans
`pwSpan (1 / 25) (85 / 100) ≈ 0.076362` and `exactSpan (1 / 25) (85 / 100) ≈ 0.018495`. -/
theorem section5_benchmark_q_one_div_25 :
    (76362 / 1000000 < pwSpan (1 / 25) (85 / 100) ∧
      pwSpan (1 / 25) (85 / 100) < 76363 / 1000000) ∧
    (18494 / 1000000 < exactSpan (1 / 25) (85 / 100) ∧
      exactSpan (1 / 25) (85 / 100) < 18495 / 1000000) := by
  have hx : (85 / 100 : ℝ) ≤ criticalThreshold (1 / 25) := benchmark_lt_criticalThreshold.le
  refine ⟨?_, ?_⟩
  · have hPwEq : pwSpan (1 / 25) (85 / 100) = 1 / 2 - 17 * Real.sqrt 621 / 1000 := by
      rw [pwSpan_eq_clamped_of_le_critical (by norm_num) (by norm_num : (1 / 25 : ℝ) < 1 / 2) hx,
        leftPeakPos_def, show (1 - 4 * (1 / 25 : ℝ) ^ 2) = 621 / 25 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]; ring
    have hLow : (423637 / 17000 : ℝ) < Real.sqrt 621 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hHigh : Real.sqrt 621 < (423638 / 17000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hPwEq]; constructor <;> linarith
  · have hExEq : exactSpan (1 / 25) (85 / 100) =
        1 / 2 - Real.sqrt (621 / 2500 - Real.sqrt (1156923 / 4222435625)) := by
      rw [exactSpan_def,
        exactLeftOffset_eq_leftPeakPos_of_le_critical (by norm_num)
          (by norm_num : (1 / 25 : ℝ) < 1 / 2) (by norm_num) hx,
        exactRightOffset_def,
        show 1 / thresholdLevel 1 (1 / 25) (85 / 100) - (1 / 25 : ℝ) ^ 2 =
          1156923 / 4222435625 by rw [thresholdLevel_def, pMin_def, pMax_def]; norm_num,
        show (1 / 4 - (1 / 25 : ℝ) ^ 2) = 621 / 2500 by norm_num]; ring
    have hInLow : (16552771 / 1000000000 : ℝ) < Real.sqrt (1156923 / 4222435625) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hInHigh : Real.sqrt (1156923 / 4222435625) < (16552772 / 1000000000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hOutLow : (481505 / 1000000 : ℝ) <
        Real.sqrt (621 / 2500 - Real.sqrt (1156923 / 4222435625)) :=
      Real.lt_sqrt_of_sq_lt (by linarith [show (481505 / 1000000 : ℝ) ^ 2 <
        621 / 2500 - 16552772 / 1000000000 by norm_num])
    have hOutHigh : Real.sqrt (621 / 2500 - Real.sqrt (1156923 / 4222435625)) <
        (481506 / 1000000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [show 621 / 2500 - 16552771 / 1000000000 < (481506 / 1000000 : ℝ) ^ 2 by norm_num]
    rw [hExEq]; constructor <;> linarith

/-- Unconditional non-degenerate scheduler witness at `S = 1`, `q = 1 / 25`, `x = 85 / 100`,
verifying strict positivity and admissibility of the target constant power in both the piecewise
linear and exact analytical schedulers and instantiating `existsUnique_xStar_for_targetPower` and
`existsUnique_xStar_exact_for_targetPower`. -/
theorem section5_scheduler_nonvacuity_witness :
    0 < pwAssignedPower 1 (1 / 25) (85 / 100) ∧
      pwAssignedPower 1 (1 / 25) (85 / 100) ≤ pwAssignedPower 1 (1 / 25) 0 ∧
      0 < exactAssignedPower 1 (1 / 25) (85 / 100) ∧
      exactAssignedPower 1 (1 / 25) (85 / 100) ≤ exactAssignedPower 1 (1 / 25) 0 ∧
      (∃! xStar ∈ Set.Icc (0 : ℝ) 1,
        pwAssignedPower 1 (1 / 25) xStar = pwAssignedPower 1 (1 / 25) (85 / 100)) ∧
      (∃! xStar ∈ Set.Icc (0 : ℝ) 1,
        exactAssignedPower 1 (1 / 25) xStar = exactAssignedPower 1 (1 / 25) (85 / 100)) := by
  have hPw := strictAntiOn_pwAssignedPower zero_lt_one (by norm_num) (by norm_num : (1/25:ℝ) < 1/2)
  have hEx := strictAntiOn_exactAssignedPower zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 25) (by norm_num : (1 / 25 : ℝ) < 1 / 2)
  have hPwPos : 0 < pwAssignedPower 1 (1 / 25) (85 / 100) := by
    rw [← pwAssignedPower_at_one 1 (1 / 25)]; exact hPw (by norm_num) (by norm_num) (by norm_num)
  have hPwLe := hPw.antitoneOn (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 85 / 100)
  have hExPos : 0 < exactAssignedPower 1 (1 / 25) (85 / 100) := by
    rw [← exactAssignedPower_at_one 1 (by norm_num : (0 : ℝ) < 1 / 25)
      (by norm_num : (1 / 25 : ℝ) < 1 / 2)]
    exact hEx (by norm_num) (by norm_num) (by norm_num)
  have hExLe := hEx.antitoneOn (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 85 / 100)
  exact ⟨hPwPos, hPwLe, hExPos, hExLe,
    existsUnique_xStar_for_targetPower zero_lt_one (by norm_num)
      (by norm_num : (1 / 25 : ℝ) < 1 / 2) hPwPos.le hPwLe,
    existsUnique_xStar_exact_for_targetPower zero_lt_one (by norm_num)
      (by norm_num : (1 / 25 : ℝ) < 1 / 2) hExPos.le hExLe⟩

/-- Unconditional two-height constant-power joint-hypothesis witness instantiating
`exactSpan_lt_of_targetPower_eq` and `pwSpan_lt_of_targetPower_eq` at `S = 1`, `q₁ = 1 / 25`,
`q₂ = 1 / 20`, and `x₂ = 85 / 100`. -/
theorem section5_span_monotonicity_witness :
    (∃ x₁ ∈ Set.Icc (0 : ℝ) 1,
      exactAssignedPower 1 (1 / 25) x₁ = exactAssignedPower 1 (1 / 20) (85 / 100) ∧
      exactSpan (1 / 25) x₁ < exactSpan (1 / 20) (85 / 100)) ∧
    (∃ x₁ ∈ Set.Icc (0 : ℝ) 1,
      pwAssignedPower 1 (1 / 25) x₁ = pwAssignedPower 1 (1 / 20) (85 / 100) ∧
      pwSpan (1 / 25) x₁ < pwSpan (1 / 20) (85 / 100)) := by
  have hCrit25 : (0 : ℝ) ≤ criticalThreshold (1 / 25) := by
    rw [criticalThreshold_def, normalizedThreshold_def, pEdge_def, pMin_def, pMax_def]
    norm_num
  refine ⟨?_, ?_⟩
  · have hExAtZero :
        exactAssignedPower 1 (1 / 25) 0 =
          ∫ p in (0 : ℝ)..(1 / 2), normalizedExactPower 1 (1 / 25) p := by
      have hL : leftPeakPos (1 / 25) - exactLeftOffset (1 / 25) 0 = 0 := by
        rw [exactLeftOffset_eq_leftPeakPos_of_le_critical (by norm_num)
          (by norm_num : (1 / 25 : ℝ) < 1 / 2) le_rfl hCrit25, sub_self]
      have hR : leftPeakPos (1 / 25) + exactRightOffset (1 / 25) 0 = 1 / 2 := by
        rw [exactRightOffset_def]
        have hT : 1 / thresholdLevel 1 (1 / 25) 0 - (1 / 25 : ℝ) ^ 2 =
            (1 / 4 - (1 / 25 : ℝ) ^ 2) ^ 2 := by
          rw [thresholdLevel_def, pMin_def]
          norm_num
        rw [hT, Real.sqrt_sq (by norm_num), sub_self, Real.sqrt_zero]
        ring
      rw [exactAssignedPower_def, hL, hR]
    set aEx := leftPeakPos (1 / 20) - exactLeftOffset (1 / 20) (85 / 100)
    set bEx := leftPeakPos (1 / 20) + exactRightOffset (1 / 20) (85 / 100)
    obtain ⟨haEx0, haExLePeak, _, hbExHalf⟩ := exactAssignedInterval_bounds
      (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 85 / 100) (by norm_num : (85 / 100 : ℝ) ≤ 1)
    have haExLt : aEx < bEx := by
      dsimp only [aEx, bEx]
      linarith only [haExLePeak,
        exactRightOffset_pos (by norm_num : (0 : ℝ) < 1 / 20)
          (by norm_num : (1 / 20 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 85 / 100) (by norm_num : (85 / 100 : ℝ) < 1)]
    have hExNonneg : ∀ p : ℝ, 0 ≤ normalizedExactPower 1 (1 / 20) p := fun p ↦ by
      rw [normalizedExactPower_eq]
      positivity
    have hPExPos : 0 < exactAssignedPower 1 (1 / 20) (85 / 100) := by
      rw [exactAssignedPower_def]
      exact intervalIntegral.integral_pos haExLt
        (continuous_normalizedExactPower 1 (by norm_num)).continuousOn
        (fun p _ ↦ hExNonneg p)
        ⟨aEx, ⟨le_rfl, haExLt.le⟩, by
          rw [normalizedExactPower_eq]
          exact div_pos zero_lt_one (normalizedExactPower_denom_pos (by norm_num) aEx)⟩
    have hExMono :
        exactAssignedPower 1 (1 / 20) (85 / 100) ≤
          ∫ p in (0 : ℝ)..(1 / 2), normalizedExactPower 1 (1 / 20) p := by
      rw [exactAssignedPower_def]
      exact intervalIntegral.integral_mono_interval haEx0 haExLt.le hbExHalf
        (Filter.Eventually.of_forall hExNonneg)
        ((continuous_normalizedExactPower 1 (by norm_num)).intervalIntegrable 0 (1 / 2))
    have hExGapPos :
        0 < ∫ p in (0 : ℝ)..(1 / 2),
          (normalizedExactPower 1 (1 / 25) p - normalizedExactPower 1 (1 / 20) p) := by
      refine intervalIntegral.integral_pos (by norm_num)
        ((continuous_normalizedExactPower 1 (by norm_num)).sub
          (continuous_normalizedExactPower 1 (by norm_num))).continuousOn
        (fun p _ ↦ sub_nonneg.mpr
          (normalizedExactPower_strictAntiOn_q zero_lt_one p
            (by norm_num : (0 : ℝ) < 1 / 25) (by norm_num : (0 : ℝ) < 1 / 20)
            (by norm_num)).le)
        ⟨0, ⟨le_rfl, by norm_num⟩, sub_pos.mpr
          (normalizedExactPower_strictAntiOn_q zero_lt_one 0
            (by norm_num : (0 : ℝ) < 1 / 25) (by norm_num : (0 : ℝ) < 1 / 20)
            (by norm_num))⟩
    have hExIntLt :
        (∫ p in (0 : ℝ)..(1 / 2), normalizedExactPower 1 (1 / 20) p) <
          ∫ p in (0 : ℝ)..(1 / 2), normalizedExactPower 1 (1 / 25) p := by
      rw [intervalIntegral.integral_sub
        ((continuous_normalizedExactPower 1 (by norm_num)).intervalIntegrable 0 (1 / 2))
        ((continuous_normalizedExactPower 1 (by norm_num)).intervalIntegrable 0 (1 / 2))]
        at hExGapPos
      linarith
    have hPExLe : exactAssignedPower 1 (1 / 20) (85 / 100) ≤ exactAssignedPower 1 (1 / 25) 0 := by
      linarith
    obtain ⟨x₁, ⟨hx₁, hEq₁⟩, _⟩ :=
      existsUnique_xStar_exact_for_targetPower zero_lt_one (by norm_num)
        (by norm_num : (1 / 25 : ℝ) < 1 / 2) hPExPos.le hPExLe
    exact ⟨x₁, hx₁, hEq₁, exactSpan_lt_of_targetPower_eq zero_lt_one (by norm_num) (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) hx₁.1 hx₁.2 (by norm_num) (by norm_num)
      hPExPos hEq₁ rfl⟩
  · have hPwAtZero :
        pwAssignedPower 1 (1 / 25) 0 =
          ∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower 1 (1 / 25) p := by
      have hL : leftPeakPos (1 / 25) - pwDeltaLeft (1 / 25) 0 = 0 := by
        rw [pwDeltaLeft_eq_leftPeakPos_of_le_critical (by norm_num)
          (by norm_num : (1 / 25 : ℝ) < 1 / 2) hCrit25, sub_self]
      have hR : leftPeakPos (1 / 25) + pwDeltaRight (1 / 25) 0 = 1 / 2 := by
        rw [pwDeltaRight_def]
        ring
      rw [← integral_piecewiseApproxPower_assigned 1 (by norm_num)
        (by norm_num : (1 / 25 : ℝ) < 1 / 2) le_rfl (by norm_num), hL, hR]
    set aPw := leftPeakPos (1 / 20) - pwDeltaLeft (1 / 20) (85 / 100)
    set bPw := leftPeakPos (1 / 20) + pwDeltaRight (1 / 20) (85 / 100)
    have haPw0 : 0 ≤ aPw := leftPeakPos_sub_pwDeltaLeft_nonneg _ _
    have hbPwHalf : bPw ≤ 1 / 2 := leftPeakPos_add_pwDeltaRight_le_half _ (by norm_num)
    have haPwLt : aPw < bPw := by
      have hRPos : 0 < pwDeltaRight (1 / 20) (85 / 100) := by
        rw [pwDeltaRight_def]
        exact mul_pos (by norm_num)
          (sub_pos.mpr (leftPeakPos_lt_half (by norm_num) (by norm_num : (1 / 20 : ℝ) < 1 / 2)))
      dsimp [aPw, bPw]
      linarith only [pwDeltaLeft_nonneg (by norm_num : (0 : ℝ) < 1 / 20)
        (by norm_num : (1 / 20 : ℝ) < 1 / 2) (by norm_num : (85 / 100 : ℝ) ≤ 1), hRPos]
    have hPwPosOn : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < piecewiseApproxPower 1 (1 / 20) p := by
      intro p hp
      rcases le_total p (leftPeakPos (1 / 20)) with hpL | hpL
      · have hZeroPos : 0 < piecewiseApproxPower 1 (1 / 20) 0 := by
          rw [piecewiseApproxPower_zero 1 (by norm_num) (by norm_num),
            normalizedExactPower_zero 1 (by norm_num)]
          norm_num
        exact hZeroPos.trans_le
          ((strictMonoOn_piecewiseApproxPower_Iic_leftPeak zero_lt_one
            (by norm_num) (by norm_num)).monotoneOn (leftPeakPos_nonneg (1 / 20)) hpL hp.1)
      · have hMidPos : 0 < piecewiseApproxPower 1 (1 / 20) (1 / 2) := by
          rw [piecewiseApproxPower_midpoint 1 (by norm_num) (by norm_num),
            normalizedExactPower_midpoint]
          norm_num
        exact hMidPos.trans_le
          ((strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half zero_lt_one
            (by norm_num) (by norm_num)).antitoneOn ⟨hpL, hp.2⟩
            ⟨(leftPeakPos_lt_half (by norm_num) (by norm_num)).le, le_rfl⟩ hp.2)
    have hPPwPos : 0 < pwAssignedPower 1 (1 / 20) (85 / 100) := by
      rw [← integral_piecewiseApproxPower_assigned 1 (by norm_num)
        (by norm_num : (1 / 20 : ℝ) < 1 / 2) (by norm_num) (by norm_num)]
      exact intervalIntegral.integral_pos haPwLt
        (continuous_piecewiseApproxPower 1 (by norm_num) (by norm_num)).continuousOn
        (fun p hp ↦ (hPwPosOn p ⟨haPw0.trans hp.1.le, hp.2.trans hbPwHalf⟩).le)
        ⟨aPw, ⟨le_rfl, haPwLt.le⟩, hPwPosOn aPw ⟨haPw0, haPwLt.le.trans hbPwHalf⟩⟩
    have hPwMono :
        pwAssignedPower 1 (1 / 20) (85 / 100) ≤
          ∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower 1 (1 / 25) p := by
      rw [← integral_piecewiseApproxPower_assigned 1 (by norm_num)
        (by norm_num : (1 / 20 : ℝ) < 1 / 2) (by norm_num) (by norm_num)]
      have hSub :
          (∫ p in aPw..bPw, piecewiseApproxPower 1 (1 / 20) p) ≤
            ∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower 1 (1 / 20) p := by
        refine intervalIntegral.integral_mono_interval haPw0 haPwLt.le hbPwHalf
          ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun p hp ↦ (hPwPosOn p ⟨hp.1.le, hp.2⟩).le))
          ((continuous_piecewiseApproxPower 1 (by norm_num) (by norm_num)).intervalIntegrable
            0 (1 / 2))
      have hGap :
          (∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower 1 (1 / 20) p) <
            ∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower 1 (1 / 25) p := by
        have hPos :
            0 < ∫ p in (0 : ℝ)..(1 / 2),
              (piecewiseApproxPower 1 (1 / 25) p - piecewiseApproxPower 1 (1 / 20) p) :=
          intervalIntegral.integral_pos (by norm_num)
            ((continuous_piecewiseApproxPower 1 (by norm_num) (by norm_num)).sub
              (continuous_piecewiseApproxPower 1 (by norm_num) (by norm_num))).continuousOn
            (fun p hp ↦ sub_nonneg.mpr
              (strictAntiOn_piecewiseApproxPower_q zero_lt_one hp.1.le (hp.2.trans (by norm_num))
                ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)).le)
            ⟨0, ⟨le_rfl, by norm_num⟩, sub_pos.mpr
              (strictAntiOn_piecewiseApproxPower_q zero_lt_one le_rfl zero_le_one
                ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))⟩
        rw [intervalIntegral.integral_sub
          ((continuous_piecewiseApproxPower 1 (by norm_num) (by norm_num)).intervalIntegrable
            0 (1 / 2))
          ((continuous_piecewiseApproxPower 1 (by norm_num) (by norm_num)).intervalIntegrable
            0 (1 / 2))] at hPos
        linarith
      dsimp only [aPw, bPw] at hSub
      linarith
    have hPPwLe : pwAssignedPower 1 (1 / 20) (85 / 100) ≤ pwAssignedPower 1 (1 / 25) 0 := by
      linarith
    obtain ⟨x₁, ⟨hx₁, hEq₁⟩, _⟩ :=
      existsUnique_xStar_for_targetPower zero_lt_one (by norm_num)
        (by norm_num : (1 / 25 : ℝ) < 1 / 2) hPPwPos.le hPPwLe
    exact ⟨x₁, hx₁, hEq₁, pwSpan_lt_of_targetPower_eq zero_lt_one (by norm_num) (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) hx₁.1 hx₁.2 (by norm_num) (by norm_num)
      hPPwPos hEq₁ rfl⟩

private lemma criticalThreshold_one_div_20 :
    (85 / 100 : ℝ) < criticalThreshold (1 / 20) := by
  rw [criticalThreshold_def, normalizedThreshold_def, pEdge_def, pMin_def, pMax_def]
  norm_num

private lemma pwAssignedPower_clamped_eq {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hx : x ≤ criticalThreshold q) :
    pwAssignedPower 1 q x =
      ((pEdge 1 q + pMax 1 q) / 2) * ((1 - Real.sqrt (1 - 4 * q ^ 2)) / 2) +
        ((pMax 1 q + thresholdLevel 1 q x) / 2) * (1 - x) *
          (Real.sqrt (1 - 4 * q ^ 2) / 2) := by
  rw [pwAssignedPower_def, pwDeltaLeft_eq_leftPeakPos_of_le_critical hq0 hq1 hx, sub_self,
    piecewiseApproxPower_zero 1 hq0 hq1, normalizedExactPower_zero_eq_pEdge 1 hq0.ne',
    pwDeltaRight_def, leftPeakPos_def]
  ring

private lemma pwAssignedPower_q20_lt_q25 :
    pwAssignedPower 1 (1 / 20) (85 / 100) < pwAssignedPower 1 (1 / 25) (85 / 100) := by
  have hs25 : Real.sqrt (1 - 4 * (1 / 25 : ℝ) ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
  have hs20 : (99 / 100 : ℝ) ≤ Real.sqrt (1 - 4 * (1 / 20 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h25 : (43 : ℝ) < pwAssignedPower 1 (1 / 25) (85 / 100) := by
    rw [pwAssignedPower_clamped_eq (by norm_num) (by norm_num : (1 / 25 : ℝ) < 1 / 2)
      benchmark_lt_criticalThreshold.le, thresholdLevel_def, pEdge_def, pMax_def, pMin_def]
    ring_nf
    linarith
  have h20 : pwAssignedPower 1 (1 / 20) (85 / 100) < (30 : ℝ) := by
    rw [pwAssignedPower_clamped_eq (by norm_num) (by norm_num : (1 / 20 : ℝ) < 1 / 2)
      criticalThreshold_one_div_20.le, thresholdLevel_def, pEdge_def, pMax_def, pMin_def]
    ring_nf
    linarith
  linarith

private lemma pwAssignedPower_q25_le_q20_zero :
    pwAssignedPower 1 (1 / 25) (85 / 100) ≤ pwAssignedPower 1 (1 / 20) 0 := by
  have hs25Low : (99 / 100 : ℝ) ≤ Real.sqrt (1 - 4 * (1 / 25 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hs20Le : Real.sqrt (1 - 4 * (1 / 20 : ℝ) ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
  have h25 : pwAssignedPower 1 (1 / 25) (85 / 100) < (47 : ℝ) := by
    rw [pwAssignedPower_clamped_eq (by norm_num) (by norm_num : (1 / 25 : ℝ) < 1 / 2)
      benchmark_lt_criticalThreshold.le, thresholdLevel_def, pEdge_def, pMax_def, pMin_def]
    ring_nf
    linarith
  have h20 : (100 : ℝ) < pwAssignedPower 1 (1 / 20) 0 := by
    rw [pwAssignedPower_clamped_eq (by norm_num) (by norm_num : (1 / 20 : ℝ) < 1 / 2)
      (by linarith [criticalThreshold_one_div_20]),
      thresholdLevel_def, pEdge_def, pMax_def, pMin_def]
    ring_nf
    linarith
  linarith

private lemma normalizedExactPower_one_nonneg (q p : ℝ) : 0 ≤ normalizedExactPower 1 q p := by
  rw [normalizedExactPower_eq]
  positivity

private lemma integral_normalizedExactPower_ge_of_Icc {q u v : ℝ}
    (hq : 0 < q) (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    (v - u) / ((v ^ 2 + q ^ 2) * ((1 - u) ^ 2 + q ^ 2)) ≤
      ∫ p in u..v, normalizedExactPower 1 q p := by
  have hMono : ∀ p ∈ Set.Icc u v,
      1 / ((v ^ 2 + q ^ 2) * ((1 - u) ^ 2 + q ^ 2)) ≤ normalizedExactPower 1 q p := by
    intro p hp
    rw [normalizedExactPower_eq]
    have h1 : p ^ 2 + q ^ 2 ≤ v ^ 2 + q ^ 2 := by nlinarith [hp.2, hu0.trans hp.1]
    have h2 : (1 - p) ^ 2 + q ^ 2 ≤ (1 - u) ^ 2 + q ^ 2 := by nlinarith [hp.1, hp.2.trans hv1]
    exact one_div_le_one_div_of_le (normalizedExactPower_denom_pos hq.ne' p)
      (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hInt := intervalIntegral.integral_mono_on huv
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    ((continuous_normalizedExactPower 1 hq.ne').intervalIntegrable u v) hMono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  linarith [show (v - u) * (1 / ((v ^ 2 + q ^ 2) * ((1 - u) ^ 2 + q ^ 2))) =
    (v - u) / ((v ^ 2 + q ^ 2) * ((1 - u) ^ 2 + q ^ 2)) by ring]

private lemma integral_normalizedExactPower_le_of_Icc {q u v : ℝ}
    (hq : 0 < q) (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    (∫ p in u..v, normalizedExactPower 1 q p) ≤
      (v - u) / ((u ^ 2 + q ^ 2) * ((1 - v) ^ 2 + q ^ 2)) := by
  have hDenPos : 0 < (u ^ 2 + q ^ 2) * ((1 - v) ^ 2 + q ^ 2) := by positivity
  have hMono : ∀ p ∈ Set.Icc u v,
      normalizedExactPower 1 q p ≤ 1 / ((u ^ 2 + q ^ 2) * ((1 - v) ^ 2 + q ^ 2)) := by
    intro p hp
    rw [normalizedExactPower_eq]
    have h1 : u ^ 2 + q ^ 2 ≤ p ^ 2 + q ^ 2 := by nlinarith [hp.1, hu0]
    have h2 : (1 - v) ^ 2 + q ^ 2 ≤ (1 - p) ^ 2 + q ^ 2 := by nlinarith [hp.2, hv1]
    exact one_div_le_one_div_of_le hDenPos (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hInt := intervalIntegral.integral_mono_on huv
    ((continuous_normalizedExactPower 1 hq.ne').intervalIntegrable u v)
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hMono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  linarith [show (v - u) * (1 / ((u ^ 2 + q ^ 2) * ((1 - v) ^ 2 + q ^ 2))) =
    (v - u) / ((u ^ 2 + q ^ 2) * ((1 - v) ^ 2 + q ^ 2)) by ring]

private lemma exactAssignedPower_q25_eq :
    exactAssignedPower 1 (1 / 25) (85 / 100) =
      ∫ p in (0 : ℝ)..(exactSpan (1 / 25) (85 / 100)), normalizedExactPower 1 (1 / 25) p := by
  have hL : exactLeftOffset (1 / 25) (85 / 100) = leftPeakPos (1 / 25) :=
    exactLeftOffset_eq_leftPeakPos_of_le_critical (by norm_num)
      (by norm_num : (1 / 25 : ℝ) < 1 / 2) (by norm_num) benchmark_lt_criticalThreshold.le
  rw [exactAssignedPower_def, exactSpan_def, hL, sub_self]

private lemma exactAssignedPower_q20_lt_q25 :
    exactAssignedPower 1 (1 / 20) (85 / 100) < exactAssignedPower 1 (1 / 25) (85 / 100) := by
  have hCont25 := continuous_normalizedExactPower 1 (by norm_num : (1 / 25 : ℝ) ≠ 0)
  have hSpan25Lo : (18 / 1000 : ℝ) ≤ exactSpan (1 / 25) (85 / 100) := by
    linarith [section5_benchmark_q_one_div_25.2.1]
  have hMono25 :
      (∫ p in (0 : ℝ)..(18 / 1000), normalizedExactPower 1 (1 / 25) p) ≤
        exactAssignedPower 1 (1 / 25) (85 / 100) := by
    rw [exactAssignedPower_q25_eq]
    exact intervalIntegral.integral_mono_interval le_rfl (by norm_num) hSpan25Lo
      (Filter.Eventually.of_forall (normalizedExactPower_one_nonneg (1 / 25)))
      (hCont25.intervalIntegrable 0 _)
  have hSplit25 :
      (∫ p in (0 : ℝ)..(6 / 1000), normalizedExactPower 1 (1 / 25) p) +
        (∫ p in (6 / 1000 : ℝ)..(18 / 1000), normalizedExactPower 1 (1 / 25) p) =
        ∫ p in (0 : ℝ)..(18 / 1000), normalizedExactPower 1 (1 / 25) p :=
    intervalIntegral.integral_add_adjacent_intervals
      (hCont25.intervalIntegrable 0 (6 / 1000))
      (hCont25.intervalIntegrable (6 / 1000) (18 / 1000))
  have h25a := integral_normalizedExactPower_ge_of_Icc (q := 1 / 25) (u := 0) (v := 6 / 1000)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h25b := integral_normalizedExactPower_ge_of_Icc (q := 1 / 25) (u := 6 / 1000)
    (v := 18 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25Sum : (99 / 10 : ℝ) <
      (6 / 1000 - 0) / (((6 / 1000 : ℝ) ^ 2 + (1 / 25) ^ 2) * ((1 - 0) ^ 2 + (1 / 25) ^ 2)) +
        (18 / 1000 - 6 / 1000) /
          (((18 / 1000 : ℝ) ^ 2 + (1 / 25) ^ 2) * ((1 - 6 / 1000) ^ 2 + (1 / 25) ^ 2)) := by
    norm_num
  have h25Lo : (99 / 10 : ℝ) < exactAssignedPower 1 (1 / 25) (85 / 100) := by linarith
  have hL20 : exactLeftOffset (1 / 20) (85 / 100) = leftPeakPos (1 / 20) :=
    exactLeftOffset_eq_leftPeakPos_of_le_critical (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) (by norm_num) criticalThreshold_one_div_20.le
  set b20 : ℝ := leftPeakPos (1 / 20) + exactRightOffset (1 / 20) (85 / 100)
  have hb20Eq : b20 =
      1 / 2 - Real.sqrt (99 / 400 - Real.sqrt (29403 / 69846800)) := by
    dsimp only [b20]
    rw [exactRightOffset_def,
      show 1 / thresholdLevel 1 (1 / 20) (85 / 100) - (1 / 20 : ℝ) ^ 2 = 29403 / 69846800 by
        rw [thresholdLevel_def, pMin_def, pMax_def]; norm_num,
      show (1 / 4 - (1 / 20 : ℝ) ^ 2) = 99 / 400 by norm_num]
    ring
  have hIn20 : Real.sqrt (29403 / 69846800) < (5231 / 250000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hOut20 : (119 / 250 : ℝ) <
      Real.sqrt (99 / 400 - Real.sqrt (29403 / 69846800)) :=
    Real.lt_sqrt_of_sq_lt
      (by linarith [show (119 / 250 : ℝ) ^ 2 = 99 / 400 - 5231 / 250000 by norm_num])
  have hb20Hi : b20 ≤ 24 / 1000 := by rw [hb20Eq]; linarith
  have hb20Nonneg : 0 ≤ b20 := by
    obtain ⟨hb0, hbL, hbR, _⟩ := exactAssignedInterval_bounds
      (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 85 / 100) (by norm_num : (85 / 100 : ℝ) ≤ 1)
    exact (hb0.trans hbL).trans hbR
  have hCont20 := continuous_normalizedExactPower 1 (by norm_num : (1 / 20 : ℝ) ≠ 0)
  have hMono20 :
      exactAssignedPower 1 (1 / 20) (85 / 100) ≤
        ∫ p in (0 : ℝ)..(24 / 1000), normalizedExactPower 1 (1 / 20) p := by
    rw [exactAssignedPower_def, hL20, sub_self]
    exact intervalIntegral.integral_mono_interval le_rfl hb20Nonneg hb20Hi
      (Filter.Eventually.of_forall (normalizedExactPower_one_nonneg (1 / 20)))
      (hCont20.intervalIntegrable 0 (24 / 1000))
  have hSplit20 :
      (∫ p in (0 : ℝ)..(12 / 1000), normalizedExactPower 1 (1 / 20) p) +
        (∫ p in (12 / 1000 : ℝ)..(24 / 1000), normalizedExactPower 1 (1 / 20) p) =
        ∫ p in (0 : ℝ)..(24 / 1000), normalizedExactPower 1 (1 / 20) p :=
    intervalIntegral.integral_add_adjacent_intervals
      (hCont20.intervalIntegrable 0 (12 / 1000))
      (hCont20.intervalIntegrable (12 / 1000) (24 / 1000))
  have h20a := integral_normalizedExactPower_le_of_Icc (q := 1 / 20) (u := 0) (v := 12 / 1000)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h20b := integral_normalizedExactPower_le_of_Icc (q := 1 / 20) (u := 12 / 1000)
    (v := 24 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20Sum :
      (12 / 1000 - 0) / (((0 : ℝ) ^ 2 + (1 / 20) ^ 2) * ((1 - 12 / 1000) ^ 2 + (1 / 20) ^ 2)) +
        (24 / 1000 - 12 / 1000) /
          (((12 / 1000 : ℝ) ^ 2 + (1 / 20) ^ 2) * ((1 - 24 / 1000) ^ 2 + (1 / 20) ^ 2)) <
        (97 / 10 : ℝ) := by
    norm_num
  linarith

private lemma exactAssignedPower_q25_le_q20_zero :
    exactAssignedPower 1 (1 / 25) (85 / 100) ≤ exactAssignedPower 1 (1 / 20) 0 := by
  have hCont25 := continuous_normalizedExactPower 1 (by norm_num : (1 / 25 : ℝ) ≠ 0)
  have hSpan25Nonneg : 0 ≤ exactSpan (1 / 25) (85 / 100) := by
    linarith [section5_benchmark_q_one_div_25.2.1]
  have hSpan25Hi : exactSpan (1 / 25) (85 / 100) ≤ 185 / 10000 := by
    linarith [section5_benchmark_q_one_div_25.2.2]
  have hMono25 :
      exactAssignedPower 1 (1 / 25) (85 / 100) ≤
        ∫ p in (0 : ℝ)..(185 / 10000), normalizedExactPower 1 (1 / 25) p := by
    rw [exactAssignedPower_q25_eq]
    exact intervalIntegral.integral_mono_interval le_rfl hSpan25Nonneg hSpan25Hi
      (Filter.Eventually.of_forall (normalizedExactPower_one_nonneg (1 / 25)))
      (hCont25.intervalIntegrable 0 (185 / 10000))
  have h25Ub := integral_normalizedExactPower_le_of_Icc (q := 1 / 25) (u := 0) (v := 185 / 10000)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h25Lt :
      (185 / 10000 - 0) /
          (((0 : ℝ) ^ 2 + (1 / 25) ^ 2) * ((1 - 185 / 10000) ^ 2 + (1 / 25) ^ 2)) <
        (12 : ℝ) := by
    norm_num
  have h25Hi : exactAssignedPower 1 (1 / 25) (85 / 100) < (12 : ℝ) := by linarith
  have hCont20 := continuous_normalizedExactPower 1 (by norm_num : (1 / 20 : ℝ) ≠ 0)
  have hL20Zero : exactLeftOffset (1 / 20) 0 = leftPeakPos (1 / 20) :=
    exactLeftOffset_eq_leftPeakPos_of_le_critical (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) le_rfl (by linarith [criticalThreshold_one_div_20])
  have hR20Zero : leftPeakPos (1 / 20) + exactRightOffset (1 / 20) 0 = 1 / 2 := by
    rw [exactRightOffset_def,
      show 1 / thresholdLevel 1 (1 / 20) 0 - (1 / 20 : ℝ) ^ 2 = (1 / 4 - (1 / 20 : ℝ) ^ 2) ^ 2 by
        rw [thresholdLevel_def, pMin_def]; norm_num,
      Real.sqrt_sq (by norm_num), sub_self, Real.sqrt_zero]
    ring
  have hEx20Zero :
      exactAssignedPower 1 (1 / 20) 0 =
        ∫ p in (0 : ℝ)..(1 / 2), normalizedExactPower 1 (1 / 20) p := by
    rw [exactAssignedPower_def, hL20Zero, sub_self, hR20Zero]
  have hMono20 :
      (∫ p in (0 : ℝ)..(50 / 1000), normalizedExactPower 1 (1 / 20) p) ≤
        exactAssignedPower 1 (1 / 20) 0 := by
    rw [hEx20Zero]
    exact intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
      (Filter.Eventually.of_forall (normalizedExactPower_one_nonneg (1 / 20)))
      (hCont20.intervalIntegrable 0 (1 / 2))
  have hSplit20 :
      (∫ p in (0 : ℝ)..(20 / 1000), normalizedExactPower 1 (1 / 20) p) +
        (∫ p in (20 / 1000 : ℝ)..(50 / 1000), normalizedExactPower 1 (1 / 20) p) =
        ∫ p in (0 : ℝ)..(50 / 1000), normalizedExactPower 1 (1 / 20) p :=
    intervalIntegral.integral_add_adjacent_intervals
      (hCont20.intervalIntegrable 0 (20 / 1000))
      (hCont20.intervalIntegrable (20 / 1000) (50 / 1000))
  have h20a := integral_normalizedExactPower_ge_of_Icc (q := 1 / 20) (u := 0) (v := 20 / 1000)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h20b := integral_normalizedExactPower_ge_of_Icc (q := 1 / 20) (u := 20 / 1000)
    (v := 50 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20Sum : (13 : ℝ) <
      (20 / 1000 - 0) / (((20 / 1000 : ℝ) ^ 2 + (1 / 20) ^ 2) * ((1 - 0) ^ 2 + (1 / 20) ^ 2)) +
        (50 / 1000 - 20 / 1000) /
          (((50 / 1000 : ℝ) ^ 2 + (1 / 20) ^ 2) * ((1 - 20 / 1000) ^ 2 + (1 / 20) ^ 2)) := by
    norm_num
  linarith

/-- Operating-point verification at `S = 1`, `q₁ = 1 / 25`, `x₁ = 85 / 100`, and `q₂ = 1 / 20` for
both the exact analytical scheduler and the piecewise linear scheduler: the target constant power
`P*` attained at `(1 / 25, 85 / 100)` is uniquely matched at `q₂ = 1 / 20` by a strictly smaller
normalized threshold `x₂ < 85 / 100` while yielding a strictly larger usable corridor span
`Δ(1 / 25, 85 / 100) < Δ(1 / 20, x₂)`. -/
theorem section5_operating_point_xStar_decrease :
    ((∃! x₂ ∈ Set.Icc (0 : ℝ) 1,
        exactAssignedPower 1 (1 / 20) x₂ = exactAssignedPower 1 (1 / 25) (85 / 100)) ∧
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
        exactAssignedPower 1 (1 / 20) x₂ = exactAssignedPower 1 (1 / 25) (85 / 100) →
          x₂ < 85 / 100 ∧ exactSpan (1 / 25) (85 / 100) < exactSpan (1 / 20) x₂) ∧
    ((∃! x₂ ∈ Set.Icc (0 : ℝ) 1,
        pwAssignedPower 1 (1 / 20) x₂ = pwAssignedPower 1 (1 / 25) (85 / 100)) ∧
      ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
        pwAssignedPower 1 (1 / 20) x₂ = pwAssignedPower 1 (1 / 25) (85 / 100) →
          x₂ < 85 / 100 ∧ pwSpan (1 / 25) (85 / 100) < pwSpan (1 / 20) x₂) := by
  obtain ⟨hPwPos, _, hExPos, _, _, _⟩ := section5_scheduler_nonvacuity_witness
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact existsUnique_xStar_exact_for_targetPower zero_lt_one (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) hExPos.le exactAssignedPower_q25_le_q20_zero
  · intro x₂ hx₂ hEq
    have hx₂Lt : x₂ < 85 / 100 := by
      by_contra hNot
      have hLe : exactAssignedPower 1 (1 / 20) x₂ ≤ exactAssignedPower 1 (1 / 20) (85 / 100) :=
        (strictAntiOn_exactAssignedPower zero_lt_one (by norm_num : (0 : ℝ) < 1 / 20)
          (by norm_num : (1 / 20 : ℝ) < 1 / 2)).antitoneOn
          (by norm_num) hx₂ (not_lt.mp hNot)
      linarith [exactAssignedPower_q20_lt_q25]
    exact ⟨hx₂Lt, exactSpan_lt_of_targetPower_eq zero_lt_one (by norm_num) (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) (by norm_num) (by norm_num) hx₂.1 hx₂.2
      hExPos rfl hEq⟩
  · exact existsUnique_xStar_for_targetPower zero_lt_one (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) hPwPos.le pwAssignedPower_q25_le_q20_zero
  · intro x₂ hx₂ hEq
    have hx₂Lt : x₂ < 85 / 100 := by
      by_contra hNot
      have hLe : pwAssignedPower 1 (1 / 20) x₂ ≤ pwAssignedPower 1 (1 / 20) (85 / 100) :=
        (strictAntiOn_pwAssignedPower zero_lt_one (by norm_num : (0 : ℝ) < 1 / 20)
          (by norm_num : (1 / 20 : ℝ) < 1 / 2)).antitoneOn
          (by norm_num) hx₂ (not_lt.mp hNot)
      linarith [pwAssignedPower_q20_lt_q25]
    exact ⟨hx₂Lt, pwSpan_lt_of_targetPower_eq zero_lt_one (by norm_num) (by norm_num)
      (by norm_num : (1 / 20 : ℝ) < 1 / 2) (by norm_num) (by norm_num) hx₂.1 hx₂.2
      hPwPos rfl hEq⟩

end Papers.arxiv_2105_07383
