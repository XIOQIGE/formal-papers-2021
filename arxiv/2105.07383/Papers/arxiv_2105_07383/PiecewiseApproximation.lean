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
public import Papers.arxiv_2105_07383.ExtremaAnalysis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Continuous

import Mathlib.Topology.Order.OrderClosed

/-!
# Piecewise Linear Approximation of Normalized RIS Power

This module formalizes the symmetric piecewise linear approximation `piecewiseApproxPower` of the
normalized single-RIS additional received power $\widehat{P}_{\mathrm{RIS}}^{Av}(q; p)$ on
$[0, 1]$ in the subcritical height regime ($0 < q < 1/2$), building on
`Papers.arxiv_2105_07383.Defs` and `Papers.arxiv_2105_07383.ExtremaAnalysis`.

## Main declarations

* **Symmetry, branch evaluations, five-node interpolation, and continuity**:
  `Papers.arxiv_2105_07383.piecewiseApproxPower_symm`,
  `Papers.arxiv_2105_07383.piecewiseApproxPower_zero_left`,
  `Papers.arxiv_2105_07383.piecewiseApproxPower_of_le_leftPeak`,
  `Papers.arxiv_2105_07383.piecewiseApproxPower_of_leftPeak_lt_le_half`,
  `Papers.arxiv_2105_07383.piecewiseApproxPower_of_half_lt_le_rightPeak`,
  `Papers.arxiv_2105_07383.piecewiseApproxPower_of_rightPeak_lt`,
  five-node exact interpolation (`piecewiseApproxPower_zero`, `piecewiseApproxPower_leftPeak`,
  `piecewiseApproxPower_midpoint`, `piecewiseApproxPower_rightPeak`, `piecewiseApproxPower_one`),
  and `Papers.arxiv_2105_07383.continuous_piecewiseApproxPower`.
* **Piecewise monotonicity and extrema**:
  `strictMonoOn_piecewiseApproxPower_Iic_leftPeak`,
  `strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half`,
  `strictMonoOn_piecewiseApproxPower_Icc_half_rightPeak`,
  `strictAntiOn_piecewiseApproxPower_Ici_rightPeak`,
  `piecewiseApproxPower_eq_leftPeak`, `piecewiseApproxPower_eq_rightPeak`,
  `piecewiseApproxPower_le_peak`, `piecewiseApproxPower_eq_peak_iff`,
  `piecewiseApproxPower_midpoint_lt_peak`, `piecewiseApproxPower_strictLocalMin_midpoint`, and
  `piecewiseApproxPower_midpoint_le_on_Icc`.
* **Pointwise approximation error bounds on $[0, 1]$**:
  `abs_normalizedExactPower_sub_piecewiseApproxPower_le_left`,
  `abs_normalizedExactPower_sub_piecewiseApproxPower_le_mid`,
  `abs_normalizedExactPower_sub_piecewiseApproxPower_le_right`,
  `abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc`,
  `abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc_of_ge`, and
  `abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc_max`.

## Source correspondence

`arXiv:2105.07383v1` (`main.tex`):
* Section III (lines 222, 236–247, 262, and 590, Eqs. `\eqref{eq:piecewise}` and
  `\eqref{eq:symmetry}`): all declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_07383

/-! ### 1. Symmetry, Branch Evaluations, Interpolation, and Continuity -/

private lemma normalizedExactPower_symm_aux (S q p : ℝ) :
    normalizedExactPower S q (1 - p) = normalizedExactPower S q p := by
  simp only [normalizedExactPower_eq]
  ring

/-- Midpoint reflection symmetry `piecewiseApproxPower S q (1 - p) = piecewiseApproxPower S q p`
for all `p : ℝ`. -/
theorem piecewiseApproxPower_symm (S q p : ℝ) :
    piecewiseApproxPower S q (1 - p) = piecewiseApproxPower S q p := by
  rw [piecewiseApproxPower_def, piecewiseApproxPower_def]
  split_ifs with h1 h2
  · have hp : p = 1 / 2 := by linarith
    rw [hp]
    norm_num
  · ring_nf
  · ring_nf
  · linarith

/-- Vanishing of `piecewiseApproxPower 0 q p` at zero received power scale `S = 0`. -/
@[simp]
theorem piecewiseApproxPower_zero_left (q p : ℝ) :
    piecewiseApproxPower 0 q p = 0 := by
  simp [piecewiseApproxPower_def, piecewiseLeftHalf_def]

private lemma branch1_at_leftPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) :
    2 * S * leftPeakPos q / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) +
      S / (q ^ 2 * (q ^ 2 + 1)) = S / q ^ 2 := by
  rw [leftPeakPos_def]
  have hsLt : Real.sqrt (1 - 4 * q ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_pos hq0]
  have h1s : 1 - Real.sqrt (1 - 4 * q ^ 2) ≠ 0 := by linarith
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h1q : 1 + q ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma branch2_at_leftPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - leftPeakPos q) /
      (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
      16 * S / (4 * q ^ 2 + 1) ^ 2 = S / q ^ 2 := by
  rw [leftPeakPos_def]
  set s : ℝ := Real.sqrt (1 - 4 * q ^ 2)
  have hsPos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
  have h4q1 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Evaluation of `piecewiseApproxPower S q p` on the first segment `p ≤ leftPeakPos q`. -/
theorem piecewiseApproxPower_of_le_leftPeak (S q : ℝ) {p : ℝ} (hp : p ≤ leftPeakPos q) :
    piecewiseApproxPower S q p =
      2 * S * p / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) +
        S / (q ^ 2 * (q ^ 2 + 1)) := by
  simp only [piecewiseApproxPower_def, piecewiseLeftHalf_def, hp, hp.trans (leftPeakPos_le_half q),
    ↓reduceIte]

/-- Evaluation of `piecewiseApproxPower S q p` on the second segment
`leftPeakPos q < p ≤ 1 / 2`. -/
theorem piecewiseApproxPower_of_leftPeak_lt_le_half (S q : ℝ) {p : ℝ}
    (hp1 : leftPeakPos q < p) (hp2 : p ≤ 1 / 2) :
    piecewiseApproxPower S q p =
      2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p) /
        (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
        16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  simp only [piecewiseApproxPower_def, piecewiseLeftHalf_def, hp2, not_le.mpr hp1, ↓reduceIte]

private lemma piecewiseApproxPower_eq_branch2_of_Icc (S : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) {p : ℝ} (hp : p ∈ Set.Icc (leftPeakPos q) (1 / 2)) :
    piecewiseApproxPower S q p =
      2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p) /
        (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
        16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  rcases eq_or_lt_of_le hp.1 with rfl | hpLt
  · rw [piecewiseApproxPower_of_le_leftPeak S q le_rfl,
      branch1_at_leftPeak S hq0, branch2_at_leftPeak S hq0 hq1]
  · exact piecewiseApproxPower_of_leftPeak_lt_le_half S q hpLt hp.2

/-- Evaluation of `piecewiseApproxPower S q p` on the third segment
`1 / 2 < p ≤ rightPeakPos q` for `0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_of_half_lt_le_rightPeak (S : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) {p : ℝ}
    (hp1 : 1 / 2 < p) (hp2 : p ≤ rightPeakPos q) :
    piecewiseApproxPower S q p =
      2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (p - 1 / 2) /
        (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
        16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  rw [← piecewiseApproxPower_symm]
  have hSub : 1 - p ∈ Set.Icc (leftPeakPos q) (1 / 2) :=
    ⟨by rw [← one_sub_rightPeakPos]; linarith, by linarith⟩
  rw [piecewiseApproxPower_eq_branch2_of_Icc S hq0 hq1 hSub]
  ring

/-- Evaluation of `piecewiseApproxPower S q p` on the fourth segment `rightPeakPos q < p`. -/
theorem piecewiseApproxPower_of_rightPeak_lt (S q : ℝ) {p : ℝ} (hp : rightPeakPos q < p) :
    piecewiseApproxPower S q p =
      2 * S * (1 - p) / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) +
        S / (q ^ 2 * (q ^ 2 + 1)) := by
  rw [← piecewiseApproxPower_symm]
  have hSub : 1 - p ≤ leftPeakPos q := by
    rw [← one_sub_rightPeakPos]
    linarith
  exact piecewiseApproxPower_of_le_leftPeak S q hSub

/-- Exact interpolation of `normalizedExactPower S q` at the transmitter endpoint `p = 0` for
`0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_zero (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q 0 = normalizedExactPower S q 0 := by
  rw [piecewiseApproxPower_of_le_leftPeak S q (leftPeakPos_pos hq0 hq1.le).le,
    normalizedExactPower_zero S hq0.ne']
  ring

/-- Exact interpolation of `normalizedExactPower S q` at the left peak `leftPeakPos q` for
`0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_leftPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q (leftPeakPos q) = normalizedExactPower S q (leftPeakPos q) := by
  rw [piecewiseApproxPower_of_le_leftPeak S q le_rfl,
    branch1_at_leftPeak S hq0, normalizedExactPower_leftPeak S hq0 hq1]

/-- Exact interpolation of `normalizedExactPower S q` at the corridor midpoint `p = 1 / 2` for
`0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_midpoint (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q (1 / 2) = normalizedExactPower S q (1 / 2) := by
  rw [piecewiseApproxPower_of_leftPeak_lt_le_half S q (leftPeakPos_lt_half hq0 hq1) le_rfl,
    normalizedExactPower_midpoint]
  ring

/-- Exact interpolation of `normalizedExactPower S q` at the right peak `rightPeakPos q` for
`0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_rightPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q (rightPeakPos q) = normalizedExactPower S q (rightPeakPos q) := by
  rw [← one_sub_leftPeakPos, piecewiseApproxPower_symm, normalizedExactPower_symm_aux]
  exact piecewiseApproxPower_leftPeak S hq0 hq1

/-- Exact interpolation of `normalizedExactPower S q` at the receiver endpoint `p = 1` for
`0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_one (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q 1 = normalizedExactPower S q 1 := by
  rw [normalizedExactPower_one S hq0.ne', ← piecewiseApproxPower_symm]
  norm_num
  rw [piecewiseApproxPower_zero S hq0 hq1, normalizedExactPower_zero S hq0.ne']

/-- Global continuity of `p ↦ piecewiseApproxPower S q p` on `ℝ` for `0 < q < 1 / 2`. -/
theorem continuous_piecewiseApproxPower (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    Continuous (fun p ↦ piecewiseApproxPower S q p) := by
  have hB1 : Continuous (fun p ↦
      2 * S * p / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) +
        S / (q ^ 2 * (q ^ 2 + 1))) := by fun_prop
  have hB2 : Continuous (fun p ↦
      2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p) /
        (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
        16 * S / (4 * q ^ 2 + 1) ^ 2) := by fun_prop
  have hLeft : Continuous (fun p ↦ piecewiseLeftHalf S q p) := by
    simp_rw [piecewiseLeftHalf_def]
    refine hB1.if_le hB2 continuous_id continuous_const fun p hp ↦ ?_
    rw [hp, branch1_at_leftPeak S hq0, branch2_at_leftPeak S hq0 hq1]
  have hRight : Continuous (fun p ↦ piecewiseLeftHalf S q (1 - p)) :=
    hLeft.comp (continuous_const.sub continuous_id)
  simp_rw [piecewiseApproxPower_def]
  refine hLeft.if_le hRight continuous_id continuous_const fun p hp ↦ ?_
  rw [hp]
  norm_num

/-! ### 2. Monotonicity and Extremum Classification -/

/-- Strict monotonicity of `piecewiseApproxPower S q` on `(-∞, leftPeakPos q]` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictMonoOn_piecewiseApproxPower_Iic_leftPeak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictMonoOn (fun p ↦ piecewiseApproxPower S q p) (Set.Iic (leftPeakPos q)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  rw [piecewiseApproxPower_of_le_leftPeak S q hp₁, piecewiseApproxPower_of_le_leftPeak S q hp₂]
  have hsLt : Real.sqrt (1 - 4 * q ^ 2) < 1 := by
    rw [Real.sqrt_lt (by nlinarith) zero_le_one]
    nlinarith [sq_pos_of_pos hq0]
  have hDenPos : 0 < (1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2)) :=
    mul_pos (by positivity) (by linarith)
  have hNum : 2 * S * p₁ < 2 * S * p₂ := mul_lt_mul_of_pos_left hp (by positivity)
  linarith [div_lt_div_of_pos_right hNum hDenPos]

/-- Strict antitonicity of `piecewiseApproxPower S q` on `[leftPeakPos q, 1 / 2]` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictAntiOn (fun p ↦ piecewiseApproxPower S q p) (Set.Icc (leftPeakPos q) (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  rw [piecewiseApproxPower_eq_branch2_of_Icc S hq0 hq1 hp₁,
    piecewiseApproxPower_eq_branch2_of_Icc S hq0 hq1 hp₂]
  have hsPos : 0 < Real.sqrt (1 - 4 * q ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hDenPos : 0 < q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2 := by positivity
  have hPolyPos : 0 < 16 * q ^ 4 - 8 * q ^ 2 + 1 := by
    have hId : 16 * q ^ 4 - 8 * q ^ 2 + 1 = (1 - 4 * q ^ 2) ^ 2 := by ring
    have h4q : 0 < 1 - 4 * q ^ 2 := by nlinarith
    rw [hId]
    exact sq_pos_of_pos h4q
  have hFacPos : 0 < 2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) := by positivity
  have hNum :
      2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p₂) <
        2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p₁) :=
    mul_lt_mul_of_pos_left (by linarith) hFacPos
  linarith [div_lt_div_of_pos_right hNum hDenPos]

/-- Strict monotonicity of `piecewiseApproxPower S q` on `[1 / 2, rightPeakPos q]` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictMonoOn_piecewiseApproxPower_Icc_half_rightPeak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictMonoOn (fun p ↦ piecewiseApproxPower S q p) (Set.Icc (1 / 2) (rightPeakPos q)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  have hs1 := piecewiseApproxPower_symm S q p₁
  have hs2 := piecewiseApproxPower_symm S q p₂
  rw [← hs1, ← hs2]
  have hAnti := strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hS hq0 hq1
  have h1 : 1 - p₁ ∈ Set.Icc (leftPeakPos q) (1 / 2) :=
    ⟨by rw [← one_sub_rightPeakPos]; linarith [hp₁.2], by linarith [hp₁.1]⟩
  have h2 : 1 - p₂ ∈ Set.Icc (leftPeakPos q) (1 / 2) :=
    ⟨by rw [← one_sub_rightPeakPos]; linarith [hp₂.2], by linarith [hp₂.1]⟩
  exact hAnti h2 h1 (by linarith)

/-- Strict antitonicity of `piecewiseApproxPower S q` on `[rightPeakPos q, +∞)` for `0 < S` and
`0 < q < 1 / 2`. -/
theorem strictAntiOn_piecewiseApproxPower_Ici_rightPeak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictAntiOn (fun p ↦ piecewiseApproxPower S q p) (Set.Ici (rightPeakPos q)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  have hs1 := piecewiseApproxPower_symm S q p₁
  have hs2 := piecewiseApproxPower_symm S q p₂
  rw [← hs1, ← hs2]
  have hMono := strictMonoOn_piecewiseApproxPower_Iic_leftPeak hS hq0 hq1
  have h1 : 1 - p₁ ∈ Set.Iic (leftPeakPos q) := by
    rw [Set.mem_Iic, ← one_sub_rightPeakPos]
    linarith [Set.mem_Ici.mp hp₁]
  have h2 : 1 - p₂ ∈ Set.Iic (leftPeakPos q) := by
    rw [Set.mem_Iic, ← one_sub_rightPeakPos]
    linarith [Set.mem_Ici.mp hp₂]
  exact hMono h2 h1 (by linarith)

/-- Peak value of `piecewiseApproxPower S q` at `leftPeakPos q` for `0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_eq_leftPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q (leftPeakPos q) = S / q ^ 2 := by
  rw [piecewiseApproxPower_leftPeak S hq0 hq1, normalizedExactPower_leftPeak S hq0 hq1]

/-- Peak value of `piecewiseApproxPower S q` at `rightPeakPos q` for `0 < q < 1 / 2`. -/
theorem piecewiseApproxPower_eq_rightPeak (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q (rightPeakPos q) = S / q ^ 2 := by
  rw [piecewiseApproxPower_rightPeak S hq0 hq1, normalizedExactPower_rightPeak S hq0 hq1]

/-- Global upper bound `piecewiseApproxPower S q p ≤ S / q ^ 2` for all `p : ℝ` in the subcritical
regime `0 < q < 1 / 2` with `0 ≤ S`. -/
theorem piecewiseApproxPower_le_peak {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq1 : q < 1 / 2) (p : ℝ) :
    piecewiseApproxPower S q p ≤ S / q ^ 2 := by
  rcases eq_or_lt_of_le hS with rfl | hSPos
  · rw [piecewiseApproxPower_zero_left]
    norm_num
  · rw [← piecewiseApproxPower_eq_leftPeak S hq0 hq1]
    rcases le_total p (1 / 2) with hpHalf | hpHalf
    · rcases le_total p (leftPeakPos q) with hpL | hpL
      · exact (strictMonoOn_piecewiseApproxPower_Iic_leftPeak hSPos hq0 hq1).monotoneOn
          hpL le_rfl hpL
      · exact (strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hSPos hq0 hq1).antitoneOn
          ⟨le_rfl, (leftPeakPos_lt_half hq0 hq1).le⟩ ⟨hpL, hpHalf⟩ hpL
    · have hSymm := piecewiseApproxPower_symm S q p
      rw [← hSymm]
      have hSubHalf : 1 - p ≤ 1 / 2 := by linarith
      rcases le_total (1 - p) (leftPeakPos q) with hpL | hpL
      · exact (strictMonoOn_piecewiseApproxPower_Iic_leftPeak hSPos hq0 hq1).monotoneOn
          hpL le_rfl hpL
      · exact (strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hSPos hq0 hq1).antitoneOn
          ⟨le_rfl, (leftPeakPos_lt_half hq0 hq1).le⟩ ⟨hpL, hSubHalf⟩ hpL

/-- Exact characterization of global maximizers of `piecewiseApproxPower S q` in the subcritical
regime `0 < q < 1 / 2` with `0 < S`. -/
theorem piecewiseApproxPower_eq_peak_iff {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) (p : ℝ) :
    piecewiseApproxPower S q p = S / q ^ 2 ↔ p = leftPeakPos q ∨ p = rightPeakPos q := by
  constructor
  · intro hEq
    rw [← piecewiseApproxPower_eq_leftPeak S hq0 hq1] at hEq
    rcases le_total p (1 / 2) with hpHalf | hpHalf
    · rcases lt_trichotomy p (leftPeakPos q) with hpL | rfl | hpL
      · have hLt := strictMonoOn_piecewiseApproxPower_Iic_leftPeak hS hq0 hq1 hpL.le le_rfl hpL
        linarith
      · exact Or.inl rfl
      · have hLt := strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hS hq0 hq1
          ⟨le_rfl, (leftPeakPos_lt_half hq0 hq1).le⟩ ⟨hpL.le, hpHalf⟩ hpL
        linarith
    · have hSymm := piecewiseApproxPower_symm S q p
      rw [← hSymm] at hEq
      have hSubHalf : 1 - p ≤ 1 / 2 := by linarith
      rcases lt_trichotomy (1 - p) (leftPeakPos q) with hpL | hpL | hpL
      · have hLt := strictMonoOn_piecewiseApproxPower_Iic_leftPeak hS hq0 hq1 hpL.le le_rfl hpL
        linarith
      · right
        rw [← one_sub_leftPeakPos, ← hpL]
        ring
      · have hLt := strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hS hq0 hq1
          ⟨le_rfl, (leftPeakPos_lt_half hq0 hq1).le⟩ ⟨hpL.le, hSubHalf⟩ hpL
        linarith
  · rintro (rfl | rfl)
    · exact piecewiseApproxPower_eq_leftPeak S hq0 hq1
    · exact piecewiseApproxPower_eq_rightPeak S hq0 hq1

/-- Strict local-minimum separation at the corridor midpoint `p = 1 / 2` in the subcritical regime
`0 < q < 1 / 2` with `0 < S`: `piecewiseApproxPower S q (1 / 2) < S / q ^ 2`. -/
theorem piecewiseApproxPower_midpoint_lt_peak {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    piecewiseApproxPower S q (1 / 2) < S / q ^ 2 := by
  rw [piecewiseApproxPower_midpoint S hq0 hq1]
  exact normalizedExactPower_midpoint_lt_peak hS hq0 hq1

/-- Strict local minimality of the corridor midpoint `p = 1 / 2` across the entire open
interior valley `(leftPeakPos q, rightPeakPos q)` in the subcritical regime `0 < q < 1 / 2`
with `0 < S`. -/
theorem piecewiseApproxPower_strictLocalMin_midpoint {S q : ℝ}
    (hS : 0 < S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Ioo (leftPeakPos q) (rightPeakPos q)) (hpNe : p ≠ 1 / 2) :
    piecewiseApproxPower S q (1 / 2) < piecewiseApproxPower S q p := by
  rcases lt_or_gt_of_ne hpNe with hpLt | hpGt
  · exact strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hS hq0 hq1
      ⟨hp.1.le, hpLt.le⟩ ⟨(leftPeakPos_lt_half hq0 hq1).le, le_rfl⟩ hpLt
  · exact strictMonoOn_piecewiseApproxPower_Icc_half_rightPeak hS hq0 hq1
      ⟨le_rfl, (half_lt_rightPeakPos hq0 hq1).le⟩ ⟨hpGt.le, hp.2.le⟩ hpGt

/-- Global minimality of the corridor midpoint `p = 1 / 2` on `[0, 1]` for
`piecewiseApproxPower S q` whenever `0 < q ≤ 1 / (2 * Real.sqrt 2)` and `0 ≤ S`. -/
theorem piecewiseApproxPower_midpoint_le_on_Icc {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq : q ≤ 1 / (2 * Real.sqrt 2))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    piecewiseApproxPower S q (1 / 2) ≤ piecewiseApproxPower S q p := by
  rcases eq_or_lt_of_le hS with rfl | hSPos
  · rw [piecewiseApproxPower_zero_left, piecewiseApproxPower_zero_left]
  · have hq1 : q < 1 / 2 := by
      have hSqrtGt : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      exact lt_of_le_of_lt hq (one_div_lt_one_div_of_lt zero_lt_two (by linarith))
    have hMidLeZero : piecewiseApproxPower S q (1 / 2) ≤ piecewiseApproxPower S q 0 := by
      rw [piecewiseApproxPower_midpoint S hq0 hq1, piecewiseApproxPower_zero S hq0 hq1]
      exact normalizedExactPower_midpoint_le_on_Icc hS hq0 hq ⟨le_rfl, zero_le_one⟩
    rcases le_total p (1 / 2) with hpHalf | hpHalf
    · rcases le_total p (leftPeakPos q) with hpL | hpL
      · have hZeroLe := (strictMonoOn_piecewiseApproxPower_Iic_leftPeak hSPos hq0 hq1).monotoneOn
          (leftPeakPos_nonneg q) hpL hp.1
        exact hMidLeZero.trans hZeroLe
      · exact (strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hSPos hq0 hq1).antitoneOn
          ⟨hpL, hpHalf⟩ ⟨(leftPeakPos_lt_half hq0 hq1).le, le_rfl⟩ hpHalf
    · have hSymm := piecewiseApproxPower_symm S q p
      rw [← hSymm]
      have hSubHalf : 1 - p ≤ 1 / 2 := by linarith
      have hSubNonneg : 0 ≤ 1 - p := by linarith [hp.2]
      rcases le_total (1 - p) (leftPeakPos q) with hpL | hpL
      · have hZeroLe := (strictMonoOn_piecewiseApproxPower_Iic_leftPeak hSPos hq0 hq1).monotoneOn
          (leftPeakPos_nonneg q) hpL hSubNonneg
        exact hMidLeZero.trans hZeroLe
      · exact (strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hSPos hq0 hq1).antitoneOn
          ⟨hpL, hSubHalf⟩ ⟨(leftPeakPos_lt_half hq0 hq1).le, le_rfl⟩ hSubHalf

/-! ### 3. Pointwise Approximation Error Bounds on `[0, 1]` -/

/-- Pointwise approximation error bound on `[0, leftPeakPos q]` in the subcritical regime
`0 < q < 1 / 2` with `0 ≤ S`:
`|normalizedExactPower S q p - piecewiseApproxPower S q p| ≤ S / (q ^ 2 + 1)`. -/
theorem abs_normalizedExactPower_sub_piecewiseApproxPower_le_left {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Icc 0 (leftPeakPos q)) :
    |normalizedExactPower S q p - piecewiseApproxPower S q p| ≤ S / (q ^ 2 + 1) := by
  rcases eq_or_lt_of_le hS with rfl | hSPos
  · rw [piecewiseApproxPower_zero_left, normalizedExactPower_eq]
    simp
  · have hExactMono :=
      (strictMonoOn_normalizedExactPower_Iic_leftPeak hSPos hq0 hq1).monotoneOn
    have hPieceMono :=
      (strictMonoOn_piecewiseApproxPower_Iic_leftPeak hSPos hq0 hq1).monotoneOn
    have h0L : (0 : ℝ) ≤ leftPeakPos q := leftPeakPos_nonneg q
    have hELow : S / (q ^ 2 * (q ^ 2 + 1)) ≤ normalizedExactPower S q p := by
      rw [← normalizedExactPower_zero S hq0.ne']
      exact hExactMono h0L hp.2 hp.1
    have hEHigh : normalizedExactPower S q p ≤ S / q ^ 2 :=
      normalizedExactPower_le_peak hS hq0 p
    have hPLow : S / (q ^ 2 * (q ^ 2 + 1)) ≤ piecewiseApproxPower S q p := by
      rw [← normalizedExactPower_zero S hq0.ne', ← piecewiseApproxPower_zero S hq0 hq1]
      exact hPieceMono h0L hp.2 hp.1
    have hPHigh : piecewiseApproxPower S q p ≤ S / q ^ 2 :=
      piecewiseApproxPower_le_peak hS hq0 hq1 p
    have hDiffEq : S / q ^ 2 - S / (q ^ 2 * (q ^ 2 + 1)) = S / (q ^ 2 + 1) := by
      have hqNe : q ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
      have h1q : q ^ 2 + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [abs_le]
    constructor <;> linarith

private lemma abs_normalizedExactPower_sub_piecewiseApproxPower_le_mid_left {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Icc (leftPeakPos q) (1 / 2)) :
    |normalizedExactPower S q p - piecewiseApproxPower S q p| ≤
      S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  rcases eq_or_lt_of_le hS with rfl | hSPos
  · rw [piecewiseApproxPower_zero_left, normalizedExactPower_eq]
    simp
  · have hExactAnti :=
      (strictAntiOn_normalizedExactPower_Icc_leftPeak_half hSPos hq0 hq1).antitoneOn
    have hPieceAnti :=
      (strictAntiOn_piecewiseApproxPower_Icc_leftPeak_half hSPos hq0 hq1).antitoneOn
    have hLHalf : leftPeakPos q ≤ 1 / 2 := (leftPeakPos_lt_half hq0 hq1).le
    have hEHigh := normalizedExactPower_le_peak hS hq0 p
    have hPHigh := piecewiseApproxPower_le_peak hS hq0 hq1 p
    have hELow : 16 * S / (4 * q ^ 2 + 1) ^ 2 ≤ normalizedExactPower S q p := by
      rw [← normalizedExactPower_midpoint]
      exact hExactAnti hp ⟨hLHalf, le_rfl⟩ hp.2
    have hPLow : 16 * S / (4 * q ^ 2 + 1) ^ 2 ≤ piecewiseApproxPower S q p := by
      rw [← normalizedExactPower_midpoint, ← piecewiseApproxPower_midpoint S hq0 hq1]
      exact hPieceAnti hp ⟨hLHalf, le_rfl⟩ hp.2
    rw [abs_le]
    constructor <;> linarith

/-- Pointwise approximation error bound on `[leftPeakPos q, rightPeakPos q]` in the subcritical
regime `0 < q < 1 / 2` with `0 ≤ S`. -/
theorem abs_normalizedExactPower_sub_piecewiseApproxPower_le_mid {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Icc (leftPeakPos q) (rightPeakPos q)) :
    |normalizedExactPower S q p - piecewiseApproxPower S q p| ≤
      S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  rcases le_total p (1 / 2) with hpHalf | hpHalf
  · exact abs_normalizedExactPower_sub_piecewiseApproxPower_le_mid_left hS hq0 hq1 ⟨hp.1, hpHalf⟩
  · rw [← normalizedExactPower_symm_aux S q p, ← piecewiseApproxPower_symm S q p]
    exact abs_normalizedExactPower_sub_piecewiseApproxPower_le_mid_left hS hq0 hq1
      ⟨by rw [← one_sub_rightPeakPos]; linarith [hp.2], by linarith⟩

/-- Pointwise approximation error bound on `[rightPeakPos q, 1]` in the subcritical regime
`0 < q < 1 / 2` with `0 ≤ S`:
`|normalizedExactPower S q p - piecewiseApproxPower S q p| ≤ S / (q ^ 2 + 1)`. -/
theorem abs_normalizedExactPower_sub_piecewiseApproxPower_le_right {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Icc (rightPeakPos q) 1) :
    |normalizedExactPower S q p - piecewiseApproxPower S q p| ≤ S / (q ^ 2 + 1) := by
  rw [← normalizedExactPower_symm_aux S q p, ← piecewiseApproxPower_symm S q p]
  have hSub : 1 - p ∈ Set.Icc 0 (leftPeakPos q) :=
    ⟨by linarith [hp.2], by rw [← one_sub_rightPeakPos]; linarith [hp.1]⟩
  exact abs_normalizedExactPower_sub_piecewiseApproxPower_le_left hS hq0 hq1 hSub

/-- Global pointwise approximation error bound on `[0, 1]` for `0 < q ≤ 1 / (2 * Real.sqrt 2)` and
`0 ≤ S`. -/
theorem abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq : q ≤ 1 / (2 * Real.sqrt 2))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    |normalizedExactPower S q p - piecewiseApproxPower S q p| ≤
      S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2 := by
  have hq1 : q < 1 / 2 := by
    have hSqrtGt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact lt_of_le_of_lt hq (one_div_lt_one_div_of_lt zero_lt_two (by linarith))
  have hELow : 16 * S / (4 * q ^ 2 + 1) ^ 2 ≤ normalizedExactPower S q p := by
    rw [← normalizedExactPower_midpoint]
    exact normalizedExactPower_midpoint_le_on_Icc hS hq0 hq hp
  have hEHigh : normalizedExactPower S q p ≤ S / q ^ 2 :=
    normalizedExactPower_le_peak hS hq0 p
  have hPLow : 16 * S / (4 * q ^ 2 + 1) ^ 2 ≤ piecewiseApproxPower S q p := by
    rw [← normalizedExactPower_midpoint, ← piecewiseApproxPower_midpoint S hq0 hq1]
    exact piecewiseApproxPower_midpoint_le_on_Icc hS hq0 hq hp
  have hPHigh : piecewiseApproxPower S q p ≤ S / q ^ 2 :=
    piecewiseApproxPower_le_peak hS hq0 hq1 p
  rw [abs_le]
  constructor <;> linarith

/-- Global pointwise approximation error bound on `[0, 1]` in the upper subcritical band
`1 / (2 * Real.sqrt 2) ≤ q < 1 / 2` with `0 ≤ S`. -/
theorem abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc_of_ge {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 1 / (2 * Real.sqrt 2) ≤ q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    |normalizedExactPower S q p - piecewiseApproxPower S q p| ≤ S / (q ^ 2 + 1) := by
  have hqPos : 0 < q := lt_of_lt_of_le (by positivity) hq0
  rcases le_total p (leftPeakPos q) with hpL | hpL
  · exact abs_normalizedExactPower_sub_piecewiseApproxPower_le_left hS hqPos hq1 ⟨hp.1, hpL⟩
  · rcases le_total p (rightPeakPos q) with hpR | hpR
    · have hMid := abs_normalizedExactPower_sub_piecewiseApproxPower_le_mid hS hqPos hq1 ⟨hpL, hpR⟩
      have hMul : 1 ≤ 2 * Real.sqrt 2 * q :=
        (div_le_iff₀' (by positivity : 0 < 2 * Real.sqrt 2)).mp hq0
      have hSq : 1 ^ 2 ≤ (2 * Real.sqrt 2 * q) ^ 2 := pow_le_pow_left₀ zero_le_one hMul 2
      have hSqrtSq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h8q : 1 ≤ 8 * q ^ 2 := by nlinarith
      have h1 : q ^ 2 ≠ 0 := (sq_pos_of_pos hqPos).ne'
      have h2 : q ^ 2 + 1 ≠ 0 := by positivity
      have h3 : (4 * q ^ 2 + 1) ^ 2 ≠ 0 := by positivity
      have hDiff :
          S / (q ^ 2 + 1) - (S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2) =
            S * (8 * q ^ 2 - 1) / (q ^ 2 * (q ^ 2 + 1) * (4 * q ^ 2 + 1) ^ 2) := by
        field_simp
        ring
      have hNonneg : 0 ≤ S * (8 * q ^ 2 - 1) / (q ^ 2 * (q ^ 2 + 1) * (4 * q ^ 2 + 1) ^ 2) :=
        div_nonneg (mul_nonneg hS (by linarith)) (by positivity)
      linarith
    · exact abs_normalizedExactPower_sub_piecewiseApproxPower_le_right hS hqPos hq1 ⟨hpR, hp.2⟩

/-- Uniform pointwise approximation error bound on `[0, 1]` across the entire subcritical regime
`0 < q < 1 / 2` with `0 ≤ S`. -/
theorem abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc_max {S q : ℝ}
    (hS : 0 ≤ S) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    |normalizedExactPower S q p - piecewiseApproxPower S q p| ≤
      max (S / (q ^ 2 + 1)) (S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2) := by
  rcases le_total q (1 / (2 * Real.sqrt 2)) with hq | hq
  · exact (abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc hS hq0 hq hp).trans
      (le_max_right _ _)
  · exact (abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc_of_ge hS hq hq1 hp).trans
      (le_max_left _ _)

end Papers.arxiv_2105_07383
