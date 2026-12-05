module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q.
   S. Quek, "Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network",
   arXiv:2105.08324 (v1), https://arxiv.org/abs/2105.08324. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.Stochastic.KernelDRO.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# System Model, Chance-Constrained Formulation, and High-Probability Region Foundations

This module formalizes Sections II and the introduction of Section III (Equations (1)--(7) and
(9)--(12)) of Wu, Liu, Yang, and Quek, *"Learning-Based Robust Resource allocation for D2D
Underlaying Cellular Network"* (arXiv:2105.08324v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08324.slowFadingGain`, `Papers.arxiv_2105_08324.channelPowerGain`,
  `Papers.arxiv_2105_08324.additiveFastFading`: large-scale slow-fading gain
  $\alpha = \beta \varpi D^{-\iota}$, channel power gain $g = |h|^2 \alpha$, and additive channel
  estimation error model $\delta^2 |\hat{h}|^2 + (1 - \delta^2) |e|^2$ (Equations (1)--(2)),
  with boundary evaluations and convex-combination bounds.
* `Papers.arxiv_2105_08324.D2DNetworkParams`, `Papers.arxiv_2105_08324.IsValidParams`:
  network bandwidth, noise power, cellular/interference gains, SINR thresholds, transmit power
  budgets, and outage tolerance, together with validity predicates.
* `Papers.arxiv_2105_08324.d2dSinr`, `Papers.arxiv_2105_08324.cellularSinr`,
  `Papers.arxiv_2105_08324.cellularRate`: D2D and cellular SINRs and Shannon throughput
  (Equations (3)--(5a)), with monotonicity in $p_c$, antitonicity in $p_d$, and strict joint
  scaling monotonicity.
* `Papers.arxiv_2105_08324.ChanceAllocationFeasible`,
  `Papers.arxiv_2105_08324.chanceAllocationFeasible_iff_isMeasureJCCFeasible`: chance-constrained
  power allocation feasibility (Equations (5b)--(5e)) and its bridge to
  `ChanceConstrained.IsMeasureJCCFeasible`.
* `Papers.arxiv_2105_08324.powerVec`, `Papers.arxiv_2105_08324.d2dSinr_ge_iff_inner_ge`,
  `Papers.arxiv_2105_08324.hpr_chance_guarantee`: affine inner-product reformulation and
  high-probability region (HPR) chance-constraint guarantee (Equations (6)--(7)).
* `Papers.arxiv_2105_08324.sampleMean`, `Papers.arxiv_2105_08324.empiricalQuantileRadius`,
  `Papers.arxiv_2105_08324.empiricalQuantile_coverage_ge`: sample mean and empirical quantile
  calibration (Equations (9)--(12)).
* `Papers.arxiv_2105_08324.exists_nondegenerate_chanceAllocationFeasible`: concrete
  4-sample non-vacuity witness on a non-degenerate D2D underlaying link.

## Formalization Notes

* Equation (1) writes $g_d = h_d \beta_d \varpi D^{-\iota} \triangleq |h_d|^2 \alpha_d$ while
  describing $h_d$ in prose as the fast-fading power component; Equations (2)--(3) consistently use
  $|h_d|^2$ and Equation (4) uses $h_c, h_{d,B}$ for fast-fading power gains.
-/

public section

namespace Papers.arxiv_2105_08324

open MeasureTheory Set Finset
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Channel Model, Parameters, SINRs, and Throughput -/

section ChannelAndRate

/-- Large-scale slow-fading channel gain `α = β * ϖ * D ^ (-ι)` (Equation (1)). -/
noncomputable def slowFadingGain (β ϖ D ι : ℝ) : ℝ := β * ϖ * D ^ (-ι)

/-- Definitional unfolding of `slowFadingGain`. -/
theorem slowFadingGain_def (β ϖ D ι : ℝ) :
    slowFadingGain β ϖ D ι = β * ϖ * D ^ (-ι) := by rfl

/-- Evaluation formula for `slowFadingGain`. -/
@[simp, grind =]
theorem slowFadingGain_apply (β ϖ D ι : ℝ) :
    slowFadingGain β ϖ D ι = β * ϖ * D ^ (-ι) := by rfl

/-- Nonnegativity of `slowFadingGain` for nonnegative shadow fading `β`, pathloss constant `ϖ`,
and distance `D`. -/
theorem slowFadingGain_nonneg {β ϖ D ι : ℝ} (hβ : 0 ≤ β) (hϖ : 0 ≤ ϖ) (hD : 0 ≤ D) :
    0 ≤ slowFadingGain β ϖ D ι := by
  rw [slowFadingGain_apply]
  exact mul_nonneg (mul_nonneg hβ hϖ) (Real.rpow_nonneg hD (-ι))

/-- Positivity of `slowFadingGain` for positive `β`, `ϖ`, and distance `D`. -/
theorem slowFadingGain_pos {β ϖ D ι : ℝ} (hβ : 0 < β) (hϖ : 0 < ϖ) (hD : 0 < D) :
    0 < slowFadingGain β ϖ D ι := by
  rw [slowFadingGain_apply]
  exact mul_pos (mul_pos hβ hϖ) (Real.rpow_pos_of_pos hD (-ι))

/-- Channel power gain `g = fastPower * slowFadingGain β ϖ D ι` modeling `|h| ^ 2 * α` in
Equation (1), where `fastPower` is the small-scale fast-fading power component. -/
noncomputable def channelPowerGain (fastPower β ϖ D ι : ℝ) : ℝ :=
  fastPower * slowFadingGain β ϖ D ι

/-- Definitional unfolding of `channelPowerGain`. -/
theorem channelPowerGain_def (fastPower β ϖ D ι : ℝ) :
    channelPowerGain fastPower β ϖ D ι = fastPower * slowFadingGain β ϖ D ι := by rfl

/-- Evaluation formula for `channelPowerGain`. -/
@[simp, grind =]
theorem channelPowerGain_apply (fastPower β ϖ D ι : ℝ) :
    channelPowerGain fastPower β ϖ D ι = fastPower * (β * ϖ * D ^ (-ι)) := by
  rw [channelPowerGain_def, slowFadingGain_apply]

/-- Nonnegativity of `channelPowerGain` under nonnegative fast fading power and path parameters. -/
theorem channelPowerGain_nonneg {fastPower β ϖ D ι : ℝ} (hf : 0 ≤ fastPower)
    (hβ : 0 ≤ β) (hϖ : 0 ≤ ϖ) (hD : 0 ≤ D) :
    0 ≤ channelPowerGain fastPower β ϖ D ι :=
  mul_nonneg hf (slowFadingGain_nonneg hβ hϖ hD)

/-- Additive channel estimation error model `δ ^ 2 * hHatSq + (1 - δ ^ 2) * eSq` (Equation (2)),
representing `|h| ^ 2 = δ ^ 2 * |hHat| ^ 2 + (1 - δ ^ 2) * |e| ^ 2`. -/
def additiveFastFading (δ hHatSq eSq : ℝ) : ℝ := δ ^ 2 * hHatSq + (1 - δ ^ 2) * eSq

/-- Definitional unfolding of `additiveFastFading`. -/
theorem additiveFastFading_def (δ hHatSq eSq : ℝ) :
    additiveFastFading δ hHatSq eSq = δ ^ 2 * hHatSq + (1 - δ ^ 2) * eSq := by rfl

/-- When no CSI is acquired (`δ = 0`), `additiveFastFading` reduces to `eSq`. -/
@[simp, grind =]
theorem additiveFastFading_zero (hHatSq eSq : ℝ) : additiveFastFading 0 hHatSq eSq = eSq := by
  simp [additiveFastFading_def]

/-- Under perfect channel estimation (`δ = 1`), `additiveFastFading` reduces to `hHatSq`. -/
@[simp, grind =]
theorem additiveFastFading_one (hHatSq eSq : ℝ) : additiveFastFading 1 hHatSq eSq = hHatSq := by
  simp [additiveFastFading_def]

/-- When the estimate and error magnitudes agree, `additiveFastFading` is constant in `δ`. -/
@[simp, grind =]
theorem additiveFastFading_eq_self (δ x : ℝ) : additiveFastFading δ x x = x := by
  rw [additiveFastFading_def]; ring

/-- Alternative difference form `eSq + δ ^ 2 * (hHatSq - eSq)` of `additiveFastFading`. -/
theorem additiveFastFading_eq_add_sub (δ hHatSq eSq : ℝ) :
    additiveFastFading δ hHatSq eSq = eSq + δ ^ 2 * (hHatSq - eSq) := by
  rw [additiveFastFading_def]; ring

/-- Nonnegativity of `additiveFastFading` for `0 ≤ δ ≤ 1` and nonnegative inputs. -/
theorem additiveFastFading_nonneg {δ hHatSq eSq : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hh : 0 ≤ hHatSq) (he : 0 ≤ eSq) : 0 ≤ additiveFastFading δ hHatSq eSq := by
  have hsq : δ ^ 2 ≤ 1 := by nlinarith
  rw [additiveFastFading_def]
  exact add_nonneg (mul_nonneg (sq_nonneg δ) hh) (mul_nonneg (sub_nonneg.mpr hsq) he)

/-- Lower convex-combination bound `min hHatSq eSq ≤ additiveFastFading δ hHatSq eSq` for
`0 ≤ δ ≤ 1`. -/
theorem min_le_additiveFastFading {δ hHatSq eSq : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    min hHatSq eSq ≤ additiveFastFading δ hHatSq eSq := by
  have hsq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hsq1 : 0 ≤ 1 - δ ^ 2 := sub_nonneg.mpr (by nlinarith)
  rw [additiveFastFading_def]
  nlinarith [min_le_left hHatSq eSq, min_le_right hHatSq eSq]

/-- Upper convex-combination bound `additiveFastFading δ hHatSq eSq ≤ max hHatSq eSq` for
`0 ≤ δ ≤ 1`. -/
theorem additiveFastFading_le_max {δ hHatSq eSq : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    additiveFastFading δ hHatSq eSq ≤ max hHatSq eSq := by
  have hsq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hsq1 : 0 ≤ 1 - δ ^ 2 := sub_nonneg.mpr (by nlinarith)
  rw [additiveFastFading_def]
  nlinarith [le_max_left hHatSq eSq, le_max_right hHatSq eSq]

/-- Parameters for the D2D underlaying cellular network power allocation problem (5). -/
@[ext]
structure D2DNetworkParams where
  /-- Spectrum bandwidth `B`. -/
  B : ℝ
  /-- Additive white Gaussian noise power `σ²`. -/
  σ2 : ℝ
  /-- Cellular user to base station channel power gain `g_c`. -/
  gc : ℝ
  /-- D2D transmitter to base station crosstalk channel power gain `g_{d,B}`. -/
  gdB : ℝ
  /-- Minimum required cellular SINR `γ_min^c`. -/
  γcMin : ℝ
  /-- Minimum required D2D SINR `γ_min^d`. -/
  γdMin : ℝ
  /-- Maximum cellular transmit power `P_max^c`. -/
  pcMax : ℝ
  /-- Maximum D2D transmit power `P_max^d`. -/
  pdMax : ℝ
  /-- Maximum tolerable D2D outage probability `ε`. -/
  ε : ℝ

/-- Intended-domain positivity and nonnegativity conditions on `D2DNetworkParams`. -/
def IsValidParams (prm : D2DNetworkParams) : Prop :=
  0 < prm.B ∧ 0 < prm.σ2 ∧ 0 < prm.gc ∧ 0 ≤ prm.gdB ∧
    0 < prm.γcMin ∧ 0 < prm.γdMin ∧ 0 < prm.pcMax ∧ 0 < prm.pdMax ∧
    0 < prm.ε ∧ prm.ε < 1

/-- Definitional unfolding of `IsValidParams`. -/
theorem isValidParams_def (prm : D2DNetworkParams) :
    IsValidParams prm =
      (0 < prm.B ∧ 0 < prm.σ2 ∧ 0 < prm.gc ∧ 0 ≤ prm.gdB ∧
        0 < prm.γcMin ∧ 0 < prm.γdMin ∧ 0 < prm.pcMax ∧ 0 < prm.pdMax ∧
        0 < prm.ε ∧ prm.ε < 1) := by rfl

/-- Characterization of `IsValidParams`. -/
@[simp, grind =]
theorem isValidParams_iff {prm : D2DNetworkParams} :
    IsValidParams prm ↔
      0 < prm.B ∧ 0 < prm.σ2 ∧ 0 < prm.gc ∧ 0 ≤ prm.gdB ∧
        0 < prm.γcMin ∧ 0 < prm.γdMin ∧ 0 < prm.pcMax ∧ 0 < prm.pdMax ∧
        0 < prm.ε ∧ prm.ε < 1 := by rfl

section ValidParamsProj
variable {prm : D2DNetworkParams} (h : IsValidParams prm)
include h

theorem IsValidParams.B_pos : 0 < prm.B := h.1
theorem IsValidParams.σ2_pos : 0 < prm.σ2 := h.2.1
theorem IsValidParams.gc_pos : 0 < prm.gc := h.2.2.1
theorem IsValidParams.gdB_nonneg : 0 ≤ prm.gdB := h.2.2.2.1
theorem IsValidParams.γcMin_pos : 0 < prm.γcMin := h.2.2.2.2.1
theorem IsValidParams.γdMin_pos : 0 < prm.γdMin := h.2.2.2.2.2.1
theorem IsValidParams.pcMax_pos : 0 < prm.pcMax := h.2.2.2.2.2.2.1
theorem IsValidParams.pdMax_pos : 0 < prm.pdMax := h.2.2.2.2.2.2.2.1
theorem IsValidParams.ε_pos : 0 < prm.ε := h.2.2.2.2.2.2.2.2.1
theorem IsValidParams.ε_lt_one : prm.ε < 1 := h.2.2.2.2.2.2.2.2.2
theorem IsValidParams.one_sub_ε_pos : 0 < 1 - prm.ε := sub_pos.mpr h.2.2.2.2.2.2.2.2.2
theorem IsValidParams.one_sub_ε_lt_one : 1 - prm.ε < 1 := sub_lt_self 1 h.2.2.2.2.2.2.2.2.1

end ValidParamsProj

/-- Received SINR `γ_d` of the D2D pair for channel vector `g = !₂[g_d, g_{c,d}]` (Equation (3)).
-/
noncomputable def d2dSinr (σ2 pc pd : ℝ) (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (pd * g 0) / (σ2 + pc * g 1)

/-- Definitional unfolding of `d2dSinr`. -/
theorem d2dSinr_def (σ2 pc pd : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    d2dSinr σ2 pc pd g = (pd * g 0) / (σ2 + pc * g 1) := by rfl

/-- Zero D2D transmit power yields zero D2D SINR. -/
@[simp, grind =]
theorem d2dSinr_zero_pd (σ2 pc : ℝ) (g : EuclideanSpace ℝ (Fin 2)) : d2dSinr σ2 pc 0 g = 0 := by
  simp [d2dSinr_def]

/-- Equation (3) expanded in terms of slow-fading gains `α_d, α_{c,d}` and `additiveFastFading`. -/
theorem d2dSinr_additiveFastFading
    (σ2 pc pd αd αcd δ hdHatSq edSq hcdHatSq ecdSq : ℝ) :
    (pd * (αd * additiveFastFading δ hdHatSq edSq)) /
        (σ2 + pc * (αcd * additiveFastFading δ hcdHatSq ecdSq)) =
      d2dSinr σ2 pc pd
        !₂[αd * additiveFastFading δ hdHatSq edSq,
          αcd * additiveFastFading δ hcdHatSq ecdSq] := by
  simp [d2dSinr_def]

/-- Connecting Equations (1), (2), and (3): `d2dSinr` written with `channelPowerGain` and
`additiveFastFading`. -/
theorem d2dSinr_channelPowerGain
    (σ2 pc pd δ βd ϖd Dd ιd hdHatSq edSq βcd ϖcd Dcd ιcd hcdHatSq ecdSq : ℝ) :
    d2dSinr σ2 pc pd
        !₂[channelPowerGain (additiveFastFading δ hdHatSq edSq) βd ϖd Dd ιd,
          channelPowerGain (additiveFastFading δ hcdHatSq ecdSq) βcd ϖcd Dcd ιcd] =
      (pd * (additiveFastFading δ hdHatSq edSq * slowFadingGain βd ϖd Dd ιd)) /
        (σ2 + pc * (additiveFastFading δ hcdHatSq ecdSq * slowFadingGain βcd ϖcd Dcd ιcd)) := by
  simp [d2dSinr_def]

/-- Nonnegativity of `d2dSinr` on nonnegative channel gains and powers with positive noise. -/
theorem d2dSinr_nonneg {σ2 pc pd : ℝ} (hσ : 0 < σ2) (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {g : EuclideanSpace ℝ (Fin 2)} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1) :
    0 ≤ d2dSinr σ2 pc pd g := by
  rw [d2dSinr_def]
  exact div_nonneg (mul_nonneg hpd hg0) (by positivity)

/-- `d2dSinr` is monotone in `pd` when `0 < σ2`, `0 ≤ pc`, `0 ≤ g 0`, `0 ≤ g 1`. -/
theorem d2dSinr_mono_pd {σ2 pc : ℝ} (hσ : 0 < σ2) (hpc : 0 ≤ pc)
    {g : EuclideanSpace ℝ (Fin 2)} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1) {pd₁ pd₂ : ℝ}
    (hpd : pd₁ ≤ pd₂) : d2dSinr σ2 pc pd₁ g ≤ d2dSinr σ2 pc pd₂ g := by
  have hd : 0 < σ2 + pc * g 1 := by positivity
  rw [d2dSinr_def, d2dSinr_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpd hg0) hd.le

/-- `d2dSinr` is antitone in `pc ≥ 0` when `0 < σ2`, `0 ≤ pd`, `0 ≤ g 0`, `0 ≤ g 1`. -/
theorem d2dSinr_anti_pc {σ2 pd : ℝ} (hσ : 0 < σ2) (hpd : 0 ≤ pd)
    {g : EuclideanSpace ℝ (Fin 2)} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1) {pc₁ pc₂ : ℝ}
    (hpc₁ : 0 ≤ pc₁) (hpc : pc₁ ≤ pc₂) : d2dSinr σ2 pc₂ pd g ≤ d2dSinr σ2 pc₁ pd g := by
  have hd1 : 0 < σ2 + pc₁ * g 1 := by positivity
  rw [d2dSinr_def, d2dSinr_def]
  exact div_le_div_of_nonneg_left (mul_nonneg hpd hg0) hd1 (by nlinarith)

/-- Joint scaling `α ≥ 1` does not decrease `d2dSinr` under nonnegative gains and powers. -/
theorem d2dSinr_le_scale {σ2 pc pd α : ℝ} (hσ : 0 < σ2) (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    (hα : 1 ≤ α) {g : EuclideanSpace ℝ (Fin 2)} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1) :
    d2dSinr σ2 pc pd g ≤ d2dSinr σ2 (α * pc) (α * pd) g := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hd1 : 0 < σ2 + pc * g 1 := by positivity
  have hd2 : 0 < σ2 + α * pc * g 1 := by positivity
  rw [d2dSinr_def, d2dSinr_def, div_le_div_iff₀ hd1 hd2]
  have hdiff :
      α * pd * g 0 * (σ2 + pc * g 1) - pd * g 0 * (σ2 + α * pc * g 1) =
        (α - 1) * σ2 * (pd * g 0) := by ring
  have hnonneg : 0 ≤ (α - 1) * σ2 * (pd * g 0) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) hσ.le) (mul_nonneg hpd hg0)
  linarith

/-- Measurability of `g ↦ d2dSinr σ2 pc pd g` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_d2dSinr (σ2 pc pd : ℝ) : Measurable (d2dSinr σ2 pc pd) := by
  have h0 : Continuous fun g : EuclideanSpace ℝ (Fin 2) ↦ g 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun g : EuclideanSpace ℝ (Fin 2) ↦ g 1 := PiLp.continuous_apply 2 _ 1
  have hdef : d2dSinr σ2 pc pd = fun g ↦ (pd * g 0) / (σ2 + pc * g 1) := by
    ext g; rw [d2dSinr_def]
  rw [hdef]
  exact (measurable_const.mul h0.measurable).div
    (measurable_const.add (measurable_const.mul h1.measurable))

/-- Received SINR `γ_c` at the base station from the cellular user (Equation (4)). -/
noncomputable def cellularSinr (σ2 gc gdB pc pd : ℝ) : ℝ :=
  (pc * gc) / (σ2 + pd * gdB)

/-- Definitional unfolding of `cellularSinr`. -/
theorem cellularSinr_def (σ2 gc gdB pc pd : ℝ) :
    cellularSinr σ2 gc gdB pc pd = (pc * gc) / (σ2 + pd * gdB) := by rfl

/-- Zero cellular transmit power yields zero cellular SINR. -/
@[simp, grind =]
theorem cellularSinr_zero_pc (σ2 gc gdB pd : ℝ) : cellularSinr σ2 gc gdB 0 pd = 0 := by
  simp [cellularSinr_def]

/-- Nonnegativity of `cellularSinr` under nonnegative gains and powers with positive noise. -/
theorem cellularSinr_nonneg {σ2 gc gdB pc pd : ℝ} (hσ : 0 < σ2) (hgc : 0 ≤ gc)
    (hgdB : 0 ≤ gdB) (hpc : 0 ≤ pc) (hpd : 0 ≤ pd) :
    0 ≤ cellularSinr σ2 gc gdB pc pd := by
  rw [cellularSinr_def]
  exact div_nonneg (mul_nonneg hpc hgc) (by positivity)

/-- `cellularSinr` is strictly increasing in `pc` when `0 < σ2`, `0 < gc`, `0 ≤ gdB`, `0 ≤ pd`. -/
theorem cellularSinr_strictMono_pc {σ2 gc gdB pd : ℝ} (hσ : 0 < σ2) (hgc : 0 < gc)
    (hgdB : 0 ≤ gdB) (hpd : 0 ≤ pd) {pc₁ pc₂ : ℝ} (hpc : pc₁ < pc₂) :
    cellularSinr σ2 gc gdB pc₁ pd < cellularSinr σ2 gc gdB pc₂ pd := by
  have hd : 0 < σ2 + pd * gdB := by positivity
  rw [cellularSinr_def, cellularSinr_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hpc hgc) hd

/-- `cellularSinr` is antitone in `pd ≥ 0` when `0 < σ2`, `0 ≤ gc`, `0 ≤ gdB`, `0 ≤ pc`. -/
theorem cellularSinr_antitone_pd {σ2 gc gdB pc : ℝ} (hσ : 0 < σ2) (hgc : 0 ≤ gc)
    (hgdB : 0 ≤ gdB) (hpc : 0 ≤ pc) {pd₁ pd₂ : ℝ} (hpd₁ : 0 ≤ pd₁) (hpd : pd₁ ≤ pd₂) :
    cellularSinr σ2 gc gdB pc pd₂ ≤ cellularSinr σ2 gc gdB pc pd₁ := by
  have hd1 : 0 < σ2 + pd₁ * gdB := by positivity
  have hd2 : 0 < σ2 + pd₂ * gdB := add_pos_of_pos_of_nonneg hσ (mul_nonneg (hpd₁.trans hpd) hgdB)
  rw [cellularSinr_def, cellularSinr_def]
  exact div_le_div_of_nonneg_left (mul_nonneg hpc hgc) hd1 (by nlinarith)

/-- `cellularSinr` is strictly decreasing in `pd ≥ 0` when `0 < σ2`, `0 < gc`, `0 < gdB`,
`0 < pc`. -/
theorem cellularSinr_strictAnti_pd {σ2 gc gdB pc : ℝ} (hσ : 0 < σ2) (hgc : 0 < gc)
    (hgdB : 0 < gdB) (hpc : 0 < pc) {pd₁ pd₂ : ℝ} (hpd₁ : 0 ≤ pd₁) (hpd : pd₁ < pd₂) :
    cellularSinr σ2 gc gdB pc pd₂ < cellularSinr σ2 gc gdB pc pd₁ := by
  have hd1 : 0 < σ2 + pd₁ * gdB := by positivity
  rw [cellularSinr_def, cellularSinr_def]
  exact div_lt_div_of_pos_left (mul_pos hpc hgc) hd1 (by nlinarith)

/-- Joint scaling `α > 1` strictly increases `cellularSinr` when `pc > 0`, `σ2 > 0`, `gc > 0`,
`gdB ≥ 0`, `pd ≥ 0`. -/
theorem cellularSinr_lt_scale {σ2 gc gdB pc pd α : ℝ} (hσ : 0 < σ2) (hgc : 0 < gc)
    (hgdB : 0 ≤ gdB) (hα : 1 < α) (hpc : 0 < pc) (hpd : 0 ≤ pd) :
    cellularSinr σ2 gc gdB pc pd < cellularSinr σ2 gc gdB (α * pc) (α * pd) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hd1 : 0 < σ2 + pd * gdB := by positivity
  have hd2 : 0 < σ2 + α * pd * gdB := by positivity
  rw [cellularSinr_def, cellularSinr_def, div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      α * pc * gc * (σ2 + pd * gdB) - pc * gc * (σ2 + α * pd * gdB) =
        (α - 1) * σ2 * (pc * gc) := by ring
  have hpos : 0 < (α - 1) * σ2 * (pc * gc) :=
    mul_pos (mul_pos (sub_pos.mpr hα) hσ) (mul_pos hpc hgc)
  linarith

/-- Cellular link throughput `B * log₂(1 + γ_c)` (Equation (5a)). -/
noncomputable def cellularRate (B σ2 gc gdB pc pd : ℝ) : ℝ :=
  B * Real.logb 2 (1 + cellularSinr σ2 gc gdB pc pd)

/-- Definitional unfolding of `cellularRate`. -/
theorem cellularRate_def (B σ2 gc gdB pc pd : ℝ) :
    cellularRate B σ2 gc gdB pc pd = B * Real.logb 2 (1 + cellularSinr σ2 gc gdB pc pd) := by rfl

/-- Zero cellular transmit power yields zero cellular throughput. -/
@[simp, grind =]
theorem cellularRate_zero_pc (B σ2 gc gdB pd : ℝ) : cellularRate B σ2 gc gdB 0 pd = 0 := by
  simp [cellularRate_def]

/-- Nonnegativity of `cellularRate` for nonnegative parameters and transmit powers. -/
theorem cellularRate_nonneg {B σ2 gc gdB pc pd : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ2)
    (hgc : 0 ≤ gc) (hgdB : 0 ≤ gdB) (hpc : 0 ≤ pc) (hpd : 0 ≤ pd) :
    0 ≤ cellularRate B σ2 gc gdB pc pd := by
  rw [cellularRate_def]
  have hsinr : 0 ≤ cellularSinr σ2 gc gdB pc pd :=
    cellularSinr_nonneg hσ hgc hgdB hpc hpd
  exact mul_nonneg hB (Real.logb_nonneg one_lt_two (by linarith))

/-- `cellularRate` is strictly increasing in `pc ≥ 0` when `0 < B`, `0 < σ2`, `0 < gc`,
`0 ≤ gdB`, `0 ≤ pd`. -/
theorem cellularRate_strictMono_pc {B σ2 gc gdB pd : ℝ} (hB : 0 < B) (hσ : 0 < σ2)
    (hgc : 0 < gc) (hgdB : 0 ≤ gdB) (hpd : 0 ≤ pd) {pc₁ pc₂ : ℝ} (hpc₁ : 0 ≤ pc₁)
    (hpc : pc₁ < pc₂) :
    cellularRate B σ2 gc gdB pc₁ pd < cellularRate B σ2 gc gdB pc₂ pd := by
  rw [cellularRate_def, cellularRate_def]
  have hs1 : 0 ≤ cellularSinr σ2 gc gdB pc₁ pd :=
    cellularSinr_nonneg hσ hgc.le hgdB hpc₁ hpd
  have hlt : cellularSinr σ2 gc gdB pc₁ pd < cellularSinr σ2 gc gdB pc₂ pd :=
    cellularSinr_strictMono_pc hσ hgc hgdB hpd hpc
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (by linarith) (by linarith)) hB

/-- `StrictMonoOn` form of `cellularRate_strictMono_pc` on `Set.Ici 0`. -/
theorem strictMonoOn_cellularRate_pc {B σ2 gc gdB pd : ℝ} (hB : 0 < B) (hσ : 0 < σ2)
    (hgc : 0 < gc) (hgdB : 0 ≤ gdB) (hpd : 0 ≤ pd) :
    StrictMonoOn (fun pc ↦ cellularRate B σ2 gc gdB pc pd) (Set.Ici 0) :=
  fun _ h1 _ _ hlt ↦ cellularRate_strictMono_pc hB hσ hgc hgdB hpd h1 hlt

/-- `cellularRate` is antitone in `pd ≥ 0` when `0 ≤ B`, `0 < σ2`, `0 ≤ gc`, `0 ≤ gdB`, `0 ≤ pc`. -/
theorem cellularRate_antitone_pd {B σ2 gc gdB pc : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ2)
    (hgc : 0 ≤ gc) (hgdB : 0 ≤ gdB) (hpc : 0 ≤ pc) {pd₁ pd₂ : ℝ} (hpd₁ : 0 ≤ pd₁)
    (hpd : pd₁ ≤ pd₂) :
    cellularRate B σ2 gc gdB pc pd₂ ≤ cellularRate B σ2 gc gdB pc pd₁ := by
  rw [cellularRate_def, cellularRate_def]
  have hpd₂ : 0 ≤ pd₂ := hpd₁.trans hpd
  have hs2 : 0 ≤ cellularSinr σ2 gc gdB pc pd₂ :=
    cellularSinr_nonneg hσ hgc hgdB hpc hpd₂
  have hle : cellularSinr σ2 gc gdB pc pd₂ ≤ cellularSinr σ2 gc gdB pc pd₁ :=
    cellularSinr_antitone_pd hσ hgc hgdB hpc hpd₁ hpd
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)) hB

/-- `AntitoneOn` form of `cellularRate_antitone_pd` on `Set.Ici 0`. -/
theorem antitoneOn_cellularRate_pd {B σ2 gc gdB pc : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ2)
    (hgc : 0 ≤ gc) (hgdB : 0 ≤ gdB) (hpc : 0 ≤ pc) :
    AntitoneOn (fun pd ↦ cellularRate B σ2 gc gdB pc pd) (Set.Ici 0) :=
  fun _ h1 _ _ hle ↦ cellularRate_antitone_pd hB hσ hgc hgdB hpc h1 hle

/-- `cellularRate` is strictly decreasing in `pd ≥ 0` when `0 < B`, `0 < σ2`, `0 < gc`,
`0 < gdB`, `0 < pc`. -/
theorem cellularRate_strictAnti_pd {B σ2 gc gdB pc : ℝ} (hB : 0 < B) (hσ : 0 < σ2)
    (hgc : 0 < gc) (hgdB : 0 < gdB) (hpc : 0 < pc) {pd₁ pd₂ : ℝ} (hpd₁ : 0 ≤ pd₁)
    (hpd : pd₁ < pd₂) :
    cellularRate B σ2 gc gdB pc pd₂ < cellularRate B σ2 gc gdB pc pd₁ := by
  rw [cellularRate_def, cellularRate_def]
  have hpd₂ : 0 ≤ pd₂ := hpd₁.trans hpd.le
  have hs2 : 0 ≤ cellularSinr σ2 gc gdB pc pd₂ :=
    cellularSinr_nonneg hσ hgc.le hgdB.le hpc.le hpd₂
  have hlt : cellularSinr σ2 gc gdB pc pd₂ < cellularSinr σ2 gc gdB pc pd₁ :=
    cellularSinr_strictAnti_pd hσ hgc hgdB hpc hpd₁ hpd
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (by linarith) (by linarith)) hB

/-- Joint scaling `(α * pc, α * pd)` with `α > 1` strictly increases `cellularRate` when
`0 < B`, `0 < pc`, `0 ≤ pd`, `0 < σ2`, `0 < gc`, `0 ≤ gdB`. -/
theorem cellularRate_strictMono_scale {B σ2 gc gdB pc pd α : ℝ} (hB : 0 < B) (hσ : 0 < σ2)
    (hgc : 0 < gc) (hgdB : 0 ≤ gdB) (hα : 1 < α) (hpc : 0 < pc) (hpd : 0 ≤ pd) :
    cellularRate B σ2 gc gdB pc pd < cellularRate B σ2 gc gdB (α * pc) (α * pd) := by
  rw [cellularRate_def, cellularRate_def]
  have hs1 : 0 ≤ cellularSinr σ2 gc gdB pc pd :=
    cellularSinr_nonneg hσ hgc.le hgdB hpc.le hpd
  have hlt : cellularSinr σ2 gc gdB pc pd < cellularSinr σ2 gc gdB (α * pc) (α * pd) :=
    cellularSinr_lt_scale hσ hgc hgdB hα hpc hpd
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (by linarith) (by linarith)) hB

end ChannelAndRate

/-! ### 2. Chance-Constrained Resource Allocation Problem (5) -/

section ChanceAllocation

/-- Feasibility predicate for the chance-constrained power allocation problem (5b)--(5e). -/
def ChanceAllocationFeasible (P : Measure (EuclideanSpace ℝ (Fin 2)))
    (prm : D2DNetworkParams) (pc pd : ℝ) : Prop :=
  prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
    1 - prm.ε ≤ P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} ∧
    0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax

/-- Definitional unfolding of `ChanceAllocationFeasible`. -/
theorem chanceAllocationFeasible_def (P : Measure (EuclideanSpace ℝ (Fin 2)))
    (prm : D2DNetworkParams) (pc pd : ℝ) :
    ChanceAllocationFeasible P prm pc pd =
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        1 - prm.ε ≤ P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax) := by rfl

/-- Characterization of `ChanceAllocationFeasible`. -/
@[simp, grind =]
theorem chanceAllocationFeasible_iff {P : Measure (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    ChanceAllocationFeasible P prm pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        1 - prm.ε ≤ P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax := by rfl

/-- Bridge equating the D2D chance constraint (5c) with `ChanceConstrained.IsMeasureJCCFeasible`
for the `Fin 1` loss `(p, g) ↦ γdMin - d2dSinr σ2 p.1 p.2 g`. -/
theorem d2dChance_iff_isMeasureJCCFeasible (P : Measure (EuclideanSpace ℝ (Fin 2)))
    (σ2 γdMin ε pc pd : ℝ) :
    1 - ε ≤ P.real {g | γdMin ≤ d2dSinr σ2 pc pd g} ↔
      ChanceConstrained.IsMeasureJCCFeasible P
        (fun (_ : Fin 1) (p : ℝ × ℝ) g ↦ γdMin - d2dSinr σ2 p.1 p.2 g) ε (pc, pd) := by
  rw [ChanceConstrained.isMeasureJCCFeasible_fin_one_iff]
  have hset :
      {g : EuclideanSpace ℝ (Fin 2) | γdMin ≤ d2dSinr σ2 pc pd g} =
        {g : EuclideanSpace ℝ (Fin 2) | γdMin - d2dSinr σ2 pc pd g ≤ 0} := by
    ext g
    simp
  rw [hset]

/-- Bridge between `ChanceAllocationFeasible` and `ChanceConstrained.IsMeasureJCCFeasible`. -/
theorem chanceAllocationFeasible_iff_isMeasureJCCFeasible
    (P : Measure (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (pc pd : ℝ) :
    ChanceAllocationFeasible P prm pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        ChanceConstrained.IsMeasureJCCFeasible P
          (fun (_ : Fin 1) (p : ℝ × ℝ) g ↦ prm.γdMin - d2dSinr prm.σ2 p.1 p.2 g)
          prm.ε (pc, pd) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax := by
  rw [chanceAllocationFeasible_iff, d2dChance_iff_isMeasureJCCFeasible]

/-- Under valid parameters, any feasible cellular transmit power `pc` is strictly positive. -/
theorem ChanceAllocationFeasible.pc_pos {P : Measure (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} {pc pd : ℝ} (hprm : IsValidParams prm)
    (hfeas : ChanceAllocationFeasible P prm pc pd) : 0 < pc := by
  rcases hfeas with ⟨hc, _, hpc0, _, _, _⟩
  by_contra hle
  have hpc : pc = 0 := le_antisymm (not_lt.mp hle) hpc0
  rw [hpc, cellularSinr_zero_pc] at hc
  linarith [hprm.γcMin_pos]

end ChanceAllocation

/-! ### 3. Affine Reformulation & High-Probability Region (HPR) Safety (eqs (6)-(7)) -/

section HighProbabilityRegion

/-- Transformed power vector `p = !₂[p_d / σ², -(p_c * γ_min^d / σ²)]` in `EuclideanSpace ℝ (Fin 2)`
(Section III, after Equation (6)). -/
noncomputable def powerVec (σ2 γdMin pc pd : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[pd / σ2, -(pc * γdMin / σ2)]

/-- Definitional unfolding of `powerVec`. -/
theorem powerVec_def (σ2 γdMin pc pd : ℝ) :
    powerVec σ2 γdMin pc pd = !₂[pd / σ2, -(pc * γdMin / σ2)] := by rfl

/-- First coordinate of `powerVec`. -/
@[simp, grind =]
theorem powerVec_zero (σ2 γdMin pc pd : ℝ) : powerVec σ2 γdMin pc pd 0 = pd / σ2 := by rfl

/-- Second coordinate of `powerVec`. -/
@[simp, grind =]
theorem powerVec_one (σ2 γdMin pc pd : ℝ) :
    powerVec σ2 γdMin pc pd 1 = -(pc * γdMin / σ2) := by rfl

/-- Scaling `(pc, pd)` by `α` scales `powerVec` by `α`. -/
theorem powerVec_smul (σ2 γdMin pc pd α : ℝ) :
    powerVec σ2 γdMin (α * pc) (α * pd) = α • powerVec σ2 γdMin pc pd := by
  ext i
  fin_cases i
  · simp [PiLp.smul_apply]; ring
  · simp [PiLp.smul_apply]; ring

/-- Exact inner product `⟪powerVec σ2 γdMin pc pd, g⟫_ℝ`. -/
theorem inner_powerVec_eq (σ2 γdMin pc pd : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    ⟪powerVec σ2 γdMin pc pd, g⟫_ℝ = (pd * g 0 - pc * γdMin * g 1) / σ2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, powerVec_zero, powerVec_one]
  ring

/-- Affine reformulation of the D2D SINR threshold: for `0 < σ2` and `0 < σ2 + pc * g 1`,
`γdMin ≤ d2dSinr σ2 pc pd g ↔ γdMin ≤ ⟪powerVec σ2 γdMin pc pd, g⟫_ℝ` (Equation (6c)). -/
theorem d2dSinr_ge_iff_inner_ge {σ2 γdMin pc pd : ℝ} (hσ : 0 < σ2)
    {g : EuclideanSpace ℝ (Fin 2)} (hden : 0 < σ2 + pc * g 1) :
    γdMin ≤ d2dSinr σ2 pc pd g ↔ γdMin ≤ ⟪powerVec σ2 γdMin pc pd, g⟫_ℝ := by
  rw [d2dSinr_def, inner_powerVec_eq, le_div_iff₀ hden, le_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- Inclusion `G ⊆ {g | γdMin ≤ d2dSinr σ2 pc pd g}` from robust linear feasibility on `G` and
positive denominators on `G`. -/
theorem hpr_subset_d2dSinr_of_pos_denom {G : Set (EuclideanSpace ℝ (Fin 2))}
    {σ2 γdMin pc pd : ℝ} (hσ : 0 < σ2) (hden : ∀ g ∈ G, 0 < σ2 + pc * g 1)
    (hG : ∀ g ∈ G, γdMin ≤ ⟪powerVec σ2 γdMin pc pd, g⟫_ℝ) :
    G ⊆ {g | γdMin ≤ d2dSinr σ2 pc pd g} :=
  fun g hg ↦ (d2dSinr_ge_iff_inner_ge hσ (hden g hg)).mpr (hG g hg)

/-- High-Probability Region (HPR) chance-constraint guarantee (Equation (7)) under explicit
denominator positivity on `G`. -/
theorem hpr_chance_guarantee_of_pos_denom {P : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure P] {G : Set (EuclideanSpace ℝ (Fin 2))} {σ2 γdMin pc pd ε : ℝ}
    (hG_prob : 1 - ε ≤ P.real G) (hσ : 0 < σ2) (hden : ∀ g ∈ G, 0 < σ2 + pc * g 1)
    (hG : ∀ g ∈ G, γdMin ≤ ⟪powerVec σ2 γdMin pc pd, g⟫_ℝ) :
    1 - ε ≤ P.real {g | γdMin ≤ d2dSinr σ2 pc pd g} :=
  hG_prob.trans (measureReal_mono (hpr_subset_d2dSinr_of_pos_denom hσ hden hG))

/-- High-Probability Region (HPR) chance-constraint guarantee (Equation (7)): if `G` carries
probability at least `1 - ε` under `P`, `0 < σ2`, `0 ≤ pc`, `0 ≤ g 1` on `G`, and
`γdMin ≤ ⟪powerVec σ2 γdMin pc pd, g⟫_ℝ` for all `g ∈ G`, then
`1 - ε ≤ P.real {g | γdMin ≤ d2dSinr σ2 pc pd g}`. -/
theorem hpr_chance_guarantee {P : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure P]
    {G : Set (EuclideanSpace ℝ (Fin 2))} {σ2 γdMin pc pd ε : ℝ}
    (hG_prob : 1 - ε ≤ P.real G) (hσ : 0 < σ2) (hpc : 0 ≤ pc) (hg1 : ∀ g ∈ G, 0 ≤ g 1)
    (hG : ∀ g ∈ G, γdMin ≤ ⟪powerVec σ2 γdMin pc pd, g⟫_ℝ) :
    1 - ε ≤ P.real {g | γdMin ≤ d2dSinr σ2 pc pd g} :=
  hpr_chance_guarantee_of_pos_denom hG_prob hσ
    (fun g hg ↦ add_pos_of_pos_of_nonneg hσ (mul_nonneg hpc (hg1 g hg))) hG

/-- Full `ChanceAllocationFeasible` certificate from an HPR uncertainty set `G`
(Equations (6)--(7)). -/
theorem chanceAllocationFeasible_of_hpr {P : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure P] {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {pc pd : ℝ} (hσ : 0 < prm.σ2) (hG_prob : 1 - prm.ε ≤ P.real G)
    (hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd)
    (hpc0 : 0 ≤ pc) (hpcMax : pc ≤ prm.pcMax) (hpd0 : 0 ≤ pd) (hpdMax : pd ≤ prm.pdMax)
    (hg1 : ∀ g ∈ G, 0 ≤ g 1)
    (hG : ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) :
    ChanceAllocationFeasible P prm pc pd :=
  ⟨hc, hpr_chance_guarantee hG_prob hσ hpc0 hg1 hG, hpc0, hpcMax, hpd0, hpdMax⟩

end HighProbabilityRegion

/-! ### 4. Empirical Sample Mean and Quantile Calibration (eqs (9)-(12)) -/

section EmpiricalQuantile

/-- Empirical sample mean `(N : ℝ)⁻¹ • ∑ i, ξ i` of `N` CSI samples in `EuclideanSpace ℝ (Fin 2)`
(Equation (9)). -/
noncomputable def sampleMean {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, ξ i

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    sampleMean ξ = (N : ℝ)⁻¹ • ∑ i : Fin N, ξ i := by rfl

/-- The sample mean of zero samples is zero. -/
@[simp, grind =]
theorem sampleMean_zero (ξ : Fin 0 → EuclideanSpace ℝ (Fin 2)) : sampleMean ξ = 0 := by
  simp [sampleMean_def]

private lemma sum_euclideanSpace_apply {N : ℕ} (s : Finset (Fin N))
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    (∑ i ∈ s, ξ i) j = ∑ i ∈ s, ξ i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Coordinatewise evaluation of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    sampleMean ξ j = (N : ℝ)⁻¹ * ∑ i : Fin N, ξ i j := by
  rw [sampleMean_def, PiLp.smul_apply, smul_eq_mul, sum_euclideanSpace_apply]

/-- Sample mean of a constant family of length `N > 0` equals that constant. -/
theorem sampleMean_const {N : ℕ} (hN : 0 < N) (c : EuclideanSpace ℝ (Fin 2)) :
    sampleMean (fun _ : Fin N ↦ c) = c := by
  ext j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [hN0]

/-- Empirical `(1 - ε)`-quantile radius calibrated via `Optimization.empiricalOrderQuantile`
(Equations (11)--(12)). -/
noncomputable def empiricalQuantileRadius {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) : ℝ :=
  PaperLib.Optimization.empiricalOrderQuantile hN (fun i ↦ score (ξ i)) (1 - ε)

/-- Definitional unfolding of `empiricalQuantileRadius`. -/
theorem empiricalQuantileRadius_def {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) :
    empiricalQuantileRadius hN score ξ ε =
      PaperLib.Optimization.empiricalOrderQuantile hN (fun i ↦ score (ξ i)) (1 - ε) := by rfl

/-- `empiricalQuantileRadius` attains one of the observed sample scores. -/
theorem empiricalQuantileRadius_mem_range {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    empiricalQuantileRadius hN score ξ ε ∈ Set.range (fun i ↦ score (ξ i)) :=
  PaperLib.Optimization.empiricalOrderQuantile_mem_range hN _ _

/-- Nonnegativity of `empiricalQuantileRadius` for nonnegative score functions. -/
theorem empiricalQuantileRadius_nonneg {N : ℕ} (hN : 0 < N)
    {score : EuclideanSpace ℝ (Fin 2) → ℝ} (hscore : ∀ g, 0 ≤ score g)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    0 ≤ empiricalQuantileRadius hN score ξ ε :=
  PaperLib.Optimization.empiricalOrderQuantile_nonneg hN (fun i ↦ hscore (ξ i)) _

/-- Larger outage tolerance `ε₁ ≤ ε₂` yields a smaller or equal calibrated quantile radius. -/
theorem empiricalQuantileRadius_anti_eps {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    empiricalQuantileRadius hN score ξ ε₂ ≤ empiricalQuantileRadius hN score ξ ε₁ :=
  PaperLib.Optimization.empiricalOrderQuantile_mono hN _ (sub_le_sub_left hε 1)

private lemma empiricalQuantileRadius_eq_orderStatistic {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    empiricalQuantileRadius hN score ξ ε =
      TauCeti.orderStatistic
        ⟨min (max (Nat.ceil ((N : ℝ) * (1 - ε))) 1 - 1) (N - 1), by omega⟩
        (fun i ↦ score (ξ i)) := by
  rw [empiricalQuantileRadius_def, PaperLib.Optimization.empiricalOrderQuantile_def,
    TauCeti.orderStatistic_def]
  rfl

/-- At least `⌈N * (1 - ε)⌉₊` samples lie in `{g | score g ≤ empiricalQuantileRadius hN score ξ ε}`
whenever `0 < N` and `0 ≤ ε`. -/
theorem card_filter_le_empiricalQuantileRadius {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    Nat.ceil ((N : ℝ) * (1 - ε)) ≤
      #{i : Fin N | score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε} := by
  set c : ℕ := Nat.ceil ((N : ℝ) * (1 - ε))
  have hc_le : c ≤ N := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  set k : ℕ := min (max c 1 - 1) (N - 1)
  have hk_lt : k < N := by omega
  have hord :
      TauCeti.orderStatistic ⟨k, hk_lt⟩ (fun i ↦ score (ξ i)) ≤
        empiricalQuantileRadius hN score ξ ε :=
    (empiricalQuantileRadius_eq_orderStatistic hN score ξ ε).symm.le
  rw [TauCeti.orderStatistic_le_iff] at hord
  change k < #{i : Fin N | score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε} at hord
  omega

/-- The empirical fraction of samples satisfying
`score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε` is at least `1 - ε`. -/
theorem empiricalQuantile_rate_ge {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤
      (#{i : Fin N | score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε} : ℝ) / (N : ℝ) := by
  have hcard : Nat.ceil ((N : ℝ) * (1 - ε)) ≤
      #{i : Fin N | score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε} :=
    card_filter_le_empiricalQuantileRadius hN score ξ hε
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) * (1 - ε) ≤ (Nat.ceil ((N : ℝ) * (1 - ε)) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil ((N : ℝ) * (1 - ε)) : ℝ) ≤
      (#{i : Fin N | score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε} : ℝ) := by
    exact_mod_cast hcard
  rw [le_div_iff₀ hNpos]
  linarith

/-- Empirical quantile calibration guarantees `ChanceConstrained.sampleJCCRate ≥ 1 - ε`
for `{g | score g ≤ empiricalQuantileRadius hN score ξ ε}` (Equations (11)--(12)). -/
theorem empiricalQuantile_coverage_ge {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤
      ChanceConstrained.sampleJCCRate
        (fun (_ : Fin 1) (_ : Unit) g ↦ score g - empiricalQuantileRadius hN score ξ ε) () ξ := by
  have hrate := empiricalQuantile_rate_ge hN score ξ hε
  rw [ChanceConstrained.sampleJCCRate_def]
  have hsum :
      (∑ i : Fin N,
        (ChanceConstrained.jointSatisfiedEvent
          (fun (_ : Fin 1) (_ : Unit) g ↦
            score g - empiricalQuantileRadius hN score ξ ε) ()).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ i)) =
        (#{i : Fin N | score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε} : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : score (ξ i) ≤ empiricalQuantileRadius hN score ξ ε
    · have hmem : ξ i ∈ ChanceConstrained.jointSatisfiedEvent
          (fun (_ : Fin 1) (_ : Unit) g ↦
            score g - empiricalQuantileRadius hN score ξ ε) () := by
        simp [hi]
      simp [hmem, hi]
    · have hnmem : ξ i ∉ ChanceConstrained.jointSatisfiedEvent
          (fun (_ : Fin 1) (_ : Unit) g ↦
            score g - empiricalQuantileRadius hN score ξ ε) () := by
        simp [hi]
      simp [hnmem, hi]
  rw [hsum, ← div_eq_inv_mul]
  exact hrate

/-- Empirical quantile calibration achieves `ChanceConstrained.IsSampleJCCFeasible`. -/
theorem isSampleJCCFeasible_empiricalQuantile {N : ℕ} (hN : 0 < N)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ChanceConstrained.IsSampleJCCFeasible
      (fun (_ : Fin 1) (_ : Unit) g ↦ score g - empiricalQuantileRadius hN score ξ ε)
      ξ ε () :=
  empiricalQuantile_coverage_ge hN score ξ hε

/-- Empirical finite measure coverage of the quantile-calibrated set `{g | score g ≤ τ}` when
`score` is measurable. -/
theorem empiricalFiniteMeasure_real_empiricalQuantile_ge {N : ℕ} (hN : 0 < N)
    {score : EuclideanSpace ℝ (Fin 2) → ℝ} (hscore : Measurable score)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2))).real
        {g | score g ≤ empiricalQuantileRadius hN score ξ ε} := by
  let gCon : Fin 1 → Unit → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ _ g ↦ score g - empiricalQuantileRadius hN score ξ ε
  have hset :
      {g | score g ≤ empiricalQuantileRadius hN score ξ ε} =
        ChanceConstrained.jointSatisfiedEvent gCon () := by
    ext g
    simp [gCon]
  have hm : MeasurableSet (ChanceConstrained.jointSatisfiedEvent gCon ()) :=
    ChanceConstrained.measurableSet_jointSatisfiedEvent gCon () fun _ ↦ hscore.sub measurable_const
  rw [hset, ChanceConstrained.empiricalFiniteMeasure_real_jointSatisfiedEvent_eq_sampleJCCRate
    gCon () ξ hm]
  exact empiricalQuantile_coverage_ge hN score ξ hε

end EmpiricalQuantile

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness: there exist strictly valid network parameters, a 4-sample
empirical probability measure `P` with genuine outage (`P.real {...} < 1`), a measurable HPR
rectangle `G`, and strictly positive powers `(pc, pd)` jointly inhabiting `IsValidParams`,
`hpr_chance_guarantee`, and `ChanceAllocationFeasible`. -/
theorem exists_nondegenerate_chanceAllocationFeasible :
    ∃ (prm : D2DNetworkParams) (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (G : Set (EuclideanSpace ℝ (Fin 2))) (pc pd : ℝ),
      IsProbabilityMeasure P ∧ IsValidParams prm ∧ MeasurableSet G ∧
        1 - prm.ε ≤ P.real G ∧ (∀ g ∈ G, 0 ≤ g 1) ∧
        (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ∧
        ChanceAllocationFeasible P prm pc pd ∧
        0 < pc ∧ 0 < pd ∧ 0 < prm.gdB ∧
        0 < cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ∧
        P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} < 1 := by
  let prm : D2DNetworkParams := ⟨1, 1, 2, 1 / 2, 1, 1, 4, 4, 1 / 4⟩
  let ξ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[2, 1 / 2], !₂[3, 1], !₂[5 / 2, 1 / 4], !₂[1 / 4, 2]]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2)))
  let G : Set (EuclideanSpace ℝ (Fin 2)) := {g | 2 ≤ g 0 ∧ 0 ≤ g 1 ∧ g 1 ≤ 1}
  have hprm : IsValidParams prm := by simp [prm]; norm_num
  have h0_cont : Continuous fun g : EuclideanSpace ℝ (Fin 2) ↦ g 0 := PiLp.continuous_apply 2 _ 0
  have h1_cont : Continuous fun g : EuclideanSpace ℝ (Fin 2) ↦ g 1 := PiLp.continuous_apply 2 _ 1
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = {g | 2 ≤ g 0} ∩ ({g | 0 ≤ g 1} ∩ {g | g 1 ≤ 1}) := by
      ext g; simp [G]
    rw [hG_eq]
    exact (measurableSet_le measurable_const h0_cont.measurable).inter
      ((measurableSet_le measurable_const h1_cont.measurable).inter
        (measurableSet_le h1_cont.measurable measurable_const))
  have h0_mem : ξ 0 ∈ G := by simp [G, ξ]; norm_num
  have h1_mem : ξ 1 ∈ G := by simp [G, ξ]; norm_num
  have h2_mem : ξ 2 ∈ G := by simp [G, ξ]; norm_num
  have h3_nmem : ξ 3 ∉ G := by simp [G, ξ]
  have hP_G : P.real G = 3 / 4 := by
    rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hG_meas, Fintype.card_fin,
      Fin.sum_univ_four, Set.indicator_of_mem h0_mem, Set.indicator_of_mem h1_mem,
      Set.indicator_of_mem h2_mem, Set.indicator_of_notMem h3_nmem]
    simp; norm_num
  have hG_prob : 1 - prm.ε ≤ P.real G := by rw [hP_G]; norm_num [prm]
  have hG1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ hg.2.1
  have hG_lin : ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin 2 2, g⟫_ℝ := by
    intro g hg
    rw [inner_powerVec_eq]
    dsimp [prm]
    linarith [hg.1, hg.2.2]
  have hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB 2 2 := by
    rw [cellularSinr_def]; dsimp [prm]; norm_num
  have hfeas : ChanceAllocationFeasible P prm 2 2 :=
    chanceAllocationFeasible_of_hpr hprm.σ2_pos hG_prob hc (by norm_num) (by norm_num [prm])
      (by norm_num) (by norm_num [prm]) hG1 hG_lin
  have hrate_pos : 0 < cellularRate prm.B prm.σ2 prm.gc prm.gdB 2 2 := by
    rw [cellularRate_def, cellularSinr_def]
    dsimp [prm]
    norm_num
    exact Real.logb_pos one_lt_two (by norm_num)
  have hsinr_meas : MeasurableSet {g | prm.γdMin ≤ d2dSinr prm.σ2 2 2 g} :=
    measurableSet_le measurable_const (measurable_d2dSinr prm.σ2 2 2)
  have h3_not_sinr : ξ 3 ∉ {g | prm.γdMin ≤ d2dSinr prm.σ2 2 2 g} := by
    simp only [Set.mem_ofPred_eq, d2dSinr_def, prm, ξ]
    norm_num
  have h012_sinr : ξ 0 ∈ {g | prm.γdMin ≤ d2dSinr prm.σ2 2 2 g} ∧
      ξ 1 ∈ {g | prm.γdMin ≤ d2dSinr prm.σ2 2 2 g} ∧
      ξ 2 ∈ {g | prm.γdMin ≤ d2dSinr prm.σ2 2 2 g} := by
    have hsub := hpr_subset_d2dSinr_of_pos_denom hprm.σ2_pos
      (fun g hg ↦ add_pos_of_pos_of_nonneg hprm.σ2_pos (mul_nonneg (by norm_num) (hG1 g hg))) hG_lin
    exact ⟨hsub h0_mem, hsub h1_mem, hsub h2_mem⟩
  have hsinr_lt_one : P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 2 2 g} < 1 := by
    rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hsinr_meas, Fintype.card_fin,
      Fin.sum_univ_four, Set.indicator_of_mem h012_sinr.1, Set.indicator_of_mem h012_sinr.2.1,
      Set.indicator_of_mem h012_sinr.2.2, Set.indicator_of_notMem h3_not_sinr]
    simp; norm_num
  exact ⟨prm, P, G, 2, 2, inferInstance, hprm, hG_meas, hG_prob, hG1, hG_lin, hfeas,
    by norm_num, by norm_num, by norm_num [prm], hrate_pos, hsinr_lt_one⟩

end NonVacuity

end Papers.arxiv_2105_08324

end
