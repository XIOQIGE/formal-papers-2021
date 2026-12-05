module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William G. Faris, "The SIR model of an
   epidemic", arXiv:2104.12029, https://arxiv.org/abs/2104.12029. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12029.SIRModel
public import Papers.arxiv_2104_12029.FinalSize
public import Papers.arxiv_2104_12029.PeakInfection
public import Papers.arxiv_2104_12029.SIModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fastest Increase of New Infections and the SIR-to-SI Limit

This module formalizes Section 6 ("The fastest increase of new infections") and the SIR-to-SI
asymptotic comparison from Section 7 of William G. Faris, *"The SIR model of an epidemic"*
(`arXiv:2104.12029v1`).

In rescaled time `τ = a * t`, the rate of new infections is `-dS/dτ = r₀ * S * I` and the net rate
of change of active infections is `dI/dτ = (r₀ * S - 1) * I`, satisfying `dI/dτ ≤ -dS/dτ` and
the universal AM-GM upper bound `-dS/dτ ≤ r₀ / 4` (or `-dS/dt ≤ b / 4` in physical time).
Differentiating a second time gives `d²S/dτ² = r₀ * S * I * (r₀ * I - (r₀ * S - 1))` and
`d²I/dτ² = I * ((r₀ * S - 1)² - r₀² * S * I)`. When `r₀ * (S₀ - I₀) > 1`, `-dS/dτ` increases
strictly up to a unique inflection time `τ_inf ∈ (0, τ*)` characterized by `r₀ * I = r₀ * S - 1`
(with value `S * (r₀ * S - 1)`) and decreases strictly thereafter.

Finally, fixing `b > 0` and `S₀ ∈ (0, 1)` and sending `a → 0⁺` (`r₀ = b / a → +∞`), the SIR
trajectory `(sirS b a S₀, sirI b a S₀)` converges uniformly on every compact interval `[0, T]`
to the logistic SI solution `(siSusceptible b tStar, siInfected b tStar)`, while diverging at
`t → +∞` (`0` vs `1`), demonstrating non-uniformity on `[0, ∞)`.

## Main declarations

* `IsRescaledSIRSolution.deriv_i_le_neg_deriv_s`, `neg_deriv_s_le_quarter`,
  `IsSIRSolution.neg_deriv_s_le_quarter_mul`: comparison between `dI/dτ` and `-dS/dτ` and the
  `r₀ / 4` and `b / 4` upper bounds.
* `IsRescaledSIRSolution.hasDerivAt_deriv_s`, `IsRescaledSIRSolution.hasDerivAt_deriv_i`,
  `IsRescaledSIRSolution.secondDeriv_s_neg_at_zero`,
  `IsRescaledSIRSolution.eventually_secondDeriv_s_pos`: second derivatives of `S` and `I` and sign
  change of `d²S/dτ²`.
* `inflectionCurve`, `existsUnique_inflectionSusceptible`,
  `IsRescaledSIRSolution.existsUnique_inflectionTime`,
  `IsRescaledSIRSolution.inflectionTime_lt_peakTime`,
  `IsRescaledSIRSolution.strictMonoOn_neg_deriv_s_Icc`,
  `IsRescaledSIRSolution.strictAntiOn_neg_deriv_s_Ici`,
  `IsRescaledSIRSolution.isMaxOn_neg_deriv_s_inflectionTime`,
  `IsRescaledSIRSolution.neg_deriv_s_at_inflectionTime`, and physical-time `IsSIRSolution`
  counterparts: existence, uniqueness, unimodality, and peak value of `-dS/dτ`.
* `sirR_le_mul_time`, `abs_sirI_sub_siInfected_le`, `tendsto_sirI_uniformOn_Icc`,
  `tendsto_sirS_uniformOn_Icc`, `sir_to_si_nonuniform_atTop`, `not_tendstoUniformlyOn_sirI_Ici`:
  uniform convergence on compact intervals `[0, T]` as `a → 0⁺` with `b` fixed and non-uniformity
  on `[0, ∞)`.

## Source correspondence

* Section 6: `deriv_i_le_neg_deriv_s`, `neg_deriv_s_le_quarter`, `hasDerivAt_deriv_s`,
  `hasDerivAt_deriv_i`, `inflectionCurve`, `existsUnique_inflectionSusceptible`,
  `existsUnique_inflectionTime`, unimodality of `-dS/dτ`, and `neg_deriv_s_at_inflectionTime`.
* Section 7 (asymptotic comparison): `sirR_le_mul_time`, `abs_sirI_sub_siInfected_le`,
  `tendsto_sirI_uniformOn_Icc`, `tendsto_sirS_uniformOn_Icc`, `sir_to_si_nonuniform_atTop`, and
  `not_tendstoUniformlyOn_sirI_Ici`.
-/

public section

namespace Papers.arxiv_2104_12029

open Filter Set Topology

/-! ### Comparison of `dI/dτ` with `-dS/dτ` and universal `r₀ / 4` and `b / 4` bounds -/

/-- Along a rescaled SIR solution for `τ ≥ 0` with `I τ ≥ 0`, the net rate of change of
infections `dI/dτ` is at most the rate of new infections `-dS/dτ`. -/
theorem IsRescaledSIRSolution.deriv_i_le_neg_deriv_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) (hI : 0 ≤ I τ) :
    deriv I τ ≤ -deriv S τ := by
  rw [(h.hasDerivAt_i hτ).deriv, (h.hasDerivAt_s hτ).deriv]
  nlinarith

/-- Along a rescaled SIR solution with `I₀ > 0`, `dI/dτ < -dS/dτ` strictly for all `τ ≥ 0`. -/
theorem IsRescaledSIRSolution.deriv_i_lt_neg_deriv_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hI₀ : 0 < I₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    deriv I τ < -deriv S τ := by
  rw [(h.hasDerivAt_i hτ).deriv, (h.hasDerivAt_s hτ).deriv]
  have hI : 0 < I τ := h.i_pos hI₀ hτ
  linarith

/-- Universal AM-GM bound `r₀ * S * I ≤ (1 / 4) * r₀` whenever `r₀ ≥ 0` and `0 ≤ S + I ≤ 1`. -/
theorem neg_deriv_s_le_quarter {r₀ S I : ℝ} (hr₀ : 0 ≤ r₀) (hnn : 0 ≤ S + I) (hsum : S + I ≤ 1) :
    r₀ * S * I ≤ (1 / 4) * r₀ := by
  have hSI : S * I ≤ 1 / 4 := by
    nlinarith [sq_nonneg (S - I), mul_nonneg (sub_nonneg.mpr hsum) (add_nonneg zero_le_one hnn)]
  calc
    r₀ * S * I = r₀ * (S * I) := by ring
    _ ≤ r₀ * (1 / 4) := mul_le_mul_of_nonneg_left hSI hr₀
    _ = (1 / 4) * r₀ := by ring

/-- Strict upper bound `r₀ * S * I < (1 / 4) * r₀` whenever `r₀ > 0`, `0 ≤ S + I`,
`S + I + R = 1`, and `0 < R`. -/
theorem neg_deriv_s_lt_quarter_of_r_pos {r₀ S I R : ℝ} (hr₀ : 0 < r₀) (hnn : 0 ≤ S + I)
    (hsum : S + I + R = 1) (hR : 0 < R) :
    r₀ * S * I < (1 / 4) * r₀ := by
  have hSI_lt : S + I < 1 := by linarith
  have hSI : S * I < 1 / 4 := by
    have hprod : 0 < (1 - (S + I)) * (1 + (S + I)) :=
      mul_pos (sub_pos.mpr hSI_lt) (add_pos_of_pos_of_nonneg zero_lt_one hnn)
    nlinarith [sq_nonneg (S - I)]
  calc
    r₀ * S * I = r₀ * (S * I) := by ring
    _ < r₀ * (1 / 4) := mul_lt_mul_of_pos_left hSI hr₀
    _ = (1 / 4) * r₀ := by ring

/-- Along a rescaled SIR solution with `r₀ ≥ 0`, `S₀ > 0`, `I₀ > 0`, and `S₀ + I₀ = 1`, the rate of
new infections satisfies `-dS/dτ = r₀ * S τ * I τ ≤ (1 / 4) * r₀` for all `τ ≥ 0`. -/
theorem IsRescaledSIRSolution.neg_deriv_s_le_quarter {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 ≤ r₀) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀)
    (hsum : S₀ + I₀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    r₀ * S τ * I τ ≤ (1 / 4) * r₀ := by
  have hnn : 0 ≤ S τ + I τ := add_nonneg (h.s_pos hS₀ hτ).le (h.i_pos hI₀ hτ).le
  have hSI : S τ + I τ ≤ 1 := by linarith [h.sum_eq_one hsum hτ, h.r_nonneg hI₀ hτ]
  exact Papers.arxiv_2104_12029.neg_deriv_s_le_quarter hr₀ hnn hSI

/-- Along a physical-time SIR solution with `b > 0`, `a > 0`, `S₀ > 0`, `I₀ > 0`, and `S₀ + I₀ = 1`,
the physical rate of new infections satisfies
`-dS/dt = b * S t * I t ≤ (1 / 4) * (b / a) * a = b / 4` for all `t ≥ 0`. -/
theorem IsSIRSolution.neg_deriv_s_le_quarter_mul {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀)
    (hsum : S₀ + I₀ = 1) {t : ℝ} (ht : 0 ≤ t) :
    b * S t * I t ≤ (1 / 4) * (b / a) * a ∧ b * S t * I t ≤ (1 / 4) * b := by
  have hnn : 0 ≤ S t + I t := add_nonneg (h.s_pos ha hS₀ ht).le (h.i_pos ha hI₀ ht).le
  have hSI : S t + I t ≤ 1 := by linarith [h.sum_eq_one hsum ht, h.r_nonneg ha hI₀ ht]
  have hbound : b * S t * I t ≤ (1 / 4) * b :=
    Papers.arxiv_2104_12029.neg_deriv_s_le_quarter hb.le hnn hSI
  have heq : (1 / 4) * (b / a) * a = (1 / 4) * b := by field_simp [ha.ne']
  exact ⟨heq ▸ hbound, hbound⟩

/-! ### Second derivatives of `S` and `I` -/

/-- Second derivative of `S` along a rescaled SIR solution for `τ ≥ 0`:
`d²S/dτ² = r₀ * S * I * (r₀ * I - (r₀ * S - 1))`. -/
theorem IsRescaledSIRSolution.hasDerivAt_deriv_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ -r₀ * S s * I s)
      (r₀ * S τ * I τ * (r₀ * I τ - (r₀ * S τ - 1))) τ := by
  have hS := h.hasDerivAt_s hτ
  have hI := h.hasDerivAt_i hτ
  have hd := (hS.const_mul (-r₀)).mul hI
  refine hd.congr_deriv ?_
  ring

/-- Derivative of the rate of new infections `-dS/dτ = r₀ * S * I` along a rescaled SIR solution
for `τ ≥ 0`: `d/dτ (r₀ * S * I) = r₀ * S * I * ((r₀ * S - 1) - r₀ * I)`. -/
theorem IsRescaledSIRSolution.hasDerivAt_neg_deriv_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ r₀ * S s * I s)
      (r₀ * S τ * I τ * ((r₀ * S τ - 1) - r₀ * I τ)) τ := by
  have hS := h.hasDerivAt_s hτ
  have hI := h.hasDerivAt_i hτ
  have hd := (hS.const_mul r₀).mul hI
  refine hd.congr_deriv ?_
  ring

/-- Second derivative of `I` along a rescaled SIR solution for `τ ≥ 0`:
`d²I/dτ² = I * ((r₀ * S - 1) ^ 2 - r₀ ^ 2 * S * I)`. -/
theorem IsRescaledSIRSolution.hasDerivAt_deriv_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ (r₀ * S s - 1) * I s)
      (I τ * ((r₀ * S τ - 1) ^ 2 - r₀ ^ 2 * S τ * I τ)) τ := by
  have hS := h.hasDerivAt_s hτ
  have hI := h.hasDerivAt_i hτ
  have hd := ((hS.const_mul r₀).sub_const 1).mul hI
  refine hd.congr_deriv ?_
  ring

/-- At `τ = 0`, `d²S/dτ² < 0` whenever `r₀ > 0`, `S₀ > 0`, `I₀ > 0`, and `1 < r₀ * (S₀ - I₀)`. -/
theorem IsRescaledSIRSolution.secondDeriv_s_neg_at_zero {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) (hthresh : 1 < r₀ * (S₀ - I₀)) :
    r₀ * S 0 * I 0 * (r₀ * I 0 - (r₀ * S 0 - 1)) < 0 := by
  rw [h.s_zero, h.i_zero]
  have hneg : r₀ * I₀ - (r₀ * S₀ - 1) < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hr₀ hS₀) hI₀) hneg

/-- For all `r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, the second derivative `d²S/dτ²` is
eventually strictly positive (`∃ T ≥ 0, ∀ τ ≥ T, 0 < r₀ * S τ * I τ * (r₀ * I τ - (r₀ * S τ - 1))`).
-/
theorem IsRescaledSIRSolution.eventually_secondDeriv_s_pos {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    ∃ T ≥ 0, ∀ τ ≥ T, 0 < r₀ * S τ * I τ * (r₀ * I τ - (r₀ * S τ - 1)) := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hlim : Tendsto (fun τ ↦ r₀ * I τ - (r₀ * S τ - 1)) atTop
      (𝓝 (r₀ * 0 - (r₀ * finalSusceptible r₀ S₀ - 1))) :=
    (tendsto_const_nhds.mul (h.tendsto_i_atTop hr₀ hS₀ hI₀)).sub
      ((tendsto_const_nhds.mul (h.tendsto_s_atTop hr₀ hS₀ hI₀)).sub tendsto_const_nhds)
  have hlim_pos : 0 < r₀ * 0 - (r₀ * finalSusceptible r₀ S₀ - 1) := by
    rcases le_or_gt (r₀ * S₀) 1 with hle | hgt
    · have hfin_lt : finalSusceptible r₀ S₀ < S₀ := by
        simpa [h.s_zero] using h.finalSusceptible_lt_s hr₀ hS₀ hI₀ le_rfl
      have hmul : r₀ * finalSusceptible r₀ S₀ < r₀ * S₀ := mul_lt_mul_of_pos_left hfin_lt hr₀
      linarith
    · have hfin_inv : finalSusceptible r₀ S₀ < 1 / r₀ := finalSusceptible_lt_inv hr₀ hS₀ hgt
      have hmul : r₀ * finalSusceptible r₀ S₀ < 1 := (lt_div_iff₀' hr₀).mp hfin_inv
      linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim (Ioi_mem_nhds hlim_pos))
  refine ⟨max T₀ 0, le_max_right T₀ 0, fun τ hτ ↦ ?_⟩
  have hτ_nonneg : 0 ≤ τ := (le_max_right T₀ 0).trans hτ
  have hτ_ge : T₀ ≤ τ := (le_max_left T₀ 0).trans hτ
  exact mul_pos (mul_pos (mul_pos hr₀ (h.s_pos hS₀.1 hτ_nonneg)) (h.i_pos hI₀_pos hτ_nonneg))
    (hT₀ τ hτ_ge)

/-! ### Inflection equation and unimodality of `-dS/dτ` -/

/-- Difference `r₀ * (1 - S + (1 / r₀) * log (S / S₀)) - (r₀ * S - 1)` between the two sides of
the inflection equation `r₀ * I = r₀ * S - 1` as a function of `S`. -/
@[expose] noncomputable def inflectionCurve (r₀ S₀ S : ℝ) : ℝ :=
  r₀ * (1 - S + (1 / r₀) * Real.log (S / S₀)) - (r₀ * S - 1)

/-- Unfolding lemma for `inflectionCurve`. -/
@[simp, grind =]
theorem inflectionCurve_def (r₀ S₀ S : ℝ) :
    inflectionCurve r₀ S₀ S =
      r₀ * (1 - S + (1 / r₀) * Real.log (S / S₀)) - (r₀ * S - 1) :=
  rfl

/-- Simplified expression for `inflectionCurve r₀ S₀ S` when `r₀ ≠ 0`. -/
theorem inflectionCurve_eq {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (S₀ S : ℝ) :
    inflectionCurve r₀ S₀ S = r₀ * (1 - 2 * S) + 1 + Real.log (S / S₀) := by
  rw [inflectionCurve_def]
  field_simp
  ring

/-- Continuity of `inflectionCurve r₀ S₀` on `(0, ∞)` when `S₀ > 0`. -/
theorem continuousOn_inflectionCurve (r₀ : ℝ) {S₀ : ℝ} (hS₀ : 0 < S₀) :
    ContinuousOn (inflectionCurve r₀ S₀) (Set.Ioi 0) := by
  intro S (hS : 0 < S)
  have hdiv : ContinuousAt (fun x : ℝ ↦ x / S₀) S :=
    ContinuousAt.div_const (continuousAt_id : ContinuousAt id S) S₀
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / S₀)) S :=
    ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / S₀) (x := S)
      (Real.continuousAt_log (div_pos hS hS₀).ne') hdiv
  have hinner : ContinuousAt
      (fun x : ℝ ↦ r₀ * (1 - x + (1 / r₀) * Real.log (x / S₀)) - (r₀ * x - 1)) S :=
    (continuousAt_const.mul
      ((continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul hlog))).sub
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)
  exact hinner.continuousWithinAt

private lemma hasDerivAt_inflectionCurve {r₀ S₀ S : ℝ} (hr₀ : r₀ ≠ 0) (hS₀ : 0 < S₀)
    (hS : 0 < S) :
    HasDerivAt (inflectionCurve r₀ S₀) ((1 - 2 * r₀ * S) / S) S := by
  have hev : inflectionCurve r₀ S₀ =ᶠ[𝓝 S]
      fun x ↦ r₀ * (1 - 2 * x) + 1 + Real.log (x / S₀) :=
    Filter.Eventually.of_forall (fun x ↦ inflectionCurve_eq hr₀ S₀ x)
  have hlin : HasDerivAt (fun x : ℝ ↦ r₀ * (1 - 2 * x) + 1) (-2 * r₀) S := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) S := by
      refine ((hasDerivAt_const S (1 : ℝ)).sub ((hasDerivAt_id S).const_mul 2)).congr_deriv ?_
      norm_num
    refine ((hd1.const_mul r₀).add_const 1).congr_deriv ?_
    ring
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / S₀)) (S⁻¹) S := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / S₀) (S₀⁻¹) S := by
      simpa using (hasDerivAt_id S).div_const S₀
    have hl := hdiv.log (div_pos hS hS₀).ne'
    refine hl.congr_deriv ?_
    have hS_ne : S ≠ 0 := hS.ne'
    have hS₀_ne : S₀ ≠ 0 := hS₀.ne'
    field_simp
  refine ((hlin.add hlog).congr_of_eventuallyEq hev).congr_deriv ?_
  have hS_ne : S ≠ 0 := hS.ne'
  field_simp
  ring

/-- For `r₀ > 0` and `S₀ > 0`, `inflectionCurve r₀ S₀` decreases strictly on `(1 / (2 * r₀), ∞)`.
-/
theorem strictAntiOn_inflectionCurve {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    StrictAntiOn (inflectionCurve r₀ S₀) (Set.Ioi (1 / (2 * r₀))) := by
  have hpos : 0 < 1 / (2 * r₀) := one_div_pos.mpr (by positivity)
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun S ↦ (1 - 2 * r₀ * S) / S) (convex_Ioi (1 / (2 * r₀)))
    ((continuousOn_inflectionCurve r₀ hS₀).mono (Ioi_subset_Ioi hpos.le))
    (fun S hS ↦ ?_) (fun S hS ↦ ?_)
  · rw [interior_Ioi] at hS
    exact (hasDerivAt_inflectionCurve hr₀.ne' hS₀ (hpos.trans hS)).hasDerivWithinAt
  · rw [interior_Ioi] at hS
    have hS_pos : 0 < S := hpos.trans hS
    have hmul : 1 < 2 * r₀ * S := by
      have h1 := (div_lt_iff₀' (by positivity : 0 < 2 * r₀)).mp hS
      linarith
    exact div_neg_of_neg_of_pos (sub_neg.mpr hmul) hS_pos

/-- Evaluation of `inflectionCurve r₀ S₀` at `1 / r₀` equals `r₀ * peakInfected r₀ S₀` for
`r₀ > 0`. -/
theorem inflectionCurve_at_inv {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) :
    inflectionCurve r₀ S₀ (1 / r₀) = r₀ * peakInfected r₀ S₀ := by
  rw [inflectionCurve_def, peakInfected_def]
  have hmul : r₀ * (1 / r₀) = 1 := mul_one_div_cancel hr₀.ne'
  have hdiv : (1 / r₀) / S₀ = 1 / (r₀ * S₀) := div_div 1 r₀ S₀
  rw [hmul, hdiv, sub_self, sub_zero]

/-- Evaluation of `inflectionCurve r₀ S₀` at `S₀` equals `r₀ * (1 - S₀) - (r₀ * S₀ - 1)` for
`S₀ > 0`. -/
theorem inflectionCurve_at_s₀ (r₀ : ℝ) {S₀ : ℝ} (hS₀ : 0 < S₀) :
    inflectionCurve r₀ S₀ S₀ = r₀ * (1 - S₀) - (r₀ * S₀ - 1) := by
  rw [inflectionCurve_def, div_self hS₀.ne', Real.log_one, mul_zero, add_zero]

/-- For `r₀ > 0`, `S₀ ∈ (0, 1)`, and `S ∈ [finalSusceptible r₀ S₀, min S₀ (1 / r₀)]`, the inflection
curve satisfies `0 < inflectionCurve r₀ S₀ S`. -/
theorem inflectionCurve_pos_of_le_inv {r₀ S₀ S : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hlo : finalSusceptible r₀ S₀ ≤ S) (hS_le : S ≤ S₀) (hhi : S ≤ 1 / r₀) :
    0 < inflectionCurve r₀ S₀ S := by
  have hfin_pos : 0 < finalSusceptible r₀ S₀ := finalSusceptible_pos hr₀ hS₀
  have hS_pos : 0 < S := hfin_pos.trans_le hlo
  have hmul_le : r₀ * S - 1 ≤ 0 := by
    have h1 : r₀ * S ≤ r₀ * (1 / r₀) := mul_le_mul_of_nonneg_left hhi hr₀.le
    rw [mul_one_div_cancel hr₀.ne'] at h1
    linarith
  rcases eq_or_lt_of_le hlo with rfl | hlt_fin
  · have hfin_inv : finalSusceptible r₀ S₀ < 1 / r₀ := by
      rcases le_or_gt (r₀ * S₀) 1 with hle | hgt
      · have hfin_lt : finalSusceptible r₀ S₀ < S₀ := by
          have hsol := isRescaledSIRSolution_sirRescaled hr₀ hS₀ rfl
          simpa [hsol.s_zero] using hsol.finalSusceptible_lt_s hr₀ hS₀ rfl le_rfl
        exact hfin_lt.trans_le ((le_div_iff₀' hr₀).mpr hle)
      · exact finalSusceptible_lt_inv hr₀ hS₀ hgt
    have hmul_lt : r₀ * finalSusceptible r₀ S₀ - 1 < 0 := by
      have h1 : r₀ * finalSusceptible r₀ S₀ < r₀ * (1 / r₀) :=
        mul_lt_mul_of_pos_left hfin_inv hr₀
      rw [mul_one_div_cancel hr₀.ne'] at h1
      linarith
    have hlog_eq : Real.log (finalSusceptible r₀ S₀ / S₀) = -r₀ * finalRemoved r₀ S₀ := by
      rw [finalSusceptible_eq_exp hr₀ hS₀, mul_div_cancel_left₀ _ hS₀.1.ne', Real.log_exp]
    have hzero : 1 - finalSusceptible r₀ S₀ +
        (1 / r₀) * Real.log (finalSusceptible r₀ S₀ / S₀) = 0 := by
      rw [hlog_eq, finalSusceptible_def]
      field_simp [hr₀.ne']
      ring
    rw [inflectionCurve_def, hzero, mul_zero, zero_sub]
    linarith
  · rcases eq_or_lt_of_le hS_le with hS_eq_s₀ | hS_lt_S₀
    · rw [hS_eq_s₀, inflectionCurve_at_s₀ r₀ hS₀.1]
      have hpos : 0 < r₀ * (1 - S₀) := mul_pos hr₀ (sub_pos.mpr hS₀.2)
      rw [hS_eq_s₀] at hmul_le
      linarith
    · have hsol := isRescaledSIRSolution_sirRescaled hr₀ hS₀ rfl
      have hI₀_pos : 0 < 1 - S₀ := sub_pos.mpr hS₀.2
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
        ((hsol.tendsto_s_atTop hr₀ hS₀ rfl) (Iio_mem_nhds hlt_fin))
      let T : ℝ := max T₀ 0
      have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
      have hST : sirRescaledS r₀ S₀ T < S := hT₀ T (le_max_left T₀ 0)
      have hcont : ContinuousOn (sirRescaledS r₀ S₀) (Set.Icc 0 T) :=
        hsol.continuousOn_s.mono Icc_subset_Ici_self
      obtain ⟨τ, hτ, hSτ⟩ := intermediate_value_Icc' hT_nonneg hcont
        ⟨hST.le, by rw [hsol.s_zero]; exact hS_lt_S₀.le⟩
      have hIτ : sirRescaledI r₀ S₀ τ = 1 - S + (1 / r₀) * Real.log (S / S₀) := by
        rw [← hSτ]
        exact hsol.i_eq_of_s hr₀.ne' hS₀.1 (add_sub_cancel S₀ 1) hτ.1
      have hI_pos : 0 < 1 - S + (1 / r₀) * Real.log (S / S₀) := by
        rw [← hIτ]
        exact hsol.i_pos hI₀_pos hτ.1
      rw [inflectionCurve_def]
      linarith [mul_pos hr₀ hI_pos]

/-- When `r₀ > 0`, `S₀ ∈ (0, 1)`, `I₀ = 1 - S₀`, and `1 < r₀ * (S₀ - I₀)`, the inflection
equation `r₀ * (1 - S + (1 / r₀) * log (S / S₀)) = r₀ * S - 1` has a unique solution
`S ∈ [finalSusceptible r₀ S₀, S₀]`, and this solution lies strictly in `(1 / r₀, S₀)`. -/
theorem existsUnique_inflectionSusceptible {r₀ S₀ I₀ : ℝ} (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) (hthresh : 1 < r₀ * (S₀ - I₀)) :
    ∃! S ∈ Set.Icc (finalSusceptible r₀ S₀) S₀,
      r₀ * (1 - S + (1 / r₀) * Real.log (S / S₀)) = r₀ * S - 1 := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hprod : 1 < r₀ * S₀ := by nlinarith
  have hinv_lt_s₀ : 1 / r₀ < S₀ := (div_lt_iff₀' hr₀).mpr hprod
  have hhalf_lt_inv : 1 / (2 * r₀) < 1 / r₀ :=
    one_div_lt_one_div_of_lt hr₀ (by linarith)
  have hfin_lt_inv : finalSusceptible r₀ S₀ < 1 / r₀ := finalSusceptible_lt_inv hr₀ hS₀ hprod
  have hval_inv : 0 < inflectionCurve r₀ S₀ (1 / r₀) := by
    rw [inflectionCurve_at_inv hr₀]
    exact mul_pos hr₀ (hI₀_pos.trans (by
      rw [hI₀]
      exact peakInfected_gt_i₀ hr₀ hS₀.1 hprod))
  have hval_s₀ : inflectionCurve r₀ S₀ S₀ < 0 := by
    rw [inflectionCurve_at_s₀ r₀ hS₀.1, ← hI₀]
    linarith
  have hcont : ContinuousOn (inflectionCurve r₀ S₀) (Set.Icc (1 / r₀) S₀) :=
    (continuousOn_inflectionCurve r₀ hS₀.1).mono
      (Icc_subset_Ioi_iff hinv_lt_s₀.le |>.mpr (one_div_pos.mpr hr₀))
  obtain ⟨S_inf, hS_mem, hS_eq⟩ := intermediate_value_Icc' hinv_lt_s₀.le hcont
    ⟨hval_s₀.le, hval_inv.le⟩
  have hinv_lt : 1 / r₀ < S_inf := by
    refine lt_of_le_of_ne hS_mem.1 ?_
    rintro rfl
    linarith
  have hlt_s₀ : S_inf < S₀ := by
    refine lt_of_le_of_ne hS_mem.2 ?_
    rintro rfl
    linarith
  have hmem_Icc : S_inf ∈ Set.Icc (finalSusceptible r₀ S₀) S₀ :=
    ⟨hfin_lt_inv.le.trans hS_mem.1, hS_mem.2⟩
  refine ⟨S_inf, ⟨hmem_Icc, sub_eq_zero.mp hS_eq⟩, ?_⟩
  rintro S' ⟨hS'_mem, hS'_eq⟩
  have hS'_zero : inflectionCurve r₀ S₀ S' = 0 := by
    rw [inflectionCurve_def, hS'_eq, sub_self]
  have hinv_lt_S' : 1 / r₀ < S' := by
    by_contra hle
    push Not at hle
    have hpos := inflectionCurve_pos_of_le_inv hr₀ hS₀ hS'_mem.1 hS'_mem.2 hle
    linarith
  have hanti := strictAntiOn_inflectionCurve hr₀ hS₀.1
  exact hanti.injOn (hhalf_lt_inv.trans hinv_lt_S') (hhalf_lt_inv.trans hinv_lt)
    (hS'_zero.trans hS_eq.symm)

/-- When `r₀ > 0`, `S₀ ∈ (0, 1)`, `I₀ = 1 - S₀`, and `1 < r₀ * (S₀ - I₀)`, there exists a unique
rescaled inflection time `τ_inf > 0` at which `r₀ * I τ_inf = r₀ * S τ_inf - 1` (equivalently
`d²S/dτ² = 0` at `τ_inf`). -/
theorem IsRescaledSIRSolution.existsUnique_inflectionTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) (hthresh : 1 < r₀ * (S₀ - I₀)) :
    ∃! τ_inf ∈ Set.Ioi (0 : ℝ), r₀ * I τ_inf = r₀ * S τ_inf - 1 := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hsum : S₀ + I₀ = 1 := by linarith
  have hprod : 1 < r₀ * S₀ := by nlinarith
  obtain ⟨S_inf, ⟨hS_Icc, hS_eq⟩, hS_uniq⟩ :=
    existsUnique_inflectionSusceptible hr₀ hS₀ hI₀ hthresh
  have hS_lt_s₀ : S_inf < S₀ := by
    refine lt_of_le_of_ne hS_Icc.2 ?_
    rintro rfl
    rw [div_self hS₀.1.ne', Real.log_one, mul_zero, add_zero, ← hI₀] at hS_eq
    linarith
  have hfin_lt_S : finalSusceptible r₀ S₀ < S_inf := by
    refine lt_of_le_of_ne hS_Icc.1 ?_
    rintro rfl
    have hpos := inflectionCurve_pos_of_le_inv hr₀ hS₀ le_rfl hS_Icc.2
      (finalSusceptible_lt_inv hr₀ hS₀ hprod).le
    rw [inflectionCurve_def] at hpos
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((h.tendsto_s_atTop hr₀ hS₀ hI₀) (Iio_mem_nhds hfin_lt_S))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hST : S T < S_inf := hT₀ T (le_max_left T₀ 1)
  have hcont : ContinuousOn S (Set.Icc 0 T) := h.continuousOn_s.mono Icc_subset_Ici_self
  obtain ⟨τ_inf, hτ_mem, hτ_S⟩ := intermediate_value_Icc' hT_pos.le hcont
    ⟨hST.le, by rw [h.s_zero]; exact hS_lt_s₀.le⟩
  have hτ_pos : 0 < τ_inf := by
    refine lt_of_le_of_ne hτ_mem.1 ?_
    rintro rfl
    rw [h.s_zero] at hτ_S
    linarith
  have hτ_eq : r₀ * I τ_inf = r₀ * S τ_inf - 1 := by
    rw [h.i_eq_of_s hr₀.ne' hS₀.1 hsum hτ_mem.1, hτ_S]
    exact hS_eq
  refine ⟨τ_inf, ⟨hτ_pos, hτ_eq⟩, ?_⟩
  rintro τ' ⟨hτ'_pos, hτ'_eq⟩
  have hS'_mem : S τ' ∈ Set.Icc (finalSusceptible r₀ S₀) S₀ :=
    ⟨(h.finalSusceptible_lt_s hr₀ hS₀ hI₀ hτ'_pos.le).le,
      h.s_le_s₀ hr₀ hS₀.1 hI₀_pos hτ'_pos.le⟩
  have hS'_curve : r₀ * (1 - S τ' + (1 / r₀) * Real.log (S τ' / S₀)) = r₀ * S τ' - 1 := by
    rw [← h.i_eq_of_s hr₀.ne' hS₀.1 hsum hτ'_pos.le]
    exact hτ'_eq
  have hS'_eq_S : S τ' = S_inf := hS_uniq (S τ') ⟨hS'_mem, hS'_curve⟩
  exact (h.strictAntiOn_s hr₀ hS₀.1 hI₀_pos).injOn hτ'_pos.le hτ_pos.le (hS'_eq_S.trans hτ_S.symm)

/-- The inflection time `τ_inf > 0` where `r₀ * I τ_inf = r₀ * S τ_inf - 1` occurs strictly before
the peak infection time `τStar > 0` where `r₀ * S τStar = 1`. -/
theorem IsRescaledSIRSolution.inflectionTime_lt_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {τ_inf τStar : ℝ} (hτ_inf : 0 ≤ τ_inf) (hτStar : 0 ≤ τStar)
    (hinf : r₀ * I τ_inf = r₀ * S τ_inf - 1) (hpeak : r₀ * S τStar = 1) :
    τ_inf < τStar := by
  have hI_pos : 0 < I τ_inf := h.i_pos hI₀ hτ_inf
  have hS_gt : S τStar < S τ_inf := by
    have h1 : 1 < r₀ * S τ_inf := by nlinarith
    rw [← hpeak] at h1
    exact lt_of_mul_lt_mul_left h1 hr₀.le
  by_contra hle
  push Not at hle
  have hS_le : S τ_inf ≤ S τStar :=
    (h.strictAntiOn_s hr₀ hS₀ hI₀).antitoneOn hτStar hτ_inf hle
  linarith

/-- Before the inflection time `τ_inf ≥ 0`, the rate of new infections `-dS/dτ = r₀ * S * I`
increases strictly on `[0, τ_inf]`. -/
theorem IsRescaledSIRSolution.strictMonoOn_neg_deriv_s_Icc {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {τ_inf : ℝ} (hτ : 0 ≤ τ_inf)
    (hinf : r₀ * I τ_inf = r₀ * S τ_inf - 1) :
    StrictMonoOn (fun τ ↦ r₀ * S τ * I τ) (Set.Icc 0 τ_inf) := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hsum : S₀ + I₀ = 1 := by linarith
  have hhalf_lt : 1 / (2 * r₀) < S τ_inf := by
    have hI_pos : 0 < I τ_inf := h.i_pos hI₀_pos hτ
    have h1 : 1 < r₀ * S τ_inf := by nlinarith
    have h2 : 1 < 2 * r₀ * S τ_inf := by linarith
    exact (div_lt_iff₀' (by positivity : 0 < 2 * r₀)).mpr h2
  have hcurve_inf : inflectionCurve r₀ S₀ (S τ_inf) = 0 := by
    rw [inflectionCurve_def, ← h.i_eq_of_s hr₀.ne' hS₀.1 hsum hτ]
    linarith
  have hcont : ContinuousOn (fun τ ↦ r₀ * S τ * I τ) (Set.Icc 0 τ_inf) :=
    (continuousOn_const.mul (h.continuousOn_s.mono Icc_subset_Ici_self)).mul
      (h.continuousOn_i.mono Icc_subset_Ici_self)
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun τ ↦ r₀ * S τ * I τ * ((r₀ * S τ - 1) - r₀ * I τ))
    (convex_Icc 0 τ_inf) hcont (fun τ hτ_int ↦ ?_) (fun τ hτ_int ↦ ?_)
  · rw [interior_Icc] at hτ_int
    exact (h.hasDerivAt_neg_deriv_s hτ_int.1.le).hasDerivWithinAt
  · rw [interior_Icc] at hτ_int
    have hS_gt : S τ_inf < S τ :=
      h.strictAntiOn_s hr₀ hS₀.1 hI₀_pos hτ_int.1.le (hτ_int.1.le.trans hτ_int.2.le) hτ_int.2
    have hcurve_lt : inflectionCurve r₀ S₀ (S τ) < 0 := by
      rw [← hcurve_inf]
      exact strictAntiOn_inflectionCurve hr₀ hS₀.1 hhalf_lt (hhalf_lt.trans hS_gt) hS_gt
    rw [inflectionCurve_def, ← h.i_eq_of_s hr₀.ne' hS₀.1 hsum hτ_int.1.le] at hcurve_lt
    exact mul_pos (mul_pos (mul_pos hr₀ (h.s_pos hS₀.1 hτ_int.1.le))
      (h.i_pos hI₀_pos hτ_int.1.le)) (by linarith)

/-- After the inflection time `τ_inf ≥ 0`, the rate of new infections `-dS/dτ = r₀ * S * I`
decreases strictly on `[τ_inf, ∞)`. -/
theorem IsRescaledSIRSolution.strictAntiOn_neg_deriv_s_Ici {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {τ_inf : ℝ} (hτ : 0 ≤ τ_inf)
    (hinf : r₀ * I τ_inf = r₀ * S τ_inf - 1) :
    StrictAntiOn (fun τ ↦ r₀ * S τ * I τ) (Set.Ici τ_inf) := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hsum : S₀ + I₀ = 1 := by linarith
  have hhalf_lt : 1 / (2 * r₀) < S τ_inf := by
    have hI_pos : 0 < I τ_inf := h.i_pos hI₀_pos hτ
    have h1 : 1 < r₀ * S τ_inf := by nlinarith
    have h2 : 1 < 2 * r₀ * S τ_inf := by linarith
    exact (div_lt_iff₀' (by positivity : 0 < 2 * r₀)).mpr h2
  have hcurve_inf : inflectionCurve r₀ S₀ (S τ_inf) = 0 := by
    rw [inflectionCurve_def, ← h.i_eq_of_s hr₀.ne' hS₀.1 hsum hτ]
    linarith
  have hcont : ContinuousOn (fun τ ↦ r₀ * S τ * I τ) (Set.Ici τ_inf) :=
    (continuousOn_const.mul (h.continuousOn_s.mono (Ici_subset_Ici.mpr hτ))).mul
      (h.continuousOn_i.mono (Ici_subset_Ici.mpr hτ))
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun τ ↦ r₀ * S τ * I τ * ((r₀ * S τ - 1) - r₀ * I τ))
    (convex_Ici τ_inf) hcont (fun τ hτ_int ↦ ?_) (fun τ hτ_int ↦ ?_)
  · rw [interior_Ici] at hτ_int
    exact (h.hasDerivAt_neg_deriv_s (hτ.trans hτ_int.le)).hasDerivWithinAt
  · rw [interior_Ici] at hτ_int
    have hτ_nn : 0 ≤ τ := hτ.trans hτ_int.le
    have hS_lt : S τ < S τ_inf := h.strictAntiOn_s hr₀ hS₀.1 hI₀_pos hτ hτ_nn hτ_int
    have hcurve_pos : 0 < inflectionCurve r₀ S₀ (S τ) := by
      rcases le_or_gt (S τ) (1 / r₀) with hle_inv | hgt_inv
      · exact inflectionCurve_pos_of_le_inv hr₀ hS₀
          (h.finalSusceptible_lt_s hr₀ hS₀ hI₀ hτ_nn).le
          (h.s_le_s₀ hr₀ hS₀.1 hI₀_pos hτ_nn) hle_inv
      · have hhalf_lt' : 1 / (2 * r₀) < S τ :=
          (one_div_lt_one_div_of_lt hr₀ (by linarith)).trans hgt_inv
        rw [← hcurve_inf]
        exact strictAntiOn_inflectionCurve hr₀ hS₀.1 hhalf_lt' hhalf_lt hS_lt
    rw [inflectionCurve_def, ← h.i_eq_of_s hr₀.ne' hS₀.1 hsum hτ_nn] at hcurve_pos
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hr₀ (h.s_pos hS₀.1 hτ_nn)) (h.i_pos hI₀_pos hτ_nn)) (by linarith)

/-- The inflection time `τ_inf ≥ 0` is a global maximizer of `-dS/dτ = r₀ * S * I` on `[0, ∞)`.
-/
theorem IsRescaledSIRSolution.isMaxOn_neg_deriv_s_inflectionTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {τ_inf : ℝ} (hτ : 0 ≤ τ_inf)
    (hinf : r₀ * I τ_inf = r₀ * S τ_inf - 1) :
    IsMaxOn (fun τ ↦ r₀ * S τ * I τ) (Set.Ici 0) τ_inf := by
  intro τ (hτ_nn : 0 ≤ τ)
  rcases le_total τ τ_inf with hle | hge
  · exact (h.strictMonoOn_neg_deriv_s_Icc hr₀ hS₀ hI₀ hτ hinf).monotoneOn
      ⟨hτ_nn, hle⟩ ⟨hτ, le_rfl⟩ hle
  · exact (h.strictAntiOn_neg_deriv_s_Ici hr₀ hS₀ hI₀ hτ hinf).antitoneOn le_rfl hge hge

/-- Value of `-dS/dτ` at the inflection time `τ_inf ≥ 0` equals `r₀ * S τ_inf * I τ_inf` and
`S τ_inf * (r₀ * S τ_inf - 1)`. -/
theorem IsRescaledSIRSolution.neg_deriv_s_at_inflectionTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ_inf : ℝ} (hτ : 0 ≤ τ_inf)
    (hinf : r₀ * I τ_inf = r₀ * S τ_inf - 1) :
    -deriv S τ_inf = r₀ * S τ_inf * I τ_inf ∧
      r₀ * S τ_inf * I τ_inf = S τ_inf * (r₀ * S τ_inf - 1) := by
  refine ⟨?_, ?_⟩
  · rw [(h.hasDerivAt_s hτ).deriv]
    ring
  · calc
      r₀ * S τ_inf * I τ_inf = S τ_inf * (r₀ * I τ_inf) := by ring
      _ = S τ_inf * (r₀ * S τ_inf - 1) := by rw [hinf]

/-- Physical-time existence and uniqueness of the inflection time `t_inf > 0` where
`(b / a) * I t_inf = (b / a) * S t_inf - 1` when `1 < (b / a) * (S₀ - I₀)`. -/
theorem IsSIRSolution.existsUnique_inflectionTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀)
    (hthresh : 1 < (b / a) * (S₀ - I₀)) :
    ∃! t_inf ∈ Set.Ioi (0 : ℝ), (b / a) * I t_inf = (b / a) * S t_inf - 1 := by
  obtain ⟨τ_inf, ⟨hτ_pos, hτ_inf⟩, hτ_uniq⟩ :=
    (h.rescaled ha).existsUnique_inflectionTime (div_pos hb ha) hS₀ hI₀ hthresh
  refine ⟨τ_inf / a, ⟨div_pos hτ_pos ha, hτ_inf⟩, ?_⟩
  rintro t_inf ⟨ht_pos, ht_inf⟩
  have hres_eq := hτ_uniq (a * t_inf) ⟨mul_pos ha ht_pos, by simpa [mul_div_cancel_left₀ _ ha.ne']⟩
  exact (eq_div_iff ha.ne').mpr (by linarith)

/-- In physical time, `t_inf ≥ 0` with `(b / a) * I t_inf = (b / a) * S t_inf - 1` maximizes
`-dS/dt = b * S * I` on `[0, ∞)` with value `a * S t_inf * ((b / a) * S t_inf - 1)`. -/
theorem IsSIRSolution.isMaxOn_neg_deriv_s_inflectionTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {t_inf : ℝ} (ht : 0 ≤ t_inf)
    (hinf : (b / a) * I t_inf = (b / a) * S t_inf - 1) :
    IsMaxOn (fun t ↦ b * S t * I t) (Set.Ici 0) t_inf ∧
      b * S t_inf * I t_inf = a * S t_inf * ((b / a) * S t_inf - 1) := by
  have hres := (h.rescaled ha).isMaxOn_neg_deriv_s_inflectionTime (div_pos hb ha) hS₀ hI₀
    (mul_nonneg ha.le ht) (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hinf)
  refine ⟨fun t (ht_nn : 0 ≤ t) ↦ ?_, ?_⟩
  · have hsub : (b / a) * S (a * t / a) * I (a * t / a) ≤
        (b / a) * S (a * t_inf / a) * I (a * t_inf / a) := hres (mul_nonneg ha.le ht_nn)
    simp only [mul_div_cancel_left₀ _ ha.ne'] at hsub
    have h1 : b * S t * I t = (b / a * S t * I t) * a := by field_simp [ha.ne']
    have h2 : b * S t_inf * I t_inf = (b / a * S t_inf * I t_inf) * a := by field_simp [ha.ne']
    change b * S t * I t ≤ b * S t_inf * I t_inf
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hsub ha.le
  · calc
      b * S t_inf * I t_inf = a * (S t_inf * ((b / a) * I t_inf)) := by field_simp [ha.ne']
      _ = a * S t_inf * ((b / a) * S t_inf - 1) := by rw [hinf]; ring

/-! ### SIR-to-SI asymptotic comparison as `a → 0⁺` with `b > 0` fixed -/

/-- For `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `t ≥ 0`, the removed proportion satisfies
`0 ≤ sirR b a S₀ t ≤ a * t`. -/
theorem sirR_le_mul_time {b a S₀ : ℝ} (hb : 0 < b) (ha : 0 < a) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sirR b a S₀ t ∧ sirR b a S₀ t ≤ a * t := by
  have hsol := isSIRSolution_sir hb ha hS₀ rfl
  have hI₀_pos : 0 < 1 - S₀ := sub_pos.mpr hS₀.2
  have hR_nn : 0 ≤ sirR b a S₀ t := hsol.r_nonneg ha hI₀_pos ht
  refine ⟨hR_nn, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [sirR_apply]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (sirR b a S₀)
      (fun s ↦ a * sirI b a S₀ s) ht_pos
      (hsol.continuousOn_r.mono Icc_subset_Ici_self)
      (fun s hs ↦ hsol.hasDerivAt_r hs.1.le)
    have hIc_le : sirI b a S₀ c ≤ 1 := by
      linarith [hsol.sum_eq_one (add_sub_cancel S₀ 1) hc.1.le,
        hsol.s_pos ha hS₀.1 hc.1.le, hsol.r_nonneg ha hI₀_pos hc.1.le]
    have h0 : sirR b a S₀ 0 = 0 := hsol.r_zero
    rw [h0, sub_zero, sub_zero] at hslope
    have hdiff : sirR b a S₀ t = a * sirI b a S₀ c * t :=
      (div_eq_iff ht_pos.ne').mp hslope.symm
    calc
      sirR b a S₀ t = a * sirI b a S₀ c * t := hdiff
      _ ≤ a * 1 * t := by gcongr
      _ = a * t := by ring

/-- Explicit Gronwall error bound on `[0, T]` between `sirI b a S₀` and the logistic SI solution
`siInfected b tStar` with `tStar = -(1 / b) * log ((1 - S₀) / S₀)` for `b > 0`, `a > 0`,
`S₀ ∈ (0, 1)`, and `T ≥ 0`. -/
theorem abs_sirI_sub_siInfected_le {b a S₀ T : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |sirI b a S₀ t - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t| ≤
      a * (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T) := by
  set I₀ : ℝ := 1 - S₀
  have hI₀_mem : I₀ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hS₀.2, by dsimp [I₀]; linarith [hS₀.1]⟩
  have h1I₀ : 1 - I₀ = S₀ := by dsimp [I₀]; ring
  set tStar : ℝ := -(1 / b) * Real.log (I₀ / (1 - I₀))
  have htStar_eq : tStar = -(1 / b) * Real.log ((1 - S₀) / S₀) := by
    dsimp [tStar]
    rw [h1I₀]
  rw [← htStar_eq]
  have hsir := isSIRSolution_sir hb ha hS₀ rfl
  have hsi := isSISolution_si b tStar
  let u : ℝ → ℝ := fun s ↦ sirI b a S₀ s - siInfected b tStar s
  have hu0 : u 0 = 0 := by
    change sirI b a S₀ 0 - siInfected b tStar 0 = 0
    have hsir0 : sirI b a S₀ 0 = I₀ := hsir.i_zero
    rw [hsir0, siInfected_at_zero_of_log hb.ne' hI₀_mem, sub_self]
  set C : ℝ := a ^ 2 * (b * T + 1) ^ 2 / (3 * b)
  have hC_nn : 0 ≤ C := by positivity
  let E : ℝ → ℝ := fun s ↦ Real.exp (-6 * b * s) * (u s) ^ 2 - C * s
  have hE0 : E 0 = 0 := by simp [E, hu0]
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := by
    have hu_c : ContinuousOn u (Set.Icc 0 T) :=
      (hsir.continuousOn_i.mono Icc_subset_Ici_self).sub
        (hsi.continuous_infected.continuousOn)
    have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (-6 * b * s)) := by fun_prop
    exact (hexp_c.continuousOn.mul (hu_c.pow 2)).sub (continuousOn_const.mul continuousOn_id)
  have hE_deriv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt E
        (Real.exp (-6 * b * s) * (2 * u s *
          (b * sirS b a S₀ s * sirI b a S₀ s - a * sirI b a S₀ s -
            b * siSusceptible b tStar s * siInfected b tStar s) -
          6 * b * (u s) ^ 2) - C) s := by
    intro s hs
    have hs_nn : 0 ≤ s := hs.1.le
    have hu_d : HasDerivAt u
        (b * sirS b a S₀ s * sirI b a S₀ s - a * sirI b a S₀ s -
          b * siSusceptible b tStar s * siInfected b tStar s) s :=
      (hsir.hasDerivAt_i hs_nn).sub (hsi.hasDerivAt_infected s)
    have hu2 : HasDerivAt (fun x : ℝ ↦ (u x) ^ 2)
        (2 * u s * (b * sirS b a S₀ s * sirI b a S₀ s - a * sirI b a S₀ s -
          b * siSusceptible b tStar s * siInfected b tStar s)) s := by
      refine (hu_d.pow 2).congr_deriv ?_
      ring
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp (-6 * b * x))
        (Real.exp (-6 * b * s) * (-6 * b)) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -6 * b * x) (-6 * b) s := by
        simpa using (hasDerivAt_id s).const_mul (-6 * b)
      exact hlin.exp
    have hprod_d := hexp_d.mul hu2
    have hlinC : HasDerivAt (fun x : ℝ ↦ C * x) C s := by
      simpa using (hasDerivAt_id s).const_mul C
    refine (hprod_d.sub hlinC).congr_deriv ?_
    ring
  have hE_nonpos : ∀ s ∈ Set.Ioo 0 T,
      Real.exp (-6 * b * s) * (2 * u s *
        (b * sirS b a S₀ s * sirI b a S₀ s - a * sirI b a S₀ s -
          b * siSusceptible b tStar s * siInfected b tStar s) -
        6 * b * (u s) ^ 2) - C ≤ 0 := by
    intro s hs
    have hs_nn : 0 ≤ s := hs.1.le
    have hS_sir : sirS b a S₀ s = 1 - sirI b a S₀ s - sirR b a S₀ s := by
      linarith [hsir.sum_eq_one (add_sub_cancel S₀ 1) hs_nn]
    have hS_si : siSusceptible b tStar s = 1 - siInfected b tStar s :=
      siSusceptible_eq_one_sub b tStar s
    have hI_sir_nn : 0 ≤ sirI b a S₀ s := (hsir.i_pos ha hI₀_mem.1 hs_nn).le
    have hI_sir_le : sirI b a S₀ s ≤ 1 := by
      linarith [hsir.sum_eq_one (add_sub_cancel S₀ 1) hs_nn,
        hsir.s_pos ha hS₀.1 hs_nn, hsir.r_nonneg ha hI₀_mem.1 hs_nn]
    have hI_si_mem := siInfected_mem_Ioo b tStar s
    have hR_le : sirR b a S₀ s ≤ a * T :=
      (sirR_le_mul_time hb ha hS₀ hs_nn).2.trans (mul_le_mul_of_nonneg_left hs.2.le ha.le)
    have hR_nn : 0 ≤ sirR b a S₀ s := (sirR_le_mul_time hb ha hS₀ hs_nn).1
    have hudiff : b * sirS b a S₀ s * sirI b a S₀ s - a * sirI b a S₀ s -
        b * siSusceptible b tStar s * siInfected b tStar s =
        b * (1 - sirI b a S₀ s - siInfected b tStar s) * u s -
          (b * sirR b a S₀ s + a) * sirI b a S₀ s := by
      rw [hS_sir, hS_si]
      dsimp [u]
      ring
    have habs_fac : |1 - sirI b a S₀ s - siInfected b tStar s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hI_si_mem.1, hI_si_mem.2]
    have hpert_nn : 0 ≤ (b * sirR b a S₀ s + a) * sirI b a S₀ s := by positivity
    have hpert_le : (b * sirR b a S₀ s + a) * sirI b a S₀ s ≤ a * (b * T + 1) := by
      calc
        (b * sirR b a S₀ s + a) * sirI b a S₀ s
          ≤ (b * (a * T) + a) * 1 := by gcongr
        _ = a * (b * T + 1) := by ring
    have hterm1 : 2 * u s * (b * (1 - sirI b a S₀ s - siInfected b tStar s) * u s) ≤
        2 * b * (u s) ^ 2 := by
      have h1 : 2 * u s * (b * (1 - sirI b a S₀ s - siInfected b tStar s) * u s) =
          2 * b * (1 - sirI b a S₀ s - siInfected b tStar s) * (u s) ^ 2 := by ring
      rw [h1]
      have hle1 : 1 - sirI b a S₀ s - siInfected b tStar s ≤ 1 := (abs_le.mp habs_fac).2
      have hmul : 2 * b * (1 - sirI b a S₀ s - siInfected b tStar s) ≤ 2 * b * 1 :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
      nlinarith [sq_nonneg (u s)]
    have hterm2 : -2 * u s * ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ≤
        3 * b * (u s) ^ 2 + C := by
      have hsq : 0 ≤ (Real.sqrt (3 * b) * |u s| -
          ((b * sirR b a S₀ s + a) * sirI b a S₀ s) / Real.sqrt (3 * b)) ^ 2 := sq_nonneg _
      have h3b_pos : 0 < 3 * b := by positivity
      have hsqrt_sq : Real.sqrt (3 * b) ^ 2 = 3 * b := Real.sq_sqrt h3b_pos.le
      have hsqrt_ne : Real.sqrt (3 * b) ≠ 0 := Real.sqrt_ne_zero'.mpr h3b_pos
      have hcross : 2 * |u s| * ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ≤
          3 * b * (u s) ^ 2 + ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ^ 2 / (3 * b) := by
        have hcalc : (Real.sqrt (3 * b) * |u s| -
            ((b * sirR b a S₀ s + a) * sirI b a S₀ s) / Real.sqrt (3 * b)) ^ 2 =
            3 * b * (u s) ^ 2 - 2 * |u s| * ((b * sirR b a S₀ s + a) * sirI b a S₀ s) +
              ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ^ 2 / (3 * b) := by
          calc
            (Real.sqrt (3 * b) * |u s| -
                ((b * sirR b a S₀ s + a) * sirI b a S₀ s) / Real.sqrt (3 * b)) ^ 2
              = Real.sqrt (3 * b) ^ 2 * |u s| ^ 2 -
                  2 * (Real.sqrt (3 * b) *
                    (((b * sirR b a S₀ s + a) * sirI b a S₀ s) / Real.sqrt (3 * b))) * |u s| +
                  ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ^ 2 / Real.sqrt (3 * b) ^ 2 := by ring
            _ = 3 * b * (u s) ^ 2 - 2 * |u s| * ((b * sirR b a S₀ s + a) * sirI b a S₀ s) +
                  ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ^ 2 / (3 * b) := by
                rw [hsqrt_sq, sq_abs, mul_div_cancel₀ _ hsqrt_ne]
                ring
        linarith
      have hsq_le : ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ^ 2 / (3 * b) ≤ C := by
        dsimp [C]
        have hsq_eq : (a * (b * T + 1)) ^ 2 = a ^ 2 * (b * T + 1) ^ 2 := by ring
        rw [← hsq_eq]
        exact div_le_div_of_nonneg_right ((sq_le_sq₀ hpert_nn (by positivity)).mpr hpert_le)
          (by positivity)
      have hneg_le : -2 * u s * ((b * sirR b a S₀ s + a) * sirI b a S₀ s) ≤
          2 * |u s| * ((b * sirR b a S₀ s + a) * sirI b a S₀ s) := by
        have habs_u : -u s ≤ |u s| := neg_le_abs (u s)
        nlinarith
      linarith
    have hbrack : 2 * u s *
        (b * sirS b a S₀ s * sirI b a S₀ s - a * sirI b a S₀ s -
          b * siSusceptible b tStar s * siInfected b tStar s) -
        6 * b * (u s) ^ 2 ≤ C := by
      rw [hudiff]
      have hsplit : 2 * u s * (b * (1 - sirI b a S₀ s - siInfected b tStar s) * u s -
          (b * sirR b a S₀ s + a) * sirI b a S₀ s) =
          2 * u s * (b * (1 - sirI b a S₀ s - siInfected b tStar s) * u s) +
            (-2 * u s * ((b * sirR b a S₀ s + a) * sirI b a S₀ s)) := by ring
      rw [hsplit]
      have hbu_nn : 0 ≤ b * (u s) ^ 2 := by positivity
      linarith
    have hexp_le_one : Real.exp (-6 * b * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    nlinarith [Real.exp_pos (-6 * b * s)]
  have hEt_le : E t ≤ 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hE0.le
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E _ ht_pos
        (hE_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hE_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hc_nonpos := hE_nonpos c ⟨hc.1, hc.2.trans_le ht.2⟩
      rw [hE0, sub_zero, sub_zero] at hslope
      have hdiv : E t / t ≤ 0 := hslope ▸ hc_nonpos
      have h1 := (div_le_iff₀ ht_pos).mp hdiv
      linarith
  have hu_sq : (u t) ^ 2 ≤ C * T * Real.exp (6 * b * T) := by
    dsimp [E] at hEt_le
    have h1 : Real.exp (-6 * b * t) * (u t) ^ 2 ≤ C * T := by
      nlinarith [ht.2]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (6 * b * t)).le
    have hexp_cancel : Real.exp (6 * b * t) * (Real.exp (-6 * b * t) * (u t) ^ 2) = (u t) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 6 * b * t + -6 * b * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hexp_cancel, mul_comm (Real.exp (6 * b * t)) (C * T)] at hmul
    have hexp_mon : Real.exp (6 * b * t) ≤ Real.exp (6 * b * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    exact hmul.trans (mul_le_mul_of_nonneg_left hexp_mon (by positivity : 0 ≤ C * T))
  have hrhs_nn : 0 ≤ a * (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T) := by
    positivity
  have hrhs_sq : (a * (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T)) ^ 2 =
      C * T * Real.exp (6 * b * T) := by
    have hsqrt_sq : Real.sqrt (T / (3 * b)) ^ 2 = T / (3 * b) := Real.sq_sqrt (by positivity)
    have hexp_sq : Real.exp (3 * b * T) ^ 2 = Real.exp (6 * b * T) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    dsimp [C]
    calc
      (a * (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T)) ^ 2
        = a ^ 2 * (b * T + 1) ^ 2 * Real.sqrt (T / (3 * b)) ^ 2 * Real.exp (3 * b * T) ^ 2 := by
          ring
      _ = a ^ 2 * (b * T + 1) ^ 2 * (T / (3 * b)) * Real.exp (6 * b * T) := by
          rw [hsqrt_sq, hexp_sq]
      _ = a ^ 2 * (b * T + 1) ^ 2 / (3 * b) * T * Real.exp (6 * b * T) := by ring
  rw [← Real.sqrt_sq_eq_abs]
  calc
    Real.sqrt ((u t) ^ 2) ≤ Real.sqrt (C * T * Real.exp (6 * b * T)) := Real.sqrt_le_sqrt hu_sq
    _ = Real.sqrt ((a * (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T)) ^ 2) := by
        rw [hrhs_sq]
    _ = a * (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T) :=
        Real.sqrt_sq hrhs_nn

/-- For fixed `b > 0`, `S₀ ∈ (0, 1)`, and `T ≥ 0`, `sirI b a S₀` converges uniformly on `[0, T]`
to `siInfected b (-(1 / b) * log ((1 - S₀) / S₀))` as `a → 0⁺`. -/
theorem tendsto_sirI_uniformOn_Icc {b S₀ T : ℝ} (hb : 0 < b) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun a ↦ sirI b a S₀)
      (siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀))) (𝓝[>] 0) (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K : ℝ := (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T) + 1
  have hK : 0 < K := by positivity
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT (div_pos hε hK)) ?_
  intro a ha t ht
  rw [Real.dist_eq, abs_sub_comm]
  have hbound := abs_sirI_sub_siInfected_le hb ha.1 hS₀ hT ht
  have ha_lt : a * ((b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T)) < ε := by
    have h1 : a < ε / K := ha.2
    have h2 : a * K < ε := (lt_div_iff₀ hK).mp h1
    nlinarith [ha.1, show 0 ≤ (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T) by
      positivity]
  linarith

/-- For fixed `b > 0`, `S₀ ∈ (0, 1)`, and `T ≥ 0`, `sirS b a S₀` converges uniformly on `[0, T]`
to `siSusceptible b (-(1 / b) * log ((1 - S₀) / S₀))` as `a → 0⁺`. -/
theorem tendsto_sirS_uniformOn_Icc {b S₀ T : ℝ} (hb : 0 < b) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun a ↦ sirS b a S₀)
      (siSusceptible b (-(1 / b) * Real.log ((1 - S₀) / S₀))) (𝓝[>] 0) (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K : ℝ := (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T) + T + 1
  have hK : 0 < K := by positivity
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT (div_pos hε hK)) ?_
  intro a ha t ht
  rw [Real.dist_eq, abs_sub_comm]
  have hsir := isSIRSolution_sir hb ha.1 hS₀ rfl
  have hsum : sirS b a S₀ t = 1 - sirI b a S₀ t - sirR b a S₀ t := by
    linarith [hsir.sum_eq_one (add_sub_cancel S₀ 1) ht.1]
  have hsi_eq : siSusceptible b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t =
      1 - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t :=
    siSusceptible_eq_one_sub _ _ _
  have hR_le : sirR b a S₀ t ≤ a * T :=
    (sirR_le_mul_time hb ha.1 hS₀ ht.1).2.trans (mul_le_mul_of_nonneg_left ht.2 ha.1.le)
  have hR_nn : 0 ≤ sirR b a S₀ t := (sirR_le_mul_time hb ha.1 hS₀ ht.1).1
  have hI_le := abs_sirI_sub_siInfected_le hb ha.1 hS₀ hT ht
  have hdiff : |sirS b a S₀ t - siSusceptible b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t| ≤
      |sirI b a S₀ t - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t| + sirR b a S₀ t := by
    rw [hsum, hsi_eq]
    have h1 : 1 - sirI b a S₀ t - sirR b a S₀ t -
        (1 - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t) =
        -(sirI b a S₀ t - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t) -
          sirR b a S₀ t := by ring
    rw [h1]
    calc
      |-(sirI b a S₀ t - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t) -
          sirR b a S₀ t|
        ≤ |-(sirI b a S₀ t - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t)| +
            |-sirR b a S₀ t| := abs_add_le _ _
      _ = |sirI b a S₀ t - siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t| +
            sirR b a S₀ t := by
          rw [abs_neg, abs_neg, abs_of_nonneg hR_nn]
  have ha_lt : a * K < ε := (lt_div_iff₀ hK).mp ha.2
  nlinarith [ha.1, show 0 ≤ (b * T + 1) * Real.sqrt (T / (3 * b)) * Real.exp (3 * b * T) by
    positivity]

/-- Non-uniformity of the SIR-to-SI limit on `[0, ∞)`: for every `a > 0`, `sirI b a S₀ t → 0` as
`t → ∞`, whereas for `a = 0` (`siInfected`), `siInfected b tStar t → 1` as `t → ∞`. -/
theorem sir_to_si_nonuniform_atTop {b S₀ : ℝ} (hb : 0 < b) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    (∀ a > 0, Tendsto (sirI b a S₀) atTop (𝓝 0)) ∧
      Tendsto (siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀))) atTop (𝓝 1) :=
  ⟨fun _ ha ↦ (isSIRSolution_sir hb ha hS₀ rfl).tendsto_i_atTop hb ha hS₀ rfl,
    tendsto_siInfected_atTop hb _⟩

/-- For fixed `b > 0` and `S₀ ∈ (0, 1)`, `sirI b a S₀` does NOT converge uniformly on `[0, ∞)` to
`siInfected b (-(1 / b) * log ((1 - S₀) / S₀))` as `a → 0⁺`. -/
theorem not_tendstoUniformlyOn_sirI_Ici {b S₀ : ℝ} (hb : 0 < b) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    ¬ TendstoUniformlyOn (fun a ↦ sirI b a S₀)
      (siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀))) (𝓝[>] 0) (Set.Ici 0) := by
  intro hunif
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hev := hunif (1 / 2) (by norm_num)
  obtain ⟨a, ha_dist, ha_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨hlim_sir, hlim_si⟩ := sir_to_si_nonuniform_atTop hb hS₀
  have hev_sir : ∀ᶠ t in atTop, sirI b a S₀ t < 1 / 4 :=
    (hlim_sir a ha_pos) (Iio_mem_nhds (by norm_num))
  have hev_si : ∀ᶠ t in atTop, 3 / 4 < siInfected b (-(1 / b) * Real.log ((1 - S₀) / S₀)) t :=
    hlim_si (Ioi_mem_nhds (by norm_num))
  obtain ⟨t, ht_nn, ht_sir, ht_si⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hev_sir.and hev_si)).exists
  have hdist := ha_dist t ht_nn
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

end Papers.arxiv_2104_12029
