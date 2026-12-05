module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wörz, Jan-Hendrik Lorenz, "Evidence
   for Long-Tails in SLS Algorithms", arXiv:2107.00378, https://arxiv.org/abs/2107.00378.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00378.RestartCriteria
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Hazard
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Hazard

/-!
# Hazard Rate Characterization, Long-Tailed Restarts, and Lognormal Corollaries

This module formalizes the remaining main results of Florian Wörz and Jan-Hendrik Lorenz,
*Evidence for Long-Tails in SLS Algorithms* (`arXiv:2107.00378`), covering Section 4
(`main.tex:948`), Section 5 (`main.tex:1034-1118`), and the Appendix (`main.tex:1147-1206`),
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2107_00378.survivalFunction_eq_exp_neg_integral_hazardRate`
  (Equation ``, `main.tex:1170`):
  `1 - F(x) = exp (-∫ t in 0..x, r(t))`.
* `Papers.arxiv_2107_00378.isLongTailed_tfae_of_tendsto_hazardRate`,
  `Papers.arxiv_2107_00378.isLongTailed_tfae_of_tendsto_hazardRate_real`
  (Appendix Lemma `` restated in stronger form, `main.tex:1155-1206`):
  three-way equivalence between `IsLongTailed μ`,
  `∀ y > 0, lim_{x → ∞} ∫ t in x..(x + y), r(t) = 0`, and `lim_{t → ∞} r(t) = 0`.
* `Papers.arxiv_2107_00378.isLongTailed_iff_tendsto_hazardRate_zero`,
  `Papers.arxiv_2107_00378.isLongTailedRV_iff_tendsto_hazardRate_zero`
  (Lemma `` / ``, `main.tex:1048-1053`).
* `Papers.arxiv_2107_00378.hasDerivAt_restartRatioReal_sub_id`,
  `Papers.arxiv_2107_00378.tendsto_deriv_restartRatioReal_sub_id_atTop`
  (Equation ``, `main.tex:1084-1099`): derivative formula
  `(R(p, X) - p)' = (1 - p) / (E[X] * f(Q(p))) - 1` and its divergence to `+∞` as `p → 1⁻`.
* `Papers.arxiv_2107_00378.restartsUseful_of_expectedRuntime_eq_top`,
  `Papers.arxiv_2107_00378.restartsUseful_of_isLongTailed`,
  `Papers.arxiv_2107_00378.restartsUsefulRV_of_isLongTailed`
  (Theorem ``, `main.tex:1063-1108`, and Corollary of the Weak
  Conjecture, `main.tex:1113-1117`): restarts are useful for every positive long-tailed random
  variable (strictly generalizing the paper's theorem by removing the auxiliary PDF continuity
  and limit-existence hypotheses).
* `Papers.arxiv_2107_00378.isLongTailed_logNormalMeasure`,
  `Papers.arxiv_2107_00378.isLongTailed_threeParamLogNormalMeasure`,
  `Papers.arxiv_2107_00378.isLongTailed_of_isThreeParamLogNormal`,
  `Papers.arxiv_2107_00378.exists_isLongTailed_not_isThreeParamLogNormal`,
  `Papers.arxiv_2107_00378.restartsUseful_threeParamLogNormalMeasure`,
  `Papers.arxiv_2107_00378.restartsUsefulRV_of_isThreeParamLogNormal`
  (`main.tex:243, 948, 953`): every three-parameter lognormal distribution is long-tailed (hence
  Strong Conjecture implies Weak Conjecture and usefulness of restarts), while the converse
  fails (witnessed by `paretoMeasure 1 1`).
* `Papers.arxiv_2107_00378.intendedDomain_witness_finiteMean`,
  `Papers.arxiv_2107_00378.intendedDomain_witness_infiniteMean`,
  `Papers.arxiv_2107_00378.not_isLongTailed_expMeasure`,
  `Papers.arxiv_2107_00378.not_restartsUseful_expMeasure`: non-degenerate intended-domain
  witnesses and exponential memorylessness sharpness counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_00378

/-! ### Hazard Rate Reconstruction and Lemma `` (Appendix) -/

/-- Helper: an almost surely positive law assigns zero mass to `Iio 0`. -/
private lemma measure_Iio_zero_of_ae_pos {μ : Measure ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) :
    μ (Iio 0) = 0 := by
  have hIic : μ (Iic 0) = 0 := by
    rw [ae_iff] at hpos
    convert hpos using 2
    ext x
    simp
  exact measure_mono_null Iio_subset_Iic_self hIic

/-- Helper: if `cdf μ t < 1` for all `t > 0`, then `cdf μ t < 1` for all `t : ℝ`. -/
private lemma cdf_lt_one_of_forall_pos {μ : Measure ℝ} (hS : ∀ t > 0, cdf μ t < 1) (t : ℝ) :
    cdf μ t < 1 :=
  (monotone_cdf μ (le_max_left t 1)).trans_lt (hS (max t 1) (by positivity))

/-- **Equation `` (`main.tex:1170`)**:
for a positive probability distribution `μ` with PDF `f` and positive survival `cdf μ t < 1`
for all `t > 0`, `1 - cdf μ x = exp (-∫ t in 0..x, r(t))`. -/
theorem survivalFunction_eq_exp_neg_integral_hazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hf : IsRealPDF μ f) (hS : ∀ t > 0, cdf μ t < 1)
    (x : ℝ) :
    survivalFunction μ x = Real.exp (-∫ t in (0 : ℝ)..x, hazardRate μ f t) := by
  rw [survivalFunction_eq_one_sub_cdf]
  have h := one_sub_cdf_eq_exp_neg_integral_of_eq_withDensity hf.eq_withDensity
    hf.integrable.aemeasurable (ae_of_all _ hf.nonneg) (measure_Iio_zero_of_ae_pos hpos)
    (cdf_lt_one_of_forall_pos hS x)
  simpa only [hazardRate_apply] using h

/-- Tail-ratio identity from the Appendix proof of Lemma ``
(`main.tex:1175-1179`):
`(1 - F(x + y)) / (1 - F(x)) = exp (-∫ t in x..(x + y), r(t))`. -/
theorem survivalFunction_ratio_eq_exp_neg_integral_hazardRate {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hf : IsRealPDF μ f)
    (hS : ∀ t > 0, cdf μ t < 1) (x y : ℝ) :
    survivalFunction μ (x + y) / survivalFunction μ x =
      Real.exp (-∫ t in x..(x + y), hazardRate μ f t) := by
  rw [survivalFunction_eq_exp_neg_integral_hazardRate hpos hf hS (x + y),
    survivalFunction_eq_exp_neg_integral_hazardRate hpos hf hS x, ← Real.exp_sub]
  congr 1
  have heq : (fun t ↦ f t / (1 - cdf μ t)) = hazardRate μ f :=
    funext fun t ↦ (hazardRate_apply μ f t).symm
  have hint1 : IntervalIntegrable (hazardRate μ f) volume 0 x := by
    have h := intervalIntegrable_div_one_sub_cdf_of_eq_withDensity hf.eq_withDensity
      hf.integrable.aemeasurable (ae_of_all _ hf.nonneg) 0 x fun t _ ↦
        cdf_lt_one_of_forall_pos hS t
    rwa [heq] at h
  have hint2 : IntervalIntegrable (hazardRate μ f) volume x (x + y) := by
    have h := intervalIntegrable_div_one_sub_cdf_of_eq_withDensity hf.eq_withDensity
      hf.integrable.aemeasurable (ae_of_all _ hf.nonneg) x (x + y) fun t _ ↦
        cdf_lt_one_of_forall_pos hS t
    rwa [heq] at h
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

/-- Equivalence of conditions (1) and (2) in the Appendix proof of Lemma ``
(`main.tex:1172-1182`), valid even without assuming `lim_{t → ∞} r(t)` exists. -/
theorem isLongTailed_iff_tendsto_integral_hazardRate_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hf : IsRealPDF μ f) (hS : ∀ t > 0, cdf μ t < 1) :
    IsLongTailed μ ↔
      ∀ y > 0, Tendsto (fun x : ℝ ↦ ∫ t in x..(x + y), hazardRate μ f t) atTop (𝓝 0) := by
  rw [isLongTailed_iff_cdf]
  constructor
  · intro ⟨_, hlim⟩ y hy
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-∫ t in x..(x + y), hazardRate μ f t))
        atTop (𝓝 1) := by
      refine (hlim y hy).congr fun x ↦ ?_
      simpa only [survivalFunction_eq_one_sub_cdf] using
        survivalFunction_ratio_eq_exp_neg_integral_hazardRate hpos hf hS x y
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hexp
    simp only [Function.comp_def, Real.log_exp, Real.log_one] at hlog
    simpa only [neg_neg, neg_zero] using hlog.neg
  · intro hint
    refine ⟨hS, fun y hy ↦ ?_⟩
    have hneg : Tendsto (fun x : ℝ ↦ -∫ t in x..(x + y), hazardRate μ f t) atTop (𝓝 0) := by
      simpa only [neg_zero] using (hint y hy).neg
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-∫ t in x..(x + y), hazardRate μ f t))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
    refine hexp.congr fun x ↦ ?_
    simpa only [survivalFunction_eq_one_sub_cdf] using
      (survivalFunction_ratio_eq_exp_neg_integral_hazardRate hpos hf hS x y).symm

/-- **Appendix Lemma `` restated in stronger form (`main.tex:1155-1206`)**
(general `EReal` limit version covering both finite limits `L ∈ [0, ∞)` and `L = +∞`):
if `X` is a positive real-valued random variable with PDF `f`, positive survival on `(0, ∞)`
(so the hazard rate `r(t) = f(t) / (1 - F(t))` is defined on `(0, ∞)`), and
`lim_{t → ∞} r(t)` exists in `EReal`, then the following three statements are equivalent:
1. `X` is long-tailed (`IsLongTailed μ`);
2. `∀ y > 0, lim_{x → ∞} ∫ t in x..(x + y), r(t) = 0`;
3. `lim_{t → ∞} r(t) = 0`. -/
theorem isLongTailed_tfae_of_tendsto_hazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hf : IsRealPDF μ f) (hS : ∀ t > 0, cdf μ t < 1)
    {L : EReal} (hlim : Tendsto (fun t : ℝ ↦ (hazardRate μ f t : EReal)) atTop (𝓝 L)) :
    List.TFAE [
      IsLongTailed μ,
      ∀ y > 0, Tendsto (fun x : ℝ ↦ ∫ t in x..(x + y), hazardRate μ f t) atTop (𝓝 0),
      Tendsto (hazardRate μ f) atTop (𝓝 0)
    ] := by
  have heq : (fun t ↦ f t / (1 - cdf μ t)) = hazardRate μ f :=
    funext fun t ↦ (hazardRate_apply μ f t).symm
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (hazardRate μ f) volume a b := fun a b ↦ by
    have h := intervalIntegrable_div_one_sub_cdf_of_eq_withDensity hf.eq_withDensity
      hf.integrable.aemeasurable (ae_of_all _ hf.nonneg) a b fun t _ ↦
        cdf_lt_one_of_forall_pos hS t
    rwa [heq] at h
  tfae_have 1 ↔ 2 := isLongTailed_iff_tendsto_integral_hazardRate_zero hpos hf hS
  tfae_have 2 → 3 := by
    intro h2
    have hL_nn : (0 : EReal) ≤ L :=
      ge_of_tendsto hlim (Eventually.of_forall fun t ↦
        EReal.coe_nonneg.mpr (hazardRate_nonneg hf.nonneg t))
    have hL_eq : L = 0 := by
      by_contra hne
      have hL_pos : (0 : EReal) < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
      obtain ⟨C, hC0, hCL⟩ := EReal.exists_between_coe_real hL_pos
      have hC_pos : 0 < C := EReal.coe_pos.mp hC0
      have hev : ∀ᶠ t in atTop, C < hazardRate μ f t := by
        filter_upwards [hlim.eventually (Ioi_mem_nhds hCL)] with t ht
        exact EReal.coe_lt_coe_iff.mp ht
      obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
      have hge : ∀ᶠ x in atTop, C ≤ ∫ t in x..(x + 1), hazardRate μ f t := by
        filter_upwards [eventually_ge_atTop x₀] with x hx
        have hmono := intervalIntegral.integral_mono_on (a := x) (b := x + 1) (by linarith)
          intervalIntegrable_const (hint_all x (x + 1)) fun t ht ↦
            (hx₀ t (hx.trans ht.1)).le
        simpa using hmono
      have h0_ge : C ≤ 0 := ge_of_tendsto (h2 1 one_pos) hge
      linarith
    subst hL_eq
    exact EReal.tendsto_coe.mp hlim
  tfae_have 3 → 2 := by
    intro h3 y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hεy : 0 < ε / (2 * y) := by positivity
    have hev : ∀ᶠ t in atTop, hazardRate μ f t < ε / (2 * y) := by
      filter_upwards [(Metric.tendsto_nhds.mp h3) (ε / (2 * y)) hεy] with t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hazardRate_nonneg hf.nonneg t)] at ht
      exact ht
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hnn : 0 ≤ ∫ t in x..(x + y), hazardRate μ f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hazardRate_nonneg hf.nonneg t
    have hle : ∫ t in x..(x + y), hazardRate μ f t ≤ y * (ε / (2 * y)) := by
      have hmono := intervalIntegral.integral_mono_on (a := x) (b := x + y) (by linarith)
        (hint_all x (x + y)) intervalIntegrable_const fun t ht ↦
          (hx₀ t (hx.trans ht.1)).le
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hmono
      exact hmono
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hyval : y * (ε / (2 * y)) = ε / 2 := by field_simp [hy.ne']
    linarith
  tfae_finish

/-- **Appendix Lemma `` restated in stronger form** (finite real limit
specialization): when `lim_{t → ∞} r(t) = L ∈ ℝ` exists, conditions (1), (2), (3) are equivalent. -/
theorem isLongTailed_tfae_of_tendsto_hazardRate_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hf : IsRealPDF μ f) (hS : ∀ t > 0, cdf μ t < 1)
    {L : ℝ} (hlim : Tendsto (hazardRate μ f) atTop (𝓝 L)) :
    List.TFAE [
      IsLongTailed μ,
      ∀ y > 0, Tendsto (fun x : ℝ ↦ ∫ t in x..(x + y), hazardRate μ f t) atTop (𝓝 0),
      Tendsto (hazardRate μ f) atTop (𝓝 0)
    ] :=
  isLongTailed_tfae_of_tendsto_hazardRate hpos hf hS (EReal.tendsto_coe.mpr hlim)

/-- **Lemma `` / `` (`main.tex:1048-1053`)**:
for a positive probability distribution `μ` with PDF `f`, positive survival on `(0, ∞)`, and
hazard rate `r` having a limit in `EReal` at `+∞`, `μ` is long-tailed if and only if
`lim_{t → ∞} r(t) = 0`. -/
theorem isLongTailed_iff_tendsto_hazardRate_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hf : IsRealPDF μ f) (hS : ∀ t > 0, cdf μ t < 1)
    {L : EReal} (hlim : Tendsto (fun t : ℝ ↦ (hazardRate μ f t : EReal)) atTop (𝓝 L)) :
    IsLongTailed μ ↔ Tendsto (hazardRate μ f) atTop (𝓝 0) :=
  (isLongTailed_tfae_of_tendsto_hazardRate hpos hf hS hlim).out 1 3

/-- **Lemma `` (random-variable form, `main.tex:1048-1053`)**:
if positive random variable `X : Ω → ℝ` has PDF `f`, positive survival on `(0, ∞)`, and hazard
rate `r` whose limit at `+∞` exists in `EReal`, then `X` is long-tailed iff `lim r(t) = 0`. -/
theorem isLongTailedRV_iff_tendsto_hazardRate_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) {f : ℝ → ℝ} (hf : IsRealPDF (P.map X) f)
    (hS : ∀ t > 0, cdf (P.map X) t < 1) {L : EReal}
    (hlim : Tendsto (fun t : ℝ ↦ (hazardRate (P.map X) f t : EReal)) atTop (𝓝 L)) :
    IsLongTailedRV P X ↔ Tendsto (hazardRate (P.map X) f) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [isLongTailedRV_iff_map]
  exact isLongTailed_iff_tendsto_hazardRate_zero (ae_pos_map_of_ae_pos hX hpos) hf hS hlim

/-! ### Derivative Calculation from Proof of Theorem `` -/

/-- **Derivative identity in proof of Theorem ``
(`main.tex:1084-1086`)**: for a positive finite-mean law `μ` with PDF `f` continuous and
positive at `Q(p)` (`p ∈ (0, 1)`),
`(d/dp) (R(p, μ) - p) = (1 - p) / (E[X] * f(Q(p))) - 1`. -/
theorem hasDerivAt_restartRatioReal_sub_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hint : Integrable id μ) (hf : IsRealPDF μ f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcont : ContinuousAt f (μ.quantile p))
    (hfpos : 0 < f (μ.quantile p)) :
    HasDerivAt (fun u : ℝ ↦ restartRatioReal μ u - u)
      ((1 - p) / ((∫ x, x ∂μ) * f (μ.quantile p)) - 1) p := by
  have hEpos : 0 < ∫ x, x ∂μ := integral_id_pos_of_ae_pos hpos hint
  have hQ : HasDerivAt μ.quantile (f (μ.quantile p))⁻¹ p :=
    hasDerivAt_quantile_of_continuousAt_pdf hf hp0 hp1 hcont hfpos
  have hQ_cont : ContinuousAt μ.quantile p := hQ.continuousAt
  have hInt : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, μ.quantile s) (μ.quantile p) p := by
    have hsi : StronglyMeasurableAtFilter μ.quantile (𝓝 p) volume :=
      (Measure.measurable_quantile μ).stronglyMeasurable.stronglyMeasurableAtFilter
    have hi : IntervalIntegrable μ.quantile volume 0 p :=
      intervalIntegrable_quantile hpos hp0 hp1
    exact intervalIntegral.integral_hasDerivAt_right hi hsi hQ_cont
  have h1sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub 1
  have hprod : HasDerivAt (fun u : ℝ ↦ (1 - u) * μ.quantile u)
      ((-1) * μ.quantile p + (1 - p) * (f (μ.quantile p))⁻¹) p := h1sub.mul hQ
  have hsum : HasDerivAt (fun u : ℝ ↦ (1 - u) * μ.quantile u + ∫ s in (0 : ℝ)..u, μ.quantile s)
      ((1 - p) * (f (μ.quantile p))⁻¹) p := by
    convert hprod.add hInt using 1
    ring
  have hdiv : HasDerivAt
      (fun u : ℝ ↦ ((1 - u) * μ.quantile u + ∫ s in (0 : ℝ)..u, μ.quantile s) / ∫ x, x ∂μ)
      (((1 - p) * (f (μ.quantile p))⁻¹) / ∫ x, x ∂μ) p :=
    hsum.div_const (∫ x, x ∂μ)
  have hsub : HasDerivAt
      (fun u : ℝ ↦ ((1 - u) * μ.quantile u + ∫ s in (0 : ℝ)..u, μ.quantile s) / ∫ x, x ∂μ - u)
      (((1 - p) * (f (μ.quantile p))⁻¹) / ∫ x, x ∂μ - 1) p :=
    hdiv.fun_sub (hasDerivAt_id p)
  have heq : (fun u : ℝ ↦ restartRatioReal μ u - u) =
      fun u : ℝ ↦ ((1 - u) * μ.quantile u + ∫ s in (0 : ℝ)..u, μ.quantile s) / ∫ x, x ∂μ - u := by
    ext u
    rw [restartRatioReal_eq]
    ring
  rw [heq]
  have hval : (1 - p) / ((∫ x, x ∂μ) * f (μ.quantile p)) - 1 =
      ((1 - p) * (f (μ.quantile p))⁻¹) / ∫ x, x ∂μ - 1 := by
    field_simp [hEpos.ne', hfpos.ne']
  rwa [hval]

/-- **Equation `` (`main.tex:1095-1099`)**:
for a positive, long-tailed, finite-mean law `μ` with strictly positive PDF `f` on `(0, ∞)`
whose hazard rate limit exists,
`lim_{p → 1⁻} ((1 - p) / (E[X] * f(Q(p))) - 1) = +∞`. -/
theorem tendsto_deriv_restartRatioReal_sub_id_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) (hint : Integrable id μ) (hf : IsRealPDF μ f)
    (hf_pos : ∀ t > 0, 0 < f t) (hlong : IsLongTailed μ) {L : EReal}
    (hlim : Tendsto (fun t : ℝ ↦ (hazardRate μ f t : EReal)) atTop (𝓝 L)) :
    Tendsto (fun p : ℝ ↦ (1 - p) / ((∫ x, x ∂μ) * f (μ.quantile p)) - 1) (𝓝[<] 1) atTop := by
  have hEpos : 0 < ∫ x, x ∂μ := integral_id_pos_of_ae_pos hpos hint
  have hr0 : Tendsto (hazardRate μ f) atTop (𝓝 0) :=
    (isLongTailed_iff_tendsto_hazardRate_zero hpos hf (isLongTailed_iff_cdf.mp hlong).1 hlim).mp
      hlong
  have hQ_atTop : Tendsto μ.quantile (𝓝[<] 1) atTop := by
    have hE := Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one μ hlong.cdf_lt_one
    exact tendsto_atTop.mpr fun M ↦ by
      filter_upwards [hE.eventually (Ioi_mem_nhds (EReal.coe_lt_top M))] with p hp
      exact (EReal.coe_lt_coe_iff.mp hp).le
  have hEr_pos : ∀ᶠ p in 𝓝[<] 1, 0 < (∫ x, x ∂μ) * hazardRate μ f (μ.quantile p) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    have hqp : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp.1 hp.2
    have h1 : 0 < 1 - cdf μ (μ.quantile p) := sub_pos.mpr (hlong.cdf_lt_one _)
    rw [hazardRate_apply]
    exact mul_pos hEpos (div_pos (hf_pos _ hqp) h1)
  have hEr_zero : Tendsto (fun p : ℝ ↦ (∫ x, x ∂μ) * hazardRate μ f (μ.quantile p))
      (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hEr_pos
    simpa only [Function.comp_def, mul_zero] using (hr0.comp hQ_atTop).const_mul (∫ x, x ∂μ)
  have hinv : Tendsto (fun p : ℝ ↦ ((∫ x, x ∂μ) * hazardRate μ f (μ.quantile p))⁻¹ - 1)
      (𝓝[<] 1) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hEr_zero).atTop_add tendsto_const_nhds
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  have hcdf_eq : cdf μ (μ.quantile p) = p := Measure.cdf_quantile μ hf.continuous_cdf hp.1 hp.2
  have h1p : 1 - p ≠ 0 := by linarith [hp.2]
  have hfp : f (μ.quantile p) ≠ 0 := (hf_pos _ (quantile_pos_of_ae_pos hpos hp.1 hp.2)).ne'
  rw [hazardRate_apply, hcdf_eq]
  field_simp [hEpos.ne', h1p, hfp]

/-! ### Theorem ``: Restarts Are Useful for Long-Tailed Laws -/

/-- **Layer-cake identity for truncated expectation**: for any positive probability measure `μ`
and cutoff `t > 0`, `∫ x, min x t ∂μ = ∫ u in 0..t, (1 - cdf μ u)`. -/
private lemma integral_min_eq_intervalIntegral_survival {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {t : ℝ} (ht : 0 < t) :
    ∫ x, min x t ∂μ = ∫ u in (0 : ℝ)..t, (1 - cdf μ u) := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ min x t := hpos.mono fun _ hx ↦ le_min hx.le ht.le
  have hint : Integrable (fun x : ℝ ↦ min x t) μ := by
    refine Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable t ?_
    filter_upwards [hnn] with x hx
    rw [Real.norm_of_nonneg hx]
    exact min_le_right x t
  rw [hint.integral_eq_integral_meas_lt hnn, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo]
  have hcongr : ∀ u ∈ Ioi (0 : ℝ),
      μ.real {x : ℝ | u < min x t} = (Ioo (0 : ℝ) t).indicator (fun u ↦ 1 - cdf μ u) u := by
    intro u hu
    by_cases hut : u < t
    · have hmem : u ∈ Ioo (0 : ℝ) t := ⟨hu, hut⟩
      rw [indicator_of_mem hmem, ← survivalFunction_eq_one_sub_cdf,
        survivalFunction_eq_measureReal_Ioi]
      congr 1
      ext x
      simp [lt_min_iff, hut]
    · have hnot : u ∉ Ioo (0 : ℝ) t := fun h ↦ hut h.2
      rw [indicator_of_notMem hnot]
      have hempty : {x : ℝ | u < min x t} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, lt_min_iff, mem_empty_iff_false, iff_false, not_and]
        intro _ hlt
        exact hut hlt
      rw [hempty, measureReal_empty]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_self]

/-- **Case 1 of Theorem `` (`main.tex:1072-1078`)**:
whenever a positive probability distribution `μ` has infinite expectation
(`expectedRuntime μ = ⊤`), restarts are useful. -/
theorem restartsUseful_of_expectedRuntime_eq_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hinf : expectedRuntime μ = ⊤) :
    RestartsUseful μ := by
  rw [restartsUseful_iff_exists_restartRatio_lt hpos]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [restartRatio_eq_zero_of_expectedRuntime_eq_top hinf]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- **Theorem `` (`main.tex:1063-1108`, measure-level)**:
restarts are useful for every positive, long-tailed probability distribution `μ` on `ℝ`.
This strictly generalizes the paper's statement by covering both `E[X] = ∞` and `E[X] < ∞`
without requiring a continuous PDF or existence of `lim_{t → ∞} r(t)` and
`lim_{t → ∞} t² f(t)`. -/
theorem restartsUseful_of_isLongTailed {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hlong : IsLongTailed μ) :
    RestartsUseful μ := by
  by_cases hinf : expectedRuntime μ = ⊤
  · exact restartsUseful_of_expectedRuntime_eq_top hpos hinf
  · have hnn : ∀ᵐ x ∂μ, 0 ≤ x := hpos.mono fun _ hx ↦ hx.le
    have hint : Integrable id μ :=
      (expectedRuntime_lt_top_iff_integrable hnn).mp (lt_top_iff_ne_top.mpr hinf)
    have hEpos : 0 < ∫ x, x ∂μ := integral_id_pos_of_ae_pos hpos hint
    set E : ℝ := ∫ x, x ∂μ
    set y : ℝ := 2 * E
    have hy : 0 < y := by positivity
    -- Define `g(t) = E[min(X, t)] - F(t) * E = ∫ u in 0..t, (1 - F(u)) - F(t) * E`.
    let g : ℝ → ℝ := fun t ↦ (∫ u in (0 : ℝ)..t, (1 - cdf μ u)) - cdf μ t * E
    -- Step 1: `g(t) → 0` as `t → ∞`.
    have hsurv_int : IntegrableOn (fun u : ℝ ↦ 1 - cdf μ u) (Ioi 0) volume := by
      have hlayer : IntegrableOn (fun u : ℝ ↦ μ.real {x : ℝ | u < x}) (Ioi 0) volume := by
        have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ μ.real {x : ℝ | u < x})
            (volume.restrict (Ioi 0)) := by
          have heq : (fun u : ℝ ↦ μ.real {x : ℝ | u < x}) = fun u ↦ 1 - cdf μ u := by
            ext u
            rw [← survivalFunction_eq_one_sub_cdf, survivalFunction_eq_measureReal_Ioi]
            rfl
          rw [heq]
          exact (measurable_const.sub (monotone_cdf μ).measurable).aestronglyMeasurable
        refine ⟨hmeas, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ measureReal_nonneg)]
        have hl : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (μ.real {x : ℝ | u < x}) =
            ∫⁻ u in Ioi (0 : ℝ), μ {x : ℝ | u < x} := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        rw [hl, ← lintegral_eq_lintegral_meas_lt μ hnn aemeasurable_id]
        rw [expectedRuntime_eq_lintegral] at hinf
        exact lt_top_iff_ne_top.mpr hinf
      refine hlayer.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      rw [← survivalFunction_eq_one_sub_cdf, survivalFunction_eq_measureReal_Ioi]
      rfl
    have hsurv_tot : ∫ u in Ioi (0 : ℝ), (1 - cdf μ u) = E := by
      have hlayer : E = ∫ u in Ioi (0 : ℝ), μ.real {x : ℝ | u < x} := by
        simpa only [id_eq] using hint.integral_eq_integral_meas_lt hnn
      rw [hlayer]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← survivalFunction_eq_one_sub_cdf, survivalFunction_eq_measureReal_Ioi]
      rfl
    have hg_tendsto : Tendsto g atTop (𝓝 0) := by
      have hint_tend : Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (1 - cdf μ u)) atTop (𝓝 E) := by
        rw [← hsurv_tot]
        have hdom : Tendsto
            (fun t : ℝ ↦ ∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) t).indicator (fun u ↦ 1 - cdf μ u) u)
            atTop (𝓝 (∫ u in Ioi (0 : ℝ), (1 - cdf μ u))) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖1 - cdf μ u‖)
            (Eventually.of_forall fun t ↦
              (measurable_const.sub (monotone_cdf μ).measurable).aestronglyMeasurable.indicator
                measurableSet_Ioc)
            (Eventually.of_forall fun t ↦ ae_of_all _ fun u ↦ by
              by_cases hu : u ∈ Ioc (0 : ℝ) t
              · rw [indicator_of_mem hu]
              · rw [indicator_of_notMem hu, norm_zero]; exact norm_nonneg _)
            hsurv_int.norm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop u] with t ht
          have hmem : u ∈ Ioc (0 : ℝ) t := ⟨hu, ht⟩
          exact (indicator_of_mem hmem (fun u ↦ 1 - cdf μ u)).symm
        refine hdom.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hinter : Ioi (0 : ℝ) ∩ Ioc 0 t = Ioc 0 t := inter_eq_right.mpr Ioc_subset_Ioi_self
        rw [setIntegral_indicator measurableSet_Ioc, hinter, intervalIntegral.integral_of_le ht]
      have hcdf_tend : Tendsto (fun t : ℝ ↦ cdf μ t * E) atTop (𝓝 E) := by
        simpa only [one_mul] using (tendsto_cdf_atTop μ).mul_const E
      simpa only [sub_self] using hint_tend.sub hcdf_tend
    -- Step 2: Using long-tailedness at step `y = 2E`, find `x₀ > 0` with `cdf μ x₀ > 0` and
    -- `g(x + y) > g(x)` for all `x ≥ x₀`.
    have hratio : ∀ᶠ x in atTop, (1 / 2 : ℝ) < (1 - cdf μ (x + y)) / (1 - cdf μ x) :=
      ((isLongTailed_iff_cdf.mp hlong).2 y hy).eventually (Ioi_mem_nhds (by norm_num))
    have hcdf_ev : ∀ᶠ x in atTop, (1 / 2 : ℝ) < cdf μ x :=
      (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hratio.and (hcdf_ev.and (eventually_gt_atTop (0 : ℝ))))
    have hx₀_pos : 0 < x₀ := (hx₀ x₀ le_rfl).2.2
    have hcdf_x₀_pos : 0 < cdf μ x₀ := by linarith [(hx₀ x₀ le_rfl).2.1]
    have hanti : Antitone (fun u : ℝ ↦ 1 - cdf μ u) :=
      fun _ _ h ↦ sub_le_sub_left (monotone_cdf μ h) 1
    have hstep : ∀ x ≥ x₀, g x < g (x + y) := by
      intro x hx
      have h1x : 0 < 1 - cdf μ x := sub_pos.mpr (hlong.cdf_lt_one x)
      have hrat := (hx₀ x hx).1
      rw [lt_div_iff₀ h1x] at hrat
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ 1 - cdf μ u) volume 0 x :=
        (hanti.antitoneOn _).intervalIntegrable
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ 1 - cdf μ u) volume x (x + y) :=
        (hanti.antitoneOn _).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hlb : y * (1 - cdf μ (x + y)) ≤ ∫ u in x..(x + y), (1 - cdf μ u) := by
        have hmono := intervalIntegral.integral_mono_on (a := x) (b := x + y) (by linarith)
          intervalIntegrable_const hi2 fun u hu ↦
            sub_le_sub_left (monotone_cdf μ hu.2) 1
        simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hmono
        exact hmono
      have hdiff : g (x + y) - g x =
          (∫ u in x..(x + y), (1 - cdf μ u)) - (cdf μ (x + y) - cdf μ x) * E := by
        dsimp only [g]
        rw [← hadd]
        ring
      have hcdf_diff : cdf μ (x + y) - cdf μ x = (1 - cdf μ x) - (1 - cdf μ (x + y)) := by ring
      have hpos_diff : 0 < g (x + y) - g x := by
        rw [hdiff, hcdf_diff]
        nlinarith [hy, hrat, hlb, h1x]
      linarith
    -- Step 3: `n ↦ g(x₀ + n * y)` is strictly increasing and tends to `0`, hence `g(x₀) < 0`.
    have hseq_mono : StrictMono (fun n : ℕ ↦ g (x₀ + (n : ℝ) * y)) := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      have heq : x₀ + ((n + 1 : ℕ) : ℝ) * y = (x₀ + (n : ℝ) * y) + y := by push_cast; ring
      rw [heq]
      exact hstep (x₀ + (n : ℝ) * y) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hseq_tend : Tendsto (fun n : ℕ ↦ g (x₀ + (n : ℝ) * y)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ x₀ + (n : ℝ) * y) atTop atTop :=
        tendsto_atTop_add_const_left atTop x₀
          (tendsto_natCast_atTop_atTop.atTop_mul_const hy)
      exact hg_tendsto.comp hlin
    have hg1_le : g (x₀ + y) ≤ 0 := by
      refine ge_of_tendsto hseq_tend ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hle : g (x₀ + (1 : ℕ) * y) ≤ g (x₀ + (n : ℝ) * y) := hseq_mono.monotone hn
      simpa using hle
    have hgx₀_lt : g x₀ < 0 := (hstep x₀ le_rfl).trans_le hg1_le
    -- Step 4: `g(x₀) < 0` gives `expectedRestartedRuntime μ x₀ < expectedRuntime μ`.
    rw [restartsUseful_iff]
    refine ⟨x₀, hx₀_pos, ?_⟩
    rw [expectedRestartedRuntime_eq_div_cdf hcdf_x₀_pos,
      ← lintegral_min_eq_add_Iic x₀,
      expectedRuntime_eq_ofReal_integral hnn hint]
    have hmin_nn : ∀ᵐ x ∂μ, 0 ≤ min x x₀ := hpos.mono fun _ hx ↦ le_min hx.le hx₀_pos.le
    have hmin_int : Integrable (fun x : ℝ ↦ min x x₀) μ := by
      refine Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable x₀ ?_
      filter_upwards [hmin_nn] with x hx
      rw [Real.norm_of_nonneg hx]
      exact min_le_right x x₀
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int hmin_nn,
      integral_min_eq_intervalIntegral_survival hpos hx₀_pos,
      ← ENNReal.ofReal_div_of_pos hcdf_x₀_pos, ENNReal.ofReal_lt_ofReal_iff hEpos,
      div_lt_iff₀ hcdf_x₀_pos]
    dsimp only [g] at hgx₀_lt
    linarith

/-- **Theorem `` (random-variable form, `main.tex:1063-1108`)**
and **Corollary of the Weak Conjecture (`main.tex:1113-1117`)**:
for every positive, long-tailed real-valued random variable `X : Ω → ℝ`, restarts are useful. -/
theorem restartsUsefulRV_of_isLongTailed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hlong : IsLongTailedRV P X) :
    RestartsUsefulRV P X := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [restartsUsefulRV_iff]
  exact restartsUseful_of_isLongTailed (ae_pos_map_of_ae_pos hX hpos)
    (isLongTailedRV_iff_map.mp hlong)

/-! ### Lognormal Distributions Are Long-Tailed (`main.tex:243, 948, 953`) -/

/-- Elementary Gaussian Mills-ratio lower bound derived from
`mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal`:
for `z ≥ 0`, `exp (-2) / (z + 1) * gaussianPDFReal 0 1 z ≤ (gaussianReal 0 1).real (Ioi z)`. -/
private lemma mills_lower_bound {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-2) / (z + 1) * gaussianPDFReal 0 1 z ≤ (gaussianReal 0 1).real (Ioi z) := by
  have hz1 : 0 < z + 1 := by linarith
  have hstep := mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (v := 1) (s := z) (t := (z + 1)⁻¹) hz
  have hratio : Real.exp (-2) * gaussianPDFReal 0 1 z ≤
      gaussianPDFReal 0 1 (z + (z + 1)⁻¹) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc, mul_comm (Real.exp (-2)), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : z / (z + 1) ≤ 1 := (div_le_one hz1).mpr (by linarith)
    have h2 : 1 / (2 * (z + 1) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hexpand : -(z + (z + 1)⁻¹) ^ 2 / 2 =
        -(z ^ 2 / 2) - z / (z + 1) - 1 / (2 * (z + 1) ^ 2) := by
      field_simp [hz1.ne']
      ring
    linarith
  calc
    Real.exp (-2) / (z + 1) * gaussianPDFReal 0 1 z
        = (z + 1)⁻¹ * (Real.exp (-2) * gaussianPDFReal 0 1 z) := by ring
    _ ≤ (z + 1)⁻¹ * gaussianPDFReal 0 1 (z + (z + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hz1.le)
    _ ≤ (gaussianReal 0 1).real (Ioi z) := hstep

/-- The hazard rate of every nondegenerate lognormal distribution (`v ≠ 0`) tends to `0` at `+∞`. -/
theorem tendsto_hazardRate_logNormalMeasure_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (hazardRate (logNormalMeasure m v) (logNormalPDFReal m v)) atTop (𝓝 0) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσ_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hbound : Tendsto (fun x : ℝ ↦ Real.exp 2 * (((Real.log x - m) / √(v : ℝ)) + 1) /
      (x * √(v : ℝ))) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hcomb : Tendsto (fun x : ℝ ↦
        (Real.exp 2 / (v : ℝ)) * (Real.log x / x) +
        (Real.exp 2 * (√(v : ℝ) - m) / (v : ℝ)) * x⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (hlog_div.const_mul _).add (hinv.const_mul _)
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsq : √(v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
    field_simp [hx.ne', hσ_pos.ne', hv_pos.ne']
    rw [hsq]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun x ↦ hazardRate_nonneg (logNormalPDFReal_nonneg m v) x) ?_
  filter_upwards [eventually_gt_atTop (Real.exp m)] with x hx
  have hx_pos : 0 < x := (Real.exp_pos m).trans hx
  have hlog_gt : m < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
  set z : ℝ := (Real.log x - m) / √(v : ℝ)
  have hz_pos : 0 < z := div_pos (sub_pos.mpr hlog_gt) hσ_pos
  have hsurv : 1 - cdf (logNormalMeasure m v) x = (gaussianReal 0 1).real (Ioi z) := by
    rw [cdf_logNormalMeasure_eq m hv x, ite_eq_right (not_le.mpr hx_pos),
      measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero z,
      NNReal.coe_one, Real.sqrt_one, zero_sub, div_one, cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_zero_one]
    have hsq : √(2 * (v : ℝ)) = √2 * √(v : ℝ) := Real.sqrt_mul (by norm_num) (v : ℝ)
    have harg : (Real.log x - m) / √(2 * (v : ℝ)) = z / √2 := by
      dsimp only [z]
      rw [hsq]
      field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [harg]
  have hpdf_eq : logNormalPDFReal m v x = (x * √(v : ℝ))⁻¹ * gaussianPDFReal 0 1 z := by
    rw [logNormalPDFReal_of_pos hx_pos, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsq1 : √(2 * π * (v : ℝ)) = √(2 * π) * √(v : ℝ) := Real.sqrt_mul (by positivity) (v : ℝ)
    have hexp : -(Real.log x - m) ^ 2 / (2 * (v : ℝ)) = -(z ^ 2) / 2 := by
      dsimp only [z]
      rw [div_pow, Real.sq_sqrt hv_pos.le]
      field_simp [hv_pos.ne']
    rw [hsq1, hexp]
    field_simp [hx_pos.ne', hσ_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne']
  have hmills := mills_lower_bound hz_pos.le
  have hsurv_pos : 0 < (gaussianReal 0 1).real (Ioi z) :=
    lt_of_lt_of_le (mul_pos (div_pos (Real.exp_pos _) (by linarith))
      (gaussianPDFReal_pos 0 1 z one_ne_zero)) hmills
  rw [hazardRate_apply, hsurv, hpdf_eq, div_le_iff₀ hsurv_pos]
  have hcancel : Real.exp 2 * (z + 1) / (x * √(v : ℝ)) *
      (Real.exp (-2) / (z + 1) * gaussianPDFReal 0 1 z) =
      (x * √(v : ℝ))⁻¹ * gaussianPDFReal 0 1 z := by
    have hexp2 : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hz1 : z + 1 ≠ 0 := by linarith
    calc
      Real.exp 2 * (z + 1) / (x * √(v : ℝ)) *
          (Real.exp (-2) / (z + 1) * gaussianPDFReal 0 1 z)
          = (Real.exp 2 * Real.exp (-2)) * ((z + 1) / (z + 1)) *
              ((x * √(v : ℝ))⁻¹ * gaussianPDFReal 0 1 z) := by ring
      _ = (x * √(v : ℝ))⁻¹ * gaussianPDFReal 0 1 z := by rw [hexp2, div_self hz1]; ring
  calc
    (x * √(v : ℝ))⁻¹ * gaussianPDFReal 0 1 z
        = Real.exp 2 * (z + 1) / (x * √(v : ℝ)) *
            (Real.exp (-2) / (z + 1) * gaussianPDFReal 0 1 z) := hcancel.symm
    _ ≤ Real.exp 2 * (z + 1) / (x * √(v : ℝ)) * (gaussianReal 0 1).real (Ioi z) :=
        mul_le_mul_of_nonneg_left hmills (by positivity)

/-- Every nondegenerate lognormal distribution (`v ≠ 0`) is long-tailed (`main.tex:948`). -/
theorem isLongTailed_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsLongTailed (logNormalMeasure m v) := by
  have hf : IsRealPDF (logNormalMeasure m v) (logNormalPDFReal m v) := by
    refine (isRealPDF_iff_eq_withDensity (logNormalPDFReal_nonneg m v)
      (measurable_logNormalPDFReal m v).aemeasurable).mpr ?_
    have heq : (fun t ↦ ENNReal.ofReal (logNormalPDFReal m v t)) = logNormalPDF m v :=
      funext fun t ↦ (logNormalPDF_eq_ofReal m v t).symm
    rw [heq]
    exact logNormalMeasure_eq_withDensity m hv
  exact (isLongTailed_iff_tendsto_hazardRate_zero (ae_pos_logNormalMeasure m v) hf
    (fun t _ ↦ cdf_logNormalMeasure_lt_one m hv t)
    (EReal.tendsto_coe.mpr (tendsto_hazardRate_logNormalMeasure_zero m hv))).mpr
    (tendsto_hazardRate_logNormalMeasure_zero m hv)

/-- Every three-parameter lognormal distribution (`v > 0`) is long-tailed (`main.tex:948`). -/
theorem isLongTailed_threeParamLogNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    IsLongTailed (threeParamLogNormalMeasure m v γ) := by
  rw [threeParamLogNormalMeasure_eq]
  exact (isLongTailed_logNormalMeasure m hv).map_add_const γ

/-- **Strong Conjecture implies Weak Conjecture (`main.tex:948`)**:
every three-parameter lognormal distribution is long-tailed. -/
theorem isLongTailed_of_isThreeParamLogNormal {μ : Measure ℝ} {m : ℝ} {v : ℝ≥0} {γ : ℝ}
    (h : IsThreeParamLogNormal μ m v γ) : IsLongTailed μ := by
  rcases isThreeParamLogNormal_iff.mp h with ⟨hv, _, rfl⟩
  exact isLongTailed_threeParamLogNormalMeasure m hv.ne' γ

/-- Restarts are useful for every three-parameter lognormal distribution (`main.tex:243, 953`). -/
theorem restartsUseful_threeParamLogNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    RestartsUseful (threeParamLogNormalMeasure m v γ) :=
  restartsUseful_of_isLongTailed (ae_pos_threeParamLogNormalMeasure m v hγ)
    (isLongTailed_threeParamLogNormalMeasure m hv γ)

/-- Random-variable form: if a runtime random variable is three-parameter lognormally
distributed, then restarts are useful (`main.tex:243, 953`). -/
theorem restartsUsefulRV_of_isThreeParamLogNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {γ : ℝ}
    (h : IsThreeParamLogNormal (P.map X) m v γ) : RestartsUsefulRV P X := by
  rcases isThreeParamLogNormal_iff.mp h with ⟨hv, hγ, hlaw⟩
  rw [restartsUsefulRV_iff, hlaw]
  exact restartsUseful_threeParamLogNormalMeasure m hv.ne' hγ.le

/-- Every Pareto distribution `paretoMeasure t r` (`t > 0, r > 0`) is long-tailed. -/
theorem isLongTailed_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsLongTailed (paretoMeasure t r) := by
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [isLongTailed_iff_cdf]
  refine ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [cdf_paretoMeasure_eq ht hr x]
    split_ifs with hx
    · norm_num
    · have hxp : 0 < x := ht.trans_le (not_lt.mp hx)
      have hpos : 0 < (t / x) ^ r := Real.rpow_pos_of_pos (div_pos ht hxp) r
      linarith
  · have hdiv : Tendsto (fun x : ℝ ↦ x / (x + y)) atTop (𝓝 1) := by
      have h1add : Tendsto (fun x : ℝ ↦ 1 + y / x) atTop (𝓝 1) := by
        have hyx : Tendsto (fun x : ℝ ↦ y / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa only [add_zero] using tendsto_const_nhds.add hyx
      have h1 : Tendsto (fun x : ℝ ↦ (1 + y / x)⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one] using h1add.inv₀ one_ne_zero
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hxy : x + y ≠ 0 := by linarith
      field_simp [hx.ne', hxy]
    have hpow : Tendsto (fun x : ℝ ↦ (x / (x + y)) ^ r) atTop (𝓝 1) := by
      simpa using (hdiv.rpow_const (Or.inl one_ne_zero))
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop t] with x hx
    have hxp : 0 < x := ht.trans_le hx
    have hxyp : 0 < x + y := by linarith
    rw [cdf_paretoMeasure_eq ht hr (x + y), cdf_paretoMeasure_eq ht hr x,
      ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr hx)]
    simp only [sub_sub_cancel]
    rw [← Real.div_rpow (div_nonneg ht.le hxyp.le) (div_nonneg ht.le hxp.le) r]
    congr 1
    field_simp [ht.ne', hxp.ne', hxyp.ne']

/-- **Non-converse of Strong vs. Weak Conjecture (`main.tex:948`)**:
there exists a positive, long-tailed probability distribution (`paretoMeasure 1 1`, which has
infinite expectation) that is not three-parameter lognormal for any parameters `(m, v, γ)`. -/
theorem exists_isLongTailed_not_isThreeParamLogNormal :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 < x) ∧ IsLongTailed μ ∧
      ∀ m v γ, ¬ IsThreeParamLogNormal μ m v γ := by
  refine ⟨paretoMeasure 1 1, isProbabilityMeasure_paretoMeasure one_pos one_pos,
    (ae_paretoMeasure_mem_Ici 1 1).mono fun _ hx ↦ zero_lt_one.trans_le hx,
    isLongTailed_paretoMeasure one_pos one_pos, ?_⟩
  intro m v γ h
  rcases isThreeParamLogNormal_iff.mp h with ⟨_, _, hlaw⟩
  have hint : Integrable id (paretoMeasure 1 1) :=
    hlaw.symm ▸ integrable_id_threeParamLogNormalMeasure m v γ
  exact not_integrable_id_paretoMeasure one_pos one_pos le_rfl hint

/-! ### Non-Degenerate Intended-Domain Witnesses and Exponential Sharpness -/

/-- **Finite-mean intended-domain witness**: `threeParamLogNormalMeasure 0 1 1` is simultaneously
almost surely positive, three-parameter lognormal, long-tailed, integrable, and satisfies
`RestartsUseful`. -/
theorem intendedDomain_witness_finiteMean :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 < x) ∧
      IsThreeParamLogNormal μ 0 1 1 ∧ IsLongTailed μ ∧ Integrable id μ ∧
      RestartsUseful μ :=
  ⟨threeParamLogNormalMeasure 0 1 1, inferInstance,
    ae_pos_threeParamLogNormalMeasure 0 1 zero_le_one,
    isThreeParamLogNormal_iff.mpr ⟨zero_lt_one, zero_lt_one, rfl⟩,
    isLongTailed_threeParamLogNormalMeasure 0 one_ne_zero 1,
    integrable_id_threeParamLogNormalMeasure 0 1 1,
    restartsUseful_threeParamLogNormalMeasure 0 one_ne_zero zero_le_one⟩

/-- **Infinite-mean intended-domain witness**: `paretoMeasure 1 1` is simultaneously almost
surely positive, long-tailed, has `expectedRuntime = ⊤`, and satisfies `RestartsUseful`. -/
theorem intendedDomain_witness_infiniteMean :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 < x) ∧ IsLongTailed μ ∧
      expectedRuntime μ = ⊤ ∧ RestartsUseful μ := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hpos : ∀ᵐ x ∂paretoMeasure 1 1, 0 < x :=
    (ae_paretoMeasure_mem_Ici 1 1).mono fun _ hx ↦ zero_lt_one.trans_le hx
  have hinf : expectedRuntime (paretoMeasure 1 1) = ⊤ := by
    by_contra hne
    have hint := (expectedRuntime_lt_top_iff_integrable (hpos.mono fun _ hx ↦ hx.le)).mp
      (lt_top_iff_ne_top.mpr hne)
    exact not_integrable_id_paretoMeasure one_pos one_pos le_rfl hint
  have hlong := isLongTailed_paretoMeasure one_pos one_pos
  exact ⟨paretoMeasure 1 1, inferInstance, hpos, hlong, hinf,
    restartsUseful_of_isLongTailed hpos hlong⟩

/-- **Negative sharpness witness for `IsLongTailed`**: for every rate `r > 0`, the exponential
distribution `expMeasure r` is NOT long-tailed (its hazard rate is constantly `r > 0`). -/
theorem not_isLongTailed_expMeasure {r : ℝ} (hr : 0 < r) : ¬ IsLongTailed (expMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  intro hlong
  have hlim := (isLongTailed_iff_cdf.mp hlong).2 1 one_pos
  have hconst : Tendsto (fun x : ℝ ↦ (1 - cdf (expMeasure r) (x + 1)) /
      (1 - cdf (expMeasure r) x)) atTop (𝓝 (Real.exp (-r))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [cdf_expMeasure_eq hr (x + 1), cdf_expMeasure_eq hr x,
      ite_eq_left (by linarith), ite_eq_left hx]
    simp only [sub_sub_cancel]
    rw [← Real.exp_sub]
    congr 1
    ring
  have heq : Real.exp (-r) = 1 := tendsto_nhds_unique hconst hlim
  have hzero : -r = 0 := by
    have := congrArg Real.log heq
    simpa using this
  linarith

/-- **Negative sharpness witness for `RestartsUseful` (memorylessness of exponential laws)**:
for every rate `r > 0`, restarts are NOT useful for `expMeasure r` because `E[X_t] = E[X] = r⁻¹`
for every cutoff `t > 0`. -/
theorem not_restartsUseful_expMeasure {r : ℝ} (hr : 0 < r) : ¬ RestartsUseful (expMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  intro h
  rcases restartsUseful_iff.mp h with ⟨t, ht, hlt⟩
  have hpos : ∀ᵐ x ∂expMeasure r, 0 < x := ae_pos_expMeasure r
  have hnn : ∀ᵐ x ∂expMeasure r, 0 ≤ x := hpos.mono fun _ hx ↦ hx.le
  have hint : Integrable id (expMeasure r) := by
    change Integrable (fun x : ℝ ↦ x) (expMeasure r)
    simpa only [pow_one] using integrable_pow_expMeasure hr 1
  have hcdf_eq : cdf (expMeasure r) t = 1 - Real.exp (-(r * t)) := by
    rw [cdf_expMeasure_eq hr t, ite_eq_left ht.le]
  have hcdf_pos : 0 < cdf (expMeasure r) t := by
    rw [hcdf_eq]
    have hlt1 : Real.exp (-(r * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hint_surv : ∫ u in (0 : ℝ)..t, (1 - cdf (expMeasure r) u) =
      cdf (expMeasure r) t * r⁻¹ := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ 1 - cdf (expMeasure r) u)
        (fun u : ℝ ↦ Real.exp (-(r * u))) (uIcc 0 t) := by
      intro u hu
      have hu0 : 0 ≤ u := by
        rw [uIcc_of_le ht.le] at hu
        exact hu.1
      dsimp only
      rw [cdf_expMeasure_eq hr u, ite_eq_left hu0, sub_sub_cancel]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -r⁻¹ * Real.exp (-(r * x))) (Real.exp (-(r * u))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(r * x)) (-r) u := by
        simpa using ((hasDerivAt_id u).const_mul r).fun_neg
      have h2 := h1.exp.const_mul (-r⁻¹)
      convert h2 using 1
      field_simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(r * x))).intervalIntegrable 0 t)]
    rw [hcdf_eq]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring
  have hmin_nn : ∀ᵐ x ∂expMeasure r, 0 ≤ min x t := hpos.mono fun _ hx ↦ le_min hx.le ht.le
  have hmin_int : Integrable (fun x : ℝ ↦ min x t) (expMeasure r) := by
    refine Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable t ?_
    filter_upwards [hmin_nn] with x hx
    rw [Real.norm_of_nonneg hx]
    exact min_le_right x t
  rw [expectedRestartedRuntime_eq_div_cdf hcdf_pos, ← lintegral_min_eq_add_Iic t,
    ← ofReal_integral_eq_lintegral_ofReal hmin_int hmin_nn,
    integral_min_eq_intervalIntegral_survival hpos ht, hint_surv,
    expectedRuntime_eq_ofReal_integral hnn hint, integral_id_expMeasure hr,
    ← ENNReal.ofReal_div_of_pos hcdf_pos,
    mul_div_cancel_left₀ _ hcdf_pos.ne'] at hlt
  exact lt_irrefl _ hlt

end Papers.arxiv_2107_00378
