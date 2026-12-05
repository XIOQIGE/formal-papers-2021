module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Narayanan Moothedath, Jaya Prakash
   Champati, James Gross, "Energy Efficient Sampling Policies for Edge Computing Feedback
   Systems", arXiv:2109.09474 (v1), https://arxiv.org/abs/2109.09474, DOI:
   https://doi.org/10.1109/TMC.2022.3165852. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2109_09474.SystemModel
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponentially Distributed Time-to-Event Analysis

Formalization of Sections 3.2 and 4.2 (Exponentially Distributed TTE for $\hat{\mathcal{P}}$ and
$\mathcal{P}$) from Vishnu Narayanan Moothedath, Jaya Prakash Champati, and James Gross,
*"Energy Efficient Sampling Policies for Edge Computing Feedback Systems"* (`arXiv:2109.09474v1`).

## Main declarations

* `Papers.arxiv_2109_09474.expExpectedSamples`, `Papers.arxiv_2109_09474.expExpectedWait`,
  `Papers.arxiv_2109_09474.expEnergyPenalty`, `Papers.arxiv_2109_09474.expPeriodicPenalty`:
  closed-form expected sample count, expected wait time, offset energy penalty, and periodic energy
  penalty for exponentially distributed TTE with rate $\lambda > 0$.
* `Papers.arxiv_2109_09474.summable_one_sub_cdf_expMeasure`,
  `Papers.arxiv_2109_09474.integrable_sampleCount_expMeasure`,
  `Papers.arxiv_2109_09474.integral_sampleCount_expMeasure`,
  `Papers.arxiv_2109_09474.integral_sampleCount_expMeasure_periodic`,
  `Papers.arxiv_2109_09474.integral_waitTime_expMeasure`,
  `Papers.arxiv_2109_09474.integral_waitTime_expMeasure_periodic`,
  `Papers.arxiv_2109_09474.energyPenalty_expMeasure`,
  `Papers.arxiv_2109_09474.energyPenalty_expMeasure_offset`: probabilistic derivations of the
  closed-form expectations and energy penalties under `expMeasure lam`.
* `Papers.arxiv_2109_09474.expPeriodicPenaltyDeriv`,
  `Papers.arxiv_2109_09474.expPeriodicPenaltyDeriv2`,
  `Papers.arxiv_2109_09474.hasDerivAt_expPeriodicPenalty`,
  `Papers.arxiv_2109_09474.hasDerivAt_expPeriodicPenaltyDeriv`,
  `Papers.arxiv_2109_09474.expPeriodicPenaltyDeriv2_nonneg`,
  `Papers.arxiv_2109_09474.expPeriodicPenaltyDeriv2_pos`,
  `Papers.arxiv_2109_09474.convexOn_expPeriodicPenalty`,
  `Papers.arxiv_2109_09474.strictConvexOn_expPeriodicPenalty`,
  `Papers.arxiv_2109_09474.convexOn_energyPenalty_expMeasure`: first and second derivatives and
  convexity of the periodic energy penalty on $(0, \infty)$.
* `Papers.arxiv_2109_09474.existsUnique_expOptInterval`,
  `Papers.arxiv_2109_09474.expOptInterval`, `Papers.arxiv_2109_09474.expOptInterval_pos`,
  `Papers.arxiv_2109_09474.expOptInterval_spec`,
  `Papers.arxiv_2109_09474.expPeriodicPenalty_at_expOptInterval`,
  `Papers.arxiv_2109_09474.isMinOn_expPeriodicPenalty`,
  `Papers.arxiv_2109_09474.strictMin_expPeriodicPenalty`,
  `Papers.arxiv_2109_09474.expOptInterval_eq_of_div_eq`,
  `Papers.arxiv_2109_09474.expOptInterval_eq_of_system`: unique positive optimal periodic
  sampling interval $T_s^\#$, global periodic optimality, and parameter-ratio invariance.
* `Papers.arxiv_2109_09474.expEnergyPenalty_sub_opt_eq`,
  `Papers.arxiv_2109_09474.expPeriodicPenalty_le_expEnergyPenalty`,
  `Papers.arxiv_2109_09474.expEnergyPenalty_eq_opt_iff`,
  `Papers.arxiv_2109_09474.energyPenalty_expMeasure_offset_ge`,
  `Papers.arxiv_2109_09474.energyPenalty_expMeasure_offset_eq_iff`: exact excess-penalty
  decomposition and global offset irrelevance ($\delta^* = T_s^*$).

## Source correspondence

* Section 3.2 (`subsubsec:exponential`, `lemma_totPenalty_exponential`, `eq:totPen_exponential`,
  `eq:Eop_exponential`, `eq:Ewp_exponential`, `lemma_totPenaltyConvexity_exponential`,
  `prop:exponentialSolution`, `lemma_Ts*_exponential`): `expPeriodicPenalty`,
  `integral_sampleCount_expMeasure_periodic`, `integral_waitTime_expMeasure_periodic`,
  `energyPenalty_expMeasure`, `expPeriodicPenaltyDeriv`, `expPeriodicPenaltyDeriv2`,
  `hasDerivAt_expPeriodicPenalty`, `hasDerivAt_expPeriodicPenaltyDeriv`,
  `expPeriodicPenaltyDeriv2_nonneg`, `expPeriodicPenaltyDeriv2_pos`,
  `convexOn_expPeriodicPenalty`, `strictConvexOn_expPeriodicPenalty`,
  `convexOn_energyPenalty_expMeasure`, `existsUnique_expOptInterval`, `expOptInterval`,
  `expOptInterval_pos`, `expOptInterval_spec`, `expPeriodicPenalty_at_expOptInterval`,
  `isMinOn_expPeriodicPenalty`, `strictMin_expPeriodicPenalty`, `expOptInterval_eq_of_div_eq`,
  `expOptInterval_eq_of_system`.
* Section 4.2 (`eq:energypenalty_exponential_offset`, `prop:OffsetIsIrrelevant`):
  `expExpectedSamples`, `expExpectedWait`, `expEnergyPenalty`, `summable_one_sub_cdf_expMeasure`,
  `integrable_sampleCount_expMeasure`, `integral_sampleCount_expMeasure`,
  `integral_waitTime_expMeasure`, `energyPenalty_expMeasure_offset`,
  `expEnergyPenalty_sub_opt_eq`, `expPeriodicPenalty_le_expEnergyPenalty`,
  `expEnergyPenalty_eq_opt_iff`, `energyPenalty_expMeasure_offset_ge`,
  `energyPenalty_expMeasure_offset_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2109_09474

/-! ### Closed-Form Exponential Formulas -/

/-- Closed-form expected sample count
$\mathbb{E}[\mathcal{S}] = 1 + \frac{e^{-\lambda \delta}}{1 - e^{-\lambda T_s}}$
for an exponential TTE distribution of rate $\lambda > 0$ under policy $\pi = (T_s, \delta)$. -/
noncomputable def expExpectedSamples (lam Ts δ : ℝ) : ℝ :=
  1 + Real.exp (-(lam * δ)) / (1 - Real.exp (-(lam * Ts)))

/-- Definitional expansion of `expExpectedSamples`. -/
theorem expExpectedSamples_def (lam Ts δ : ℝ) :
    expExpectedSamples lam Ts δ = 1 + Real.exp (-(lam * δ)) / (1 - Real.exp (-(lam * Ts))) :=
  rfl

@[simp]
theorem expExpectedSamples_self {lam Ts : ℝ} (hlam : 0 < lam) (hTs : 0 < Ts) :
    expExpectedSamples lam Ts Ts = (1 - Real.exp (-(lam * Ts)))⁻¹ := by
  rw [expExpectedSamples_def]
  have hne : 1 - Real.exp (-(lam * Ts)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  field_simp
  ring

/-- Closed-form expected wait time
$\mathbb{E}[\mathcal{W}] = \frac{(1 - \lambda \delta)e^{-\lambda T_s} +
\lambda T_s e^{-\lambda \delta} + \lambda \delta - 1}{\lambda(1 - e^{-\lambda T_s})}$
for an exponential TTE distribution of rate $\lambda > 0$ under policy $\pi = (T_s, \delta)$. -/
noncomputable def expExpectedWait (lam Ts δ : ℝ) : ℝ :=
  ((1 - lam * δ) * Real.exp (-(lam * Ts)) + lam * Ts * Real.exp (-(lam * δ)) +
    lam * δ - 1) / (lam * (1 - Real.exp (-(lam * Ts))))

/-- Definitional expansion of `expExpectedWait`. -/
theorem expExpectedWait_def (lam Ts δ : ℝ) :
    expExpectedWait lam Ts δ =
      ((1 - lam * δ) * Real.exp (-(lam * Ts)) + lam * Ts * Real.exp (-(lam * δ)) +
        lam * δ - 1) / (lam * (1 - Real.exp (-(lam * Ts)))) :=
  rfl

@[simp]
theorem expExpectedWait_self (lam Ts : ℝ) :
    expExpectedWait lam Ts Ts =
      (Real.exp (-(lam * Ts)) + lam * Ts - 1) / (lam * (1 - Real.exp (-(lam * Ts)))) := by
  rw [expExpectedWait_def]
  ring_nf

/-- Closed-form energy penalty $\mathcal{E}(T_s, \delta)$ for an exponential TTE distribution of
rate $\lambda > 0$ under policy $\pi = (T_s, \delta)$ with weights $\alpha, \beta$. -/
noncomputable def expEnergyPenalty (α β lam Ts δ : ℝ) : ℝ :=
  (Real.exp (-(lam * Ts)) * (β - lam * (β * δ + α)) +
    lam * (β * δ + α + Real.exp (-(lam * δ)) * (β * Ts + α)) - β) /
    (lam * (1 - Real.exp (-(lam * Ts))))

/-- Definitional expansion of `expEnergyPenalty`. -/
theorem expEnergyPenalty_def (α β lam Ts δ : ℝ) :
    expEnergyPenalty α β lam Ts δ =
      (Real.exp (-(lam * Ts)) * (β - lam * (β * δ + α)) +
        lam * (β * δ + α + Real.exp (-(lam * δ)) * (β * Ts + α)) - β) /
        (lam * (1 - Real.exp (-(lam * Ts)))) :=
  rfl

/-- Closed-form energy penalty $\mathcal{E}(T_s) =
\frac{\alpha \lambda + \beta(e^{-\lambda T_s} + \lambda T_s - 1)}{\lambda(1 - e^{-\lambda T_s})}$
for an exponential TTE distribution of rate $\lambda > 0$ under a purely periodic policy. -/
noncomputable def expPeriodicPenalty (α β lam Ts : ℝ) : ℝ :=
  (α * lam + β * (Real.exp (-(lam * Ts)) + lam * Ts - 1)) /
    (lam * (1 - Real.exp (-(lam * Ts))))

/-- Definitional expansion of `expPeriodicPenalty`. -/
theorem expPeriodicPenalty_def (α β lam Ts : ℝ) :
    expPeriodicPenalty α β lam Ts =
      (α * lam + β * (Real.exp (-(lam * Ts)) + lam * Ts - 1)) /
        (lam * (1 - Real.exp (-(lam * Ts)))) :=
  rfl

@[simp]
theorem expEnergyPenalty_self (α β lam Ts : ℝ) :
    expEnergyPenalty α β lam Ts Ts = expPeriodicPenalty α β lam Ts := by
  rw [expEnergyPenalty_def, expPeriodicPenalty_def]
  ring_nf

/-- Decomposition of `expEnergyPenalty` into weighted expected sample count and wait time. -/
theorem expEnergyPenalty_eq_weighted_sum (α β : ℝ) {lam Ts : ℝ}
    (hlam : 0 < lam) (hTs : 0 < Ts) (δ : ℝ) :
    expEnergyPenalty α β lam Ts δ =
      α * expExpectedSamples lam Ts δ + β * expExpectedWait lam Ts δ := by
  rw [expEnergyPenalty_def, expExpectedSamples_def, expExpectedWait_def]
  have hne : 1 - Real.exp (-(lam * Ts)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- Decomposition of `expPeriodicPenalty` into weighted periodic sample count and wait time. -/
theorem expPeriodicPenalty_eq_weighted_sum (α β : ℝ) {lam Ts : ℝ}
    (hlam : 0 < lam) (hTs : 0 < Ts) :
    expPeriodicPenalty α β lam Ts =
      α * expExpectedSamples lam Ts Ts + β * expExpectedWait lam Ts Ts := by
  simpa using expEnergyPenalty_eq_weighted_sum α β hlam hTs Ts

/-- Closed-form system energy penalty for physical system parameters `sys` under policy
$\pi = (T_s, \delta)$. -/
noncomputable def systemExpEnergyPenalty (sys : FeedbackSystemParams) (lam Ts δ : ℝ) : ℝ :=
  expEnergyPenalty sys.sampleWeight sys.waitWeight lam Ts δ

/-- Definitional expansion of `systemExpEnergyPenalty`. -/
theorem systemExpEnergyPenalty_def (sys : FeedbackSystemParams) (lam Ts δ : ℝ) :
    systemExpEnergyPenalty sys lam Ts δ =
      expEnergyPenalty sys.sampleWeight sys.waitWeight lam Ts δ :=
  rfl

/-- Closed-form periodic system energy penalty for physical system parameters `sys`. -/
noncomputable def systemExpPeriodicPenalty (sys : FeedbackSystemParams) (lam Ts : ℝ) : ℝ :=
  expPeriodicPenalty sys.sampleWeight sys.waitWeight lam Ts

/-- Definitional expansion of `systemExpPeriodicPenalty`. -/
theorem systemExpPeriodicPenalty_def (sys : FeedbackSystemParams) (lam Ts : ℝ) :
    systemExpPeriodicPenalty sys lam Ts =
      expPeriodicPenalty sys.sampleWeight sys.waitWeight lam Ts :=
  rfl

@[simp]
theorem systemExpEnergyPenalty_self (sys : FeedbackSystemParams) (lam Ts : ℝ) :
    systemExpEnergyPenalty sys lam Ts Ts = systemExpPeriodicPenalty sys lam Ts := by
  rw [systemExpEnergyPenalty_def, systemExpPeriodicPenalty_def, expEnergyPenalty_self]

/-! ### Probabilistic Expectations and Energy Penalty Under Exponential Law -/

private lemma policy_point_nonneg (π : SamplingPolicy) (k : ℕ) :
    0 ≤ (k : ℝ) * π.Ts + π.offset :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg k) π.ts_pos.le) π.offset_pos.le

private lemma summable_exp_neg_linear {lam Ts : ℝ} (hlam : 0 < lam) (hTs : 0 < Ts) (δ : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (-(lam * ((k : ℝ) * Ts + δ)))) := by
  have hterm : (fun k : ℕ ↦ Real.exp (-(lam * ((k : ℝ) * Ts + δ)))) =
      fun k : ℕ ↦ Real.exp (-(lam * δ)) * (Real.exp (-(lam * Ts))) ^ k := by
    ext k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hterm]
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left _

private lemma tsum_exp_neg_linear {lam Ts : ℝ} (hlam : 0 < lam) (hTs : 0 < Ts) (δ : ℝ) :
    (∑' k : ℕ, Real.exp (-(lam * ((k : ℝ) * Ts + δ)))) =
      Real.exp (-(lam * δ)) / (1 - Real.exp (-(lam * Ts))) := by
  have hterm : (fun k : ℕ ↦ Real.exp (-(lam * ((k : ℝ) * Ts + δ)))) =
      fun k : ℕ ↦ Real.exp (-(lam * δ)) * (Real.exp (-(lam * Ts))) ^ k := by
    ext k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by nlinarith)),
    div_eq_mul_inv]

/-- Summability of the sample-count tail probabilities under an exponential TTE law of rate
$\lambda > 0$. -/
theorem summable_one_sub_cdf_expMeasure {lam : ℝ} (hlam : 0 < lam) (π : SamplingPolicy) :
    Summable (fun k : ℕ ↦ 1 - cdf (expMeasure lam) ((k : ℝ) * π.Ts + π.offset)) := by
  have hcongr : (fun k : ℕ ↦ 1 - cdf (expMeasure lam) ((k : ℝ) * π.Ts + π.offset)) =
      fun k : ℕ ↦ Real.exp (-(lam * ((k : ℝ) * π.Ts + π.offset))) := by
    ext k
    rw [cdf_expMeasure_eq hlam, ite_eq_left (policy_point_nonneg π k)]
    ring
  rw [hcongr]
  exact summable_exp_neg_linear hlam π.ts_pos π.offset

/-- Integrability of the sample count $\mathcal{S}$ under an exponential TTE law. -/
theorem integrable_sampleCount_expMeasure (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (expMeasure lam) P) :
    Integrable (fun ω ↦ (sampleCount π (T ω) : ℝ)) P :=
  integrable_sampleCount_of_summable_one_sub_cdf π hT
    (summable_one_sub_cdf_expMeasure (TauCeti.Probability.pos_of_hasLaw_expMeasure hT) π)

/-- Expected sample count $\mathbb{E}[\mathcal{S}] =
1 + \frac{e^{-\lambda \delta}}{1 - e^{-\lambda T_s}}$ under an exponential TTE law. -/
theorem integral_sampleCount_expMeasure (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (expMeasure lam) P) :
    ∫ ω, (sampleCount π (T ω) : ℝ) ∂P = expExpectedSamples lam π.Ts π.offset := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hT
  rw [integral_sampleCount_eq_tsum_one_sub_cdf π hT (summable_one_sub_cdf_expMeasure hlam π),
    expExpectedSamples_def]
  congr 1
  have hcongr : (fun k : ℕ ↦ 1 - cdf (expMeasure lam) ((k : ℝ) * π.Ts + π.offset)) =
      fun k : ℕ ↦ Real.exp (-(lam * ((k : ℝ) * π.Ts + π.offset))) := by
    ext k
    rw [cdf_expMeasure_eq hlam, ite_eq_left (policy_point_nonneg π k)]
    ring
  rw [hcongr, tsum_exp_neg_linear hlam π.ts_pos π.offset]

/-- Expected sample count $\mathbb{E}[\mathcal{S}] = \frac{1}{1 - e^{-\lambda T_s}}$ under
an exponential TTE law and a purely periodic policy. -/
theorem integral_sampleCount_expMeasure_periodic (Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P) :
    ∫ ω, (sampleCount (SamplingPolicy.periodic Ts hTs) (T ω) : ℝ) ∂P =
      (1 - Real.exp (-(lam * Ts)))⁻¹ := by
  rw [integral_sampleCount_expMeasure (SamplingPolicy.periodic Ts hTs) hT,
    SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset,
    expExpectedSamples_self (TauCeti.Probability.pos_of_hasLaw_expMeasure hT) hTs]

private lemma intervalIntegral_exp_sub_const {lam c b : ℝ} (hlam : 0 < lam) :
    ∫ w in (0 : ℝ)..b, (c * Real.exp (lam * w) - c) =
      c * ((Real.exp (lam * b) - 1) / lam - b) := by
  let F : ℝ → ℝ := fun w ↦ c * (Real.exp (lam * w) / lam) - c * w
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) b, HasDerivAt F (c * Real.exp (lam * w) - c) w := by
    intro w _
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (Real.exp (lam * w) * lam) w := by
      simpa using ((hasDerivAt_id w).const_mul lam).exp
    have hF : HasDerivAt F (c * (Real.exp (lam * w) * lam / lam) - c * 1) w :=
      ((hexp.div_const lam).const_mul c).sub ((hasDerivAt_id w).const_mul c)
    convert hF using 1
    field_simp [hlam.ne']
  have hint : IntervalIntegrable (fun w : ℝ ↦ c * Real.exp (lam * w) - c) volume 0 b :=
    ((continuous_const.mul (continuous_const.mul continuous_id).rexp).sub
      continuous_const).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.exp_zero, sub_zero]
  ring

private lemma intervalIntegral_one_sub_exp {lam d a b : ℝ} (hlam : 0 < lam) :
    ∫ w in a..b, (1 - d * Real.exp (lam * w)) =
      (b - a) - d * (Real.exp (lam * b) - Real.exp (lam * a)) / lam := by
  let F : ℝ → ℝ := fun w ↦ w - d * (Real.exp (lam * w) / lam)
  have hderiv : ∀ w ∈ uIcc a b, HasDerivAt F (1 - d * Real.exp (lam * w)) w := by
    intro w _
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (Real.exp (lam * w) * lam) w := by
      simpa using ((hasDerivAt_id w).const_mul lam).exp
    have hF : HasDerivAt F (1 - d * (Real.exp (lam * w) * lam / lam)) w :=
      (hasDerivAt_id w).sub ((hexp.div_const lam).const_mul d)
    convert hF using 1
    field_simp [hlam.ne']
  have hint : IntervalIntegrable (fun w : ℝ ↦ 1 - d * Real.exp (lam * w)) volume a b :=
    (continuous_const.sub
      (continuous_const.mul (continuous_const.mul continuous_id).rexp)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- Expected wait time $\mathbb{E}[\mathcal{W}] =
\frac{(1 - \lambda \delta)e^{-\lambda T_s} + \lambda T_s e^{-\lambda \delta} +
\lambda \delta - 1}{\lambda(1 - e^{-\lambda T_s})}$ under an exponential TTE law. -/
theorem integral_waitTime_expMeasure (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (expMeasure lam) P) :
    ∫ ω, waitTime π (T ω) ∂P = expExpectedWait lam π.Ts π.offset := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hT
  rw [integral_waitTime_eq π hT (TauCeti.Probability.ae_pos_expMeasure lam)]
  have hfirst : ∀ k : ℕ,
      (∫ w in (0 : ℝ)..π.Ts,
        (cdf (expMeasure lam) ((k : ℝ) * π.Ts + π.offset) -
          cdf (expMeasure lam) ((k : ℝ) * π.Ts + π.offset - w))) =
        Real.exp (-(lam * ((k : ℝ) * π.Ts + π.offset))) *
          ((Real.exp (lam * π.Ts) - 1) / lam - π.Ts) := by
    intro k
    have hcongr : EqOn
        (fun w ↦ cdf (expMeasure lam) ((k : ℝ) * π.Ts + π.offset) -
          cdf (expMeasure lam) ((k : ℝ) * π.Ts + π.offset - w))
        (fun w ↦ Real.exp (-(lam * ((k : ℝ) * π.Ts + π.offset))) * Real.exp (lam * w) -
          Real.exp (-(lam * ((k : ℝ) * π.Ts + π.offset))))
        (uIcc 0 π.Ts) := by
      intro w hw
      rw [uIcc_of_le π.ts_pos.le] at hw
      have hk1 : 0 ≤ (k : ℝ) * π.Ts + π.offset := policy_point_nonneg π k
      have hk2 : 0 ≤ (k : ℝ) * π.Ts + π.offset - w := by
        have hk0 : 0 ≤ (k : ℝ) * π.Ts := mul_nonneg (Nat.cast_nonneg k) π.ts_pos.le
        linarith [hw.2, π.ts_le_offset]
      have hcdf1 := cdf_expMeasure_eq hlam ((k : ℝ) * π.Ts + π.offset)
      have hcdf2 := cdf_expMeasure_eq hlam ((k : ℝ) * π.Ts + π.offset - w)
      simp only [hcdf1, hcdf2, ite_eq_left hk1, ite_eq_left hk2]
      have hexp : Real.exp (-(lam * ((k : ℝ) * π.Ts + π.offset - w))) =
          Real.exp (-(lam * ((k : ℝ) * π.Ts + π.offset))) * Real.exp (lam * w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_exp_sub_const hlam]
  have hsecond :
      (∫ w in π.Ts..π.offset, cdf (expMeasure lam) (π.offset - w)) =
        (π.offset - π.Ts) -
          Real.exp (-(lam * π.offset)) *
            (Real.exp (lam * π.offset) - Real.exp (lam * π.Ts)) / lam := by
    have hcongr : EqOn
        (fun w ↦ cdf (expMeasure lam) (π.offset - w))
        (fun w ↦ 1 - Real.exp (-(lam * π.offset)) * Real.exp (lam * w))
        (uIcc π.Ts π.offset) := by
      intro w hw
      rw [uIcc_of_le π.ts_le_offset] at hw
      have hw_nonneg : 0 ≤ π.offset - w := sub_nonneg.mpr hw.2
      have hcdf := cdf_expMeasure_eq hlam (π.offset - w)
      simp only [hcdf, ite_eq_left hw_nonneg]
      have hexp : Real.exp (-(lam * (π.offset - w))) =
          Real.exp (-(lam * π.offset)) * Real.exp (lam * w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_one_sub_exp hlam]
  simp_rw [hfirst]
  rw [tsum_mul_right, tsum_exp_neg_linear hlam π.ts_pos π.offset, hsecond, expExpectedWait_def]
  have hexp_ts : Real.exp (lam * π.Ts) = (Real.exp (-(lam * π.Ts)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have hexp_off : Real.exp (lam * π.offset) = (Real.exp (-(lam * π.offset)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hexp_ts, hexp_off]
  set r := Real.exp (-(lam * π.Ts))
  set d := Real.exp (-(lam * π.offset))
  have hr_ne : r ≠ 0 := Real.exp_ne_zero _
  have hd_ne : d ≠ 0 := Real.exp_ne_zero _
  have hden_ne : 1 - r ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith [π.ts_pos])))
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- Expected wait time $\mathbb{E}[\mathcal{W}] =
\frac{e^{-\lambda T_s} + \lambda T_s - 1}{\lambda(1 - e^{-\lambda T_s})}$
under an exponential TTE law and a purely periodic policy. -/
theorem integral_waitTime_expMeasure_periodic (Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P) :
    ∫ ω, waitTime (SamplingPolicy.periodic Ts hTs) (T ω) ∂P =
      (Real.exp (-(lam * Ts)) + lam * Ts - 1) / (lam * (1 - Real.exp (-(lam * Ts)))) := by
  rw [integral_waitTime_expMeasure (SamplingPolicy.periodic Ts hTs) hT,
    SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset, expExpectedWait_self]

/-- Energy penalty $\mathcal{E}(\pi)$ under an exponential TTE law and general sampling policy
$\pi = (T_s, \delta)$. -/
theorem energyPenalty_expMeasure_offset (α β : ℝ) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P) :
    energyPenalty α β π T P = expEnergyPenalty α β lam π.Ts π.offset := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hT
  rw [energyPenalty_def, integral_sampleCount_expMeasure π hT,
    integral_waitTime_expMeasure π hT,
    ← expEnergyPenalty_eq_weighted_sum α β hlam π.ts_pos π.offset]

/-- Energy penalty $\mathcal{E}(\hat{\pi})$ under an exponential TTE law and purely periodic
policy $\hat{\pi} = (T_s, T_s)$. -/
theorem energyPenalty_expMeasure (α β Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P) :
    energyPenalty α β (SamplingPolicy.periodic Ts hTs) T P =
      expPeriodicPenalty α β lam Ts := by
  rw [energyPenalty_expMeasure_offset α β (SamplingPolicy.periodic Ts hTs) hT,
    SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset, expEnergyPenalty_self]

/-- System energy penalty under an exponential TTE law and general policy
$\pi = (T_s, \delta)$. -/
theorem systemEnergyPenalty_expMeasure_offset (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P) :
    systemEnergyPenalty sys π T P = systemExpEnergyPenalty sys lam π.Ts π.offset := by
  rw [systemEnergyPenalty_def, systemExpEnergyPenalty_def,
    energyPenalty_expMeasure_offset sys.sampleWeight sys.waitWeight π hT]

/-- System energy penalty under an exponential TTE law and purely periodic policy
$\hat{\pi} = (T_s, T_s)$. -/
theorem systemEnergyPenalty_expMeasure (sys : FeedbackSystemParams) (Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P) :
    systemEnergyPenalty sys (SamplingPolicy.periodic Ts hTs) T P =
      systemExpPeriodicPenalty sys lam Ts := by
  rw [systemEnergyPenalty_def, systemExpPeriodicPenalty_def,
    energyPenalty_expMeasure sys.sampleWeight sys.waitWeight Ts hTs hT]

/-! ### Derivatives and Convexity of the Periodic Penalty -/

/-- First derivative $\mathcal{E}'(T_s)$ of the periodic exponential energy penalty with respect to
$T_s$. -/
noncomputable def expPeriodicPenaltyDeriv (α β lam Ts : ℝ) : ℝ :=
  (β - Real.exp (-(lam * Ts)) * (β * lam * Ts + α * lam + β)) /
    (1 - Real.exp (-(lam * Ts))) ^ 2

/-- Definitional expansion of `expPeriodicPenaltyDeriv`. -/
theorem expPeriodicPenaltyDeriv_def (α β lam Ts : ℝ) :
    expPeriodicPenaltyDeriv α β lam Ts =
      (β - Real.exp (-(lam * Ts)) * (β * lam * Ts + α * lam + β)) /
        (1 - Real.exp (-(lam * Ts))) ^ 2 :=
  rfl

/-- Second derivative $\mathcal{E}''(T_s)$ of the periodic exponential energy penalty with
respect to $T_s$. -/
noncomputable def expPeriodicPenaltyDeriv2 (α β lam Ts : ℝ) : ℝ :=
  lam * Real.exp (-(lam * Ts)) *
    ((1 + Real.exp (-(lam * Ts))) * (β * lam * Ts + α * lam) +
      2 * β * (Real.exp (-(lam * Ts)) - 1)) /
    (1 - Real.exp (-(lam * Ts))) ^ 3

/-- Definitional expansion of `expPeriodicPenaltyDeriv2`. -/
theorem expPeriodicPenaltyDeriv2_def (α β lam Ts : ℝ) :
    expPeriodicPenaltyDeriv2 α β lam Ts =
      lam * Real.exp (-(lam * Ts)) *
        ((1 + Real.exp (-(lam * Ts))) * (β * lam * Ts + α * lam) +
          2 * β * (Real.exp (-(lam * Ts)) - 1)) /
        (1 - Real.exp (-(lam * Ts))) ^ 3 :=
  rfl

/-- Ratio-form expression of `expPeriodicPenaltyDeriv` for $\beta \ne 0$. -/
theorem expPeriodicPenaltyDeriv_eq (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam Ts : ℝ) :
    expPeriodicPenaltyDeriv α β lam Ts =
      β * (1 - Real.exp (-(lam * Ts)) * (lam * Ts + (α / β) * lam + 1)) /
        (1 - Real.exp (-(lam * Ts))) ^ 2 := by
  rw [expPeriodicPenaltyDeriv_def]
  field_simp

/-- Ratio-form expression of `expPeriodicPenaltyDeriv2` for $\beta \ne 0$. -/
theorem expPeriodicPenaltyDeriv2_eq (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam Ts : ℝ) :
    expPeriodicPenaltyDeriv2 α β lam Ts =
      β * lam * Real.exp (-(lam * Ts)) *
        ((1 + Real.exp (-(lam * Ts))) * (lam * Ts + (α / β) * lam) +
          2 * Real.exp (-(lam * Ts)) - 2) /
        (1 - Real.exp (-(lam * Ts))) ^ 3 := by
  rw [expPeriodicPenaltyDeriv2_def]
  field_simp
  ring

/-- First derivative of `expPeriodicPenalty α β lam` at $T_s > 0$ for $\lambda > 0$. -/
theorem hasDerivAt_expPeriodicPenalty (α β : ℝ) {lam Ts : ℝ}
    (hlam : 0 < lam) (hTs : 0 < Ts) :
    HasDerivAt (expPeriodicPenalty α β lam) (expPeriodicPenaltyDeriv α β lam Ts) Ts := by
  have hfn : expPeriodicPenalty α β lam =
      fun t ↦ (α * lam + β * (Real.exp (-(lam * t)) + lam * t - 1)) /
        (lam * (1 - Real.exp (-(lam * t)))) := by
    ext t
    exact expPeriodicPenalty_def α β lam t
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(lam * t)))
      (-lam * Real.exp (-(lam * Ts))) Ts := by
    simpa [mul_comm] using ((hasDerivAt_id Ts).const_mul (-lam)).exp
  have hnum : HasDerivAt (fun t : ℝ ↦ α * lam + β * (Real.exp (-(lam * t)) + lam * t - 1))
      (β * (-lam * Real.exp (-(lam * Ts)) + lam)) Ts := by
    simpa using ((hexp.add ((hasDerivAt_id Ts).const_mul lam)).sub_const 1).const_mul β
      |>.const_add (α * lam)
  have hden : HasDerivAt (fun t : ℝ ↦ lam * (1 - Real.exp (-(lam * t))))
      (lam * (lam * Real.exp (-(lam * Ts)))) Ts := by
    simpa using ((hasDerivAt_const Ts 1).sub hexp).const_mul lam
  have h1 : 1 - Real.exp (-(lam * Ts)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hden_ne : lam * (1 - Real.exp (-(lam * Ts))) ≠ 0 := mul_ne_zero hlam.ne' h1
  rw [hfn]
  convert hnum.div hden hden_ne using 1
  rw [expPeriodicPenaltyDeriv_def]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- Second derivative of `expPeriodicPenalty α β lam` at $T_s > 0$ for $\lambda > 0$. -/
theorem hasDerivAt_expPeriodicPenaltyDeriv (α β : ℝ) {lam Ts : ℝ}
    (hlam : 0 < lam) (hTs : 0 < Ts) :
    HasDerivAt (expPeriodicPenaltyDeriv α β lam) (expPeriodicPenaltyDeriv2 α β lam Ts) Ts := by
  have hfn : expPeriodicPenaltyDeriv α β lam =
      fun t ↦ (β - Real.exp (-(lam * t)) * (β * lam * t + α * lam + β)) /
        (1 - Real.exp (-(lam * t))) ^ 2 := by
    ext t
    exact expPeriodicPenaltyDeriv_def α β lam t
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(lam * t)))
      (-lam * Real.exp (-(lam * Ts))) Ts := by
    simpa [mul_comm] using ((hasDerivAt_id Ts).const_mul (-lam)).exp
  have hlin : HasDerivAt (fun t : ℝ ↦ β * lam * t + α * lam + β) (β * lam) Ts := by
    simpa using (((hasDerivAt_id Ts).const_mul (β * lam)).add_const (α * lam)).add_const β
  have hprod : HasDerivAt
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * (β * lam * t + α * lam + β))
      ((-lam * Real.exp (-(lam * Ts))) * (β * lam * Ts + α * lam + β) +
        Real.exp (-(lam * Ts)) * (β * lam)) Ts :=
    hexp.mul hlin
  have hnum : HasDerivAt
      (fun t : ℝ ↦ β - Real.exp (-(lam * t)) * (β * lam * t + α * lam + β))
      (-((-lam * Real.exp (-(lam * Ts))) * (β * lam * Ts + α * lam + β) +
        Real.exp (-(lam * Ts)) * (β * lam))) Ts := by
    simpa using hprod.const_sub β
  have hden : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-(lam * t))) ^ 2)
      (2 * (1 - Real.exp (-(lam * Ts))) * (lam * Real.exp (-(lam * Ts)))) Ts := by
    have hpow := (hexp.const_sub 1).pow 2
    convert hpow using 1
    ring
  have h1 : 1 - Real.exp (-(lam * Ts)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hden_ne : (1 - Real.exp (-(lam * Ts))) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  rw [hfn]
  convert hnum.div hden hden_ne using 1
  rw [expPeriodicPenaltyDeriv2_def]
  field_simp
  ring

private lemma exp_aux_pos {x : ℝ} (hx : 0 < x) :
    0 < (1 + Real.exp (-x)) * x + 2 * Real.exp (-x) - 2 := by
  let g1 : ℝ → ℝ := fun t ↦ Real.exp t * (t - 1) + 1
  have hg1_deriv : ∀ t : ℝ, HasDerivAt g1 (t * Real.exp t) t := by
    intro t
    have h : HasDerivAt (fun y : ℝ ↦ Real.exp y * (y - 1) + 1)
        (Real.exp t * (t - 1) + Real.exp t * 1) t :=
      ((Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).sub_const 1)).add_const 1
    convert h using 1
    ring
  have hg1_mono : StrictMonoOn g1 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hg1_deriv t).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro t ht
    rw [(hg1_deriv t).deriv]
    exact mul_pos ht (Real.exp_pos t)
  have hg1_pos : ∀ t : ℝ, 0 < t → 0 < g1 t := by
    intro t ht
    have h0 : g1 0 = 0 := by simp [g1]
    rw [← h0]
    exact hg1_mono (Set.mem_Ici.mpr le_rfl) ht.le ht
  let g2 : ℝ → ℝ := fun t ↦ Real.exp t * (t - 2) + t + 2
  have hg2_deriv : ∀ t : ℝ, HasDerivAt g2 (g1 t) t := by
    intro t
    have h : HasDerivAt (fun y : ℝ ↦ Real.exp y * (y - 2) + y + 2)
        (Real.exp t * (t - 2) + Real.exp t * 1 + 1) t :=
      (((Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).sub_const 2)).add
        (hasDerivAt_id t)).add_const 2
    convert h using 1
    dsimp [g1]
    ring
  have hg2_mono : StrictMonoOn g2 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hg2_deriv t).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro t ht
    rw [(hg2_deriv t).deriv]
    exact hg1_pos t ht
  have hg2_pos : 0 < g2 x := by
    have h0 : g2 0 = 0 := by simp [g2]
    rw [← h0]
    exact hg2_mono (Set.mem_Ici.mpr le_rfl) hx.le hx
  have hfactor : (1 + Real.exp (-x)) * x + 2 * Real.exp (-x) - 2 = Real.exp (-x) * g2 x := by
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (1 + Real.exp (-x)) * x + 2 * Real.exp (-x) - 2
        = 1 * (x - 2) + x * Real.exp (-x) + 2 * Real.exp (-x) := by ring
      _ = (Real.exp (-x) * Real.exp x) * (x - 2) + x * Real.exp (-x) + 2 * Real.exp (-x) := by
          rw [hexp]
      _ = Real.exp (-x) * g2 x := by
          dsimp [g2]
          ring
  rw [hfactor]
  exact mul_pos (Real.exp_pos (-x)) hg2_pos

/-- Strict positivity of the second derivative `expPeriodicPenaltyDeriv2 α β lam Ts` for
$\lambda > 0$, $\alpha \ge 0$, $\beta > 0$, and $T_s > 0$. -/
theorem expPeriodicPenaltyDeriv2_pos {α β lam Ts : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α) (hβ : 0 < β) (hTs : 0 < Ts) :
    0 < expPeriodicPenaltyDeriv2 α β lam Ts := by
  rw [expPeriodicPenaltyDeriv2_def]
  have hx : 0 < lam * Ts := mul_pos hlam hTs
  have haux := exp_aux_pos hx
  have hnum_split : (1 + Real.exp (-(lam * Ts))) * (β * lam * Ts + α * lam) +
      2 * β * (Real.exp (-(lam * Ts)) - 1) =
      α * lam * (1 + Real.exp (-(lam * Ts))) +
        β * ((1 + Real.exp (-(lam * Ts))) * (lam * Ts) + 2 * Real.exp (-(lam * Ts)) - 2) := by
    ring
  have hnum : 0 < (1 + Real.exp (-(lam * Ts))) * (β * lam * Ts + α * lam) +
      2 * β * (Real.exp (-(lam * Ts)) - 1) := by
    rw [hnum_split]
    have h1 : 0 ≤ α * lam * (1 + Real.exp (-(lam * Ts))) := by positivity
    have h2 : 0 < β * ((1 + Real.exp (-(lam * Ts))) * (lam * Ts) +
        2 * Real.exp (-(lam * Ts)) - 2) := mul_pos hβ haux
    linarith
  have hden : 0 < (1 - Real.exp (-(lam * Ts))) ^ 3 :=
    pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) 3
  exact div_pos (mul_pos (mul_pos hlam (Real.exp_pos _)) hnum) hden

/-- Nonnegativity of the second derivative `expPeriodicPenaltyDeriv2 α β lam Ts` for
$\lambda > 0$, $\alpha \ge 0$, $\beta \ge 0$, and $T_s > 0$. -/
theorem expPeriodicPenaltyDeriv2_nonneg {α β lam Ts : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hTs : 0 < Ts) :
    0 ≤ expPeriodicPenaltyDeriv2 α β lam Ts := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [expPeriodicPenaltyDeriv2_def]
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    have hden : 0 ≤ (1 - Real.exp (-(lam * Ts))) ^ 3 :=
      pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) 3
    positivity
  · exact (expPeriodicPenaltyDeriv2_pos hlam hα hβ_pos hTs).le

/-- Strict convexity of `expPeriodicPenalty α β lam` on $(0, \infty)$ for $\lambda > 0$,
$\alpha > 0$, and $\beta > 0$. -/
theorem strictConvexOn_expPeriodicPenalty {α β lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (expPeriodicPenalty α β lam) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact fun Ts hTs ↦
      (hasDerivAt_expPeriodicPenalty α β hlam hTs).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro Ts hTs
    have hderiv_eq : EqOn (deriv (expPeriodicPenalty α β lam))
        (expPeriodicPenaltyDeriv α β lam) (Ioi 0) :=
      deriv_eqOn isOpen_Ioi fun x hx ↦
        (hasDerivAt_expPeriodicPenalty α β hlam hx).hasDerivWithinAt
    have hderiv2 : HasDerivWithinAt (deriv (expPeriodicPenalty α β lam))
        (expPeriodicPenaltyDeriv2 α β lam Ts) (Ioi 0) Ts :=
      (hasDerivAt_expPeriodicPenaltyDeriv α β hlam hTs).hasDerivWithinAt.congr
        (fun x hx ↦ hderiv_eq hx) (hderiv_eq hTs)
    change 0 < deriv (deriv (expPeriodicPenalty α β lam)) Ts
    rw [(hderiv2.hasDerivAt (Ioi_mem_nhds hTs)).deriv]
    exact expPeriodicPenaltyDeriv2_pos hlam hα.le hβ hTs

/-- Convexity of `expPeriodicPenalty α β lam` on $(0, \infty)$ for $\lambda > 0$,
$\alpha \ge 0$, and $\beta > 0$. -/
theorem convexOn_expPeriodicPenalty {α β lam : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α) (hβ : 0 < β) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (expPeriodicPenalty α β lam) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := expPeriodicPenaltyDeriv α β lam) (f'' := expPeriodicPenaltyDeriv2 α β lam)
    ?_ ?_ ?_ ?_
  · exact fun Ts hTs ↦
      (hasDerivAt_expPeriodicPenalty α β hlam hTs).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun Ts hTs ↦ (hasDerivAt_expPeriodicPenalty α β hlam hTs).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun Ts hTs ↦ (hasDerivAt_expPeriodicPenaltyDeriv α β hlam hTs).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun Ts hTs ↦ expPeriodicPenaltyDeriv2_nonneg hlam hα hβ.le hTs

/-- Convexity of the expected energy penalty under an exponential TTE law as a function of
the periodic sampling interval $T_s > 0$. -/
theorem convexOn_energyPenalty_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (expMeasure lam) P) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun Ts ↦ if h : 0 < Ts then
        energyPenalty α β (SamplingPolicy.periodic Ts h) T P else 0) := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hT
  refine (convexOn_expPeriodicPenalty hlam hα hβ).congr fun Ts hTs ↦ ?_
  split_ifs with h
  · exact (energyPenalty_expMeasure α β Ts h hT).symm
  · exact False.elim (h hTs)

/-- Strict convexity of the expected energy penalty under an exponential TTE law as a function of
the periodic sampling interval $T_s > 0$ when $\alpha > 0$ and $\beta > 0$. -/
theorem strictConvexOn_energyPenalty_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (expMeasure lam) P) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun Ts ↦ if h : 0 < Ts then
        energyPenalty α β (SamplingPolicy.periodic Ts h) T P else 0) := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hT
  refine (strictConvexOn_expPeriodicPenalty hlam hα hβ).congr fun Ts hTs ↦ ?_
  split_ifs with h
  · exact (energyPenalty_expMeasure α β Ts h hT).symm
  · exact False.elim (h hTs)

/-! ### Optimal Periodic Sampling Interval -/

/-- Existence and uniqueness of the positive optimal periodic sampling interval $T_s^\# > 0$
solving $e^{\lambda T_s} - \lambda T_s = \frac{\alpha}{\beta}\lambda + 1$ for
$\lambda, \alpha, \beta > 0$. -/
theorem existsUnique_expOptInterval {α β lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    ∃! Ts : ℝ, 0 < Ts ∧ Real.exp (lam * Ts) - lam * Ts = (α / β) * lam + 1 := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp x - x
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (Real.exp x - 1) x :=
    fun x ↦ (Real.hasDerivAt_exp x).sub (hasDerivAt_id x)
  have hφ_mono : StrictMonoOn φ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(hφ_deriv x).deriv]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  let c : ℝ := (α / β) * lam
  have hc : 0 < c := mul_pos (div_pos hα hβ) hlam
  let X : ℝ := 2 * Real.sqrt c + 1
  have hX_pos : 0 < X := by positivity
  have hlo : φ 0 ≤ c + 1 := by
    simp only [φ, Real.exp_zero, sub_zero]
    linarith
  have hhi : c + 1 ≤ φ X := by
    have hexp_half : X / 2 + 1 ≤ Real.exp (X / 2) := Real.add_one_le_exp (X / 2)
    have hhalf_nn : 0 ≤ X / 2 + 1 := by positivity
    have hsq : (X / 2 + 1) ^ 2 ≤ Real.exp X := by
      calc (X / 2 + 1) ^ 2 ≤ (Real.exp (X / 2)) ^ 2 := by gcongr
        _ = Real.exp (X / 2) * Real.exp (X / 2) := sq _
        _ = Real.exp X := by rw [← Real.exp_add, add_halves]
    have hpoly : c + 1 ≤ (X / 2 + 1) ^ 2 - X := by
      have hsqrt_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hsqrt_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
      have hid : (X / 2 + 1) ^ 2 - X = Real.sqrt c ^ 2 + Real.sqrt c + 5 / 4 := by
        dsimp [X]
        ring
      rw [hid, hsqrt_sq]
      linarith
    have hφX : φ X = Real.exp X - X := rfl
    linarith
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hX_pos.le
    (fun y _ ↦ (hφ_deriv y).continuousAt.continuousWithinAt) ⟨hlo, hhi⟩
  have hx_ne : x ≠ 0 := by
    rintro rfl
    simp only [φ, Real.exp_zero, sub_zero] at hx_eq
    linarith
  have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 hx_ne.symm
  refine ⟨x / lam, ⟨div_pos hx_pos hlam, ?_⟩, ?_⟩
  · have hmul : lam * (x / lam) = x := mul_div_cancel₀ x hlam.ne'
    rw [hmul]
    exact hx_eq
  · rintro Ts ⟨hTs_pos, hTs_eq⟩
    have h1 : lam * Ts ∈ Set.Ici (0 : ℝ) := (mul_pos hlam hTs_pos).le
    have h2 : lam * (x / lam) ∈ Set.Ici (0 : ℝ) := by
      rw [mul_div_cancel₀ x hlam.ne']
      exact hx_pos.le
    have hφ_eq : φ (lam * Ts) = φ (lam * (x / lam)) := by
      dsimp only [φ]
      rw [mul_div_cancel₀ x hlam.ne', hTs_eq, ← hx_eq]
    exact mul_left_cancel₀ hlam.ne' (hφ_mono.injOn h1 h2 hφ_eq)

/-- Unique positive optimal periodic sampling interval $T_s^\# > 0$ solving
$e^{\lambda T_s} - \lambda T_s = \frac{\alpha}{\beta}\lambda + 1$ for $\lambda, \alpha, \beta > 0$
(and $0$ outside the positive parameter domain). -/
noncomputable def expOptInterval (α β lam : ℝ) : ℝ :=
  if h : 0 < lam ∧ 0 < α ∧ 0 < β then
    Classical.choose (existsUnique_expOptInterval h.1 h.2.1 h.2.2).exists
  else 0

/-- Definitional expansion of `expOptInterval`. -/
theorem expOptInterval_def (α β lam : ℝ) :
    expOptInterval α β lam =
      if h : 0 < lam ∧ 0 < α ∧ 0 < β then
        Classical.choose (existsUnique_expOptInterval h.1 h.2.1 h.2.2).exists
      else 0 :=
  rfl

/-- Positivity of the optimal periodic sampling interval `expOptInterval α β lam`. -/
theorem expOptInterval_pos {α β lam : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    0 < expOptInterval α β lam := by
  have h : 0 < lam ∧ 0 < α ∧ 0 < β := ⟨hlam, hα, hβ⟩
  rw [expOptInterval_def, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_expOptInterval hlam hα hβ).exists).1

/-- Characteristic transcendental equation $e^{\lambda T_s^\#} - \lambda T_s^\# =
\frac{\alpha}{\beta}\lambda + 1$ satisfied by `expOptInterval α β lam`. -/
theorem expOptInterval_spec {α β lam : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    Real.exp (lam * expOptInterval α β lam) - lam * expOptInterval α β lam =
      (α / β) * lam + 1 := by
  have h : 0 < lam ∧ 0 < α ∧ 0 < β := ⟨hlam, hα, hβ⟩
  rw [expOptInterval_def, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_expOptInterval hlam hα hβ).exists).2

/-- Uniqueness characterization of `expOptInterval α β lam` among positive reals. -/
theorem expOptInterval_eq_of_spec {α β lam Ts : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) (hTs : 0 < Ts)
    (hspec : Real.exp (lam * Ts) - lam * Ts = (α / β) * lam + 1) :
    expOptInterval α β lam = Ts :=
  (existsUnique_expOptInterval hlam hα hβ).unique
    ⟨expOptInterval_pos hlam hα hβ, expOptInterval_spec hlam hα hβ⟩ ⟨hTs, hspec⟩

/-- Vanishing of the first derivative of `expPeriodicPenalty α β lam` at
`expOptInterval α β lam`. -/
theorem expPeriodicPenaltyDeriv_expOptInterval_eq_zero {α β lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    expPeriodicPenaltyDeriv α β lam (expOptInterval α β lam) = 0 := by
  set Ts := expOptInterval α β lam
  have hspec : Real.exp (lam * Ts) - lam * Ts = (α / β) * lam + 1 :=
    expOptInterval_spec hlam hα hβ
  have hexp : Real.exp (-(lam * Ts)) = (Real.exp (lam * Ts))⁻¹ := Real.exp_neg (lam * Ts)
  have hne_exp : Real.exp (lam * Ts) ≠ 0 := Real.exp_ne_zero _
  have hβ_ne : β ≠ 0 := hβ.ne'
  rw [expPeriodicPenaltyDeriv_def, hexp]
  have hnum : β - (Real.exp (lam * Ts))⁻¹ * (β * lam * Ts + α * lam + β) = 0 := by
    have h1 : Real.exp (lam * Ts) = (α / β) * lam + 1 + lam * Ts := by linarith
    field_simp
    rw [h1]
    field_simp
    ring
  rw [hnum, zero_div]

/-- Closed-form value $\mathcal{E}(T_s^\#) = \alpha + \beta T_s^\#$ of the periodic energy
penalty at the optimal sampling interval $T_s^\#$. -/
theorem expPeriodicPenalty_at_expOptInterval {α β lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    expPeriodicPenalty α β lam (expOptInterval α β lam) =
      α + β * expOptInterval α β lam := by
  set Ts := expOptInterval α β lam
  have hTs : 0 < Ts := expOptInterval_pos hlam hα hβ
  have hspec : Real.exp (lam * Ts) - lam * Ts = (α / β) * lam + 1 :=
    expOptInterval_spec hlam hα hβ
  have hexp : Real.exp (-(lam * Ts)) = (Real.exp (lam * Ts))⁻¹ := Real.exp_neg (lam * Ts)
  have hne_exp : Real.exp (lam * Ts) ≠ 0 := Real.exp_ne_zero _
  have hne_den : 1 - (Real.exp (lam * Ts))⁻¹ ≠ 0 := by
    rw [← hexp]
    exact sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hspec' : Real.exp (lam * Ts) * β - lam * Ts * β = α * lam + β := by
    calc Real.exp (lam * Ts) * β - lam * Ts * β
        = (Real.exp (lam * Ts) - lam * Ts) * β := by ring
      _ = (α / β * lam + 1) * β := by rw [hspec]
      _ = α * lam + β := by field_simp
  have h1 : Real.exp (lam * Ts) = (α * lam + β * lam * Ts + β) / β := by
    field_simp
    linarith
  have hpos_den : α * lam + β * lam * Ts ≠ 0 := by positivity
  rw [expPeriodicPenalty_def, hexp]
  field_simp
  rw [h1]
  field_simp
  ring

/-- Scale invariance: `expOptInterval α β lam` depends on $\alpha$ and $\beta$ only through
their ratio $\alpha / \beta$. -/
theorem expOptInterval_eq_of_div_eq {α₁ β₁ α₂ β₂ lam : ℝ}
    (hlam : 0 < lam) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hdiv : α₁ / β₁ = α₂ / β₂) :
    expOptInterval α₁ β₁ lam = expOptInterval α₂ β₂ lam := by
  refine (expOptInterval_eq_of_spec hlam hα₂ hβ₂ (expOptInterval_pos hlam hα₁ hβ₁) ?_).symm
  rw [← hdiv]
  exact expOptInterval_spec hlam hα₁ hβ₁

/-- System-parameter invariance: for physical system parameters `sys`, the optimal periodic
sampling interval depends on power and delay parameters only through the communication delay
$\tau_c$ and the power ratio $P_c / P_0$. -/
theorem expOptInterval_eq_of_system (sys : FeedbackSystemParams) {lam : ℝ} (hlam : 0 < lam) :
    expOptInterval sys.sampleWeight sys.waitWeight lam =
      expOptInterval (sys.commDelay * (sys.commPower / sys.idlePower - 1)) 1 lam := by
  have hratio : 0 < sys.commDelay * (sys.commPower / sys.idlePower - 1) := by
    have hgt : 1 < sys.commPower / sys.idlePower :=
      (one_lt_div sys.idlePower_pos).mpr sys.idlePower_lt_commPower
    exact mul_pos sys.commDelay_pos (sub_pos.mpr hgt)
  refine expOptInterval_eq_of_div_eq hlam sys.sampleWeight_pos sys.waitWeight_pos
    hratio zero_lt_one ?_
  rw [FeedbackSystemParams.sampleWeight_def, FeedbackSystemParams.waitWeight_def]
  field_simp [sys.idlePower_pos.ne']

/-- Two physical systems with identical communication delay $\tau_c$ and power ratio $P_c / P_0$
share the same optimal periodic sampling interval for every rate $\lambda > 0$. -/
theorem expOptInterval_system_congr {sys₁ sys₂ : FeedbackSystemParams}
    (hdelay : sys₁.commDelay = sys₂.commDelay)
    (hratio : sys₁.commPower / sys₁.idlePower = sys₂.commPower / sys₂.idlePower)
    {lam : ℝ} (hlam : 0 < lam) :
    expOptInterval sys₁.sampleWeight sys₁.waitWeight lam =
      expOptInterval sys₂.sampleWeight sys₂.waitWeight lam := by
  rw [expOptInterval_eq_of_system sys₁ hlam, expOptInterval_eq_of_system sys₂ hlam, hdelay, hratio]

/-! ### Offset Irrelevance and Global Optimality -/

/-- Exact excess energy-penalty decomposition comparing any $(T_s, \delta)$ with $T_s > 0$
against the optimal periodic sampling interval $T_s^\#$. -/
theorem expEnergyPenalty_sub_opt_eq {α β lam Ts : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) (hTs : 0 < Ts) (δ : ℝ) :
    expEnergyPenalty α β lam Ts δ -
        expPeriodicPenalty α β lam (expOptInterval α β lam) =
      (β / lam) * (Real.exp (-(lam * (δ - expOptInterval α β lam))) +
          lam * (δ - expOptInterval α β lam) - 1) +
        (β * Real.exp (-(lam * δ)) / (lam * (1 - Real.exp (-(lam * Ts))))) *
          (Real.exp (-(lam * (Ts - expOptInterval α β lam))) +
            lam * (Ts - expOptInterval α β lam) - 1) := by
  set Topt := expOptInterval α β lam
  have hspec : Real.exp (lam * Topt) - lam * Topt = (α / β) * lam + 1 :=
    expOptInterval_spec hlam hα hβ
  rw [expPeriodicPenalty_at_expOptInterval hlam hα hβ, expEnergyPenalty_def]
  have hexp1 : Real.exp (-(lam * (δ - Topt))) =
      Real.exp (-(lam * δ)) * Real.exp (lam * Topt) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-(lam * (Ts - Topt))) =
      Real.exp (-(lam * Ts)) * Real.exp (lam * Topt) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp1, hexp2]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hden : 1 - Real.exp (-(lam * Ts)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hTopt_exp : Real.exp (lam * Topt) = (α / β) * lam + 1 + lam * Topt := by linarith
  field_simp
  rw [hTopt_exp]
  field_simp
  ring

/-- Global optimality of `expOptInterval α β lam` over all positive sampling intervals $T_s > 0$
and all offsets $\delta \in \mathbb{R}$. -/
theorem expPeriodicPenalty_le_expEnergyPenalty {α β lam Ts : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) (hTs : 0 < Ts) (δ : ℝ) :
    expPeriodicPenalty α β lam (expOptInterval α β lam) ≤
      expEnergyPenalty α β lam Ts δ := by
  rw [← sub_nonneg, expEnergyPenalty_sub_opt_eq hlam hα hβ hTs δ]
  set Topt := expOptInterval α β lam
  have h1 : 0 ≤ Real.exp (-(lam * (δ - Topt))) + lam * (δ - Topt) - 1 := by
    linarith [Real.add_one_le_exp (-(lam * (δ - Topt)))]
  have h2 : 0 ≤ Real.exp (-(lam * (Ts - Topt))) + lam * (Ts - Topt) - 1 := by
    linarith [Real.add_one_le_exp (-(lam * (Ts - Topt)))]
  have hden : 0 < 1 - Real.exp (-(lam * Ts)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hc1 : 0 ≤ β / lam := by positivity
  have hc2 : 0 ≤ β * Real.exp (-(lam * δ)) / (lam * (1 - Real.exp (-(lam * Ts)))) := by
    positivity
  exact add_nonneg (mul_nonneg hc1 h1) (mul_nonneg hc2 h2)

/-- Uniqueness of the global minimizer $(T_s^\#, T_s^\#)$ for `expEnergyPenalty` on
$(0, \infty) \times \mathbb{R}$. -/
theorem expEnergyPenalty_eq_opt_iff {α β lam Ts : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) (hTs : 0 < Ts) (δ : ℝ) :
    expEnergyPenalty α β lam Ts δ =
        expPeriodicPenalty α β lam (expOptInterval α β lam) ↔
      Ts = expOptInterval α β lam ∧ δ = expOptInterval α β lam := by
  set Topt := expOptInterval α β lam
  constructor
  · intro heq
    rw [← sub_eq_zero, expEnergyPenalty_sub_opt_eq hlam hα hβ hTs δ] at heq
    have h1 : 0 ≤ Real.exp (-(lam * (δ - Topt))) + lam * (δ - Topt) - 1 := by
      linarith [Real.add_one_le_exp (-(lam * (δ - Topt)))]
    have h2 : 0 ≤ Real.exp (-(lam * (Ts - Topt))) + lam * (Ts - Topt) - 1 := by
      linarith [Real.add_one_le_exp (-(lam * (Ts - Topt)))]
    have hden : 0 < 1 - Real.exp (-(lam * Ts)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hc1 : 0 < β / lam := div_pos hβ hlam
    have hc2 : 0 < β * Real.exp (-(lam * δ)) / (lam * (1 - Real.exp (-(lam * Ts)))) :=
      div_pos (mul_pos hβ (Real.exp_pos _)) (mul_pos hlam hden)
    obtain ⟨hterm1, hterm2⟩ :=
      (add_eq_zero_iff_of_nonneg (mul_nonneg hc1.le h1) (mul_nonneg hc2.le h2)).1 heq
    have hz1 : -(lam * (δ - Topt)) = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      have hpos : 0 < Real.exp (-(lam * (δ - Topt))) + lam * (δ - Topt) - 1 := by linarith
      exact (mul_pos hc1 hpos).ne' hterm1
    have hz2 : -(lam * (Ts - Topt)) = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      have hpos : 0 < Real.exp (-(lam * (Ts - Topt))) + lam * (Ts - Topt) - 1 := by linarith
      exact (mul_pos hc2 hpos).ne' hterm2
    have hδ : δ = Topt := by
      have : lam * (δ - Topt) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlam.ne')
    have hTs_eq : Ts = Topt := by
      have : lam * (Ts - Topt) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlam.ne')
    exact ⟨hTs_eq, hδ⟩
  · rintro ⟨rfl, rfl⟩
    exact expEnergyPenalty_self α β lam Topt

/-- Global optimality of `expOptInterval α β lam` for the periodic energy penalty on $(0, \infty)$.
-/
theorem isMinOn_expPeriodicPenalty {α β lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    IsMinOn (expPeriodicPenalty α β lam) (Set.Ioi (0 : ℝ)) (expOptInterval α β lam) := by
  intro Ts hTs
  change expPeriodicPenalty α β lam (expOptInterval α β lam) ≤ expPeriodicPenalty α β lam Ts
  rw [← expEnergyPenalty_self α β lam Ts]
  exact expPeriodicPenalty_le_expEnergyPenalty hlam hα hβ hTs Ts

/-- Strict global optimality of `expOptInterval α β lam` for the periodic energy penalty on
$(0, \infty)$. -/
theorem strictMin_expPeriodicPenalty {α β lam : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β)
    {Ts : ℝ} (hTs : 0 < Ts) (hne : Ts ≠ expOptInterval α β lam) :
    expPeriodicPenalty α β lam (expOptInterval α β lam) < expPeriodicPenalty α β lam Ts := by
  refine lt_of_le_of_ne (isMinOn_expPeriodicPenalty hlam hα hβ hTs) ?_
  intro heq
  rw [← expEnergyPenalty_self α β lam Ts, eq_comm] at heq
  exact hne ((expEnergyPenalty_eq_opt_iff hlam hα hβ hTs Ts).1 heq).1

/-- Probabilistic offset irrelevance: for an exponential TTE law, the purely periodic policy
with sampling interval `expOptInterval α β lam` achieves the minimum expected energy penalty
over all sampling policies $\pi = (T_s, \delta) \in \Pi$. -/
theorem energyPenalty_expMeasure_offset_ge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P)
    (π : SamplingPolicy) :
    energyPenalty α β
        (SamplingPolicy.periodic (expOptInterval α β lam)
          (expOptInterval_pos (TauCeti.Probability.pos_of_hasLaw_expMeasure hT) hα hβ))
        T P ≤
      energyPenalty α β π T P := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hT
  have hopt_pos : 0 < expOptInterval α β lam := expOptInterval_pos hlam hα hβ
  rw [energyPenalty_expMeasure α β (expOptInterval α β lam) hopt_pos hT,
    energyPenalty_expMeasure_offset α β π hT]
  exact expPeriodicPenalty_le_expEnergyPenalty hlam hα hβ π.ts_pos π.offset

/-- Probabilistic uniqueness of the optimal policy under an exponential TTE law: a sampling policy
$\pi \in \Pi$ attains the optimal energy penalty if and only if $\pi.T_s = T_s^\#$ and
$\pi.\delta = T_s^\#$. -/
theorem energyPenalty_expMeasure_offset_eq_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P)
    (π : SamplingPolicy) :
    energyPenalty α β π T P =
        energyPenalty α β
          (SamplingPolicy.periodic (expOptInterval α β lam)
            (expOptInterval_pos (TauCeti.Probability.pos_of_hasLaw_expMeasure hT) hα hβ))
          T P ↔
      π.Ts = expOptInterval α β lam ∧ π.offset = expOptInterval α β lam := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hT
  have hopt_pos : 0 < expOptInterval α β lam := expOptInterval_pos hlam hα hβ
  rw [energyPenalty_expMeasure_offset α β π hT,
    energyPenalty_expMeasure α β (expOptInterval α β lam) hopt_pos hT]
  exact expEnergyPenalty_eq_opt_iff hlam hα hβ π.ts_pos π.offset

/-- Every sampling policy attaining the optimal exponential energy penalty is purely periodic
($\delta = T_s$). -/
theorem isPeriodic_of_energyPenalty_expMeasure_eq_opt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P)
    {π : SamplingPolicy}
    (heq : energyPenalty α β π T P =
      energyPenalty α β
        (SamplingPolicy.periodic (expOptInterval α β lam)
          (expOptInterval_pos (TauCeti.Probability.pos_of_hasLaw_expMeasure hT) hα hβ))
        T P) :
    π.isPeriodic := by
  obtain ⟨hTs, hoff⟩ := (energyPenalty_expMeasure_offset_eq_iff hα hβ hT π).1 heq
  rw [SamplingPolicy.isPeriodic_def, hoff, hTs]

/-- Probabilistic offset irrelevance for physical system parameters `sys`. -/
theorem systemEnergyPenalty_expMeasure_offset_ge (sys : FeedbackSystemParams)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P)
    (π : SamplingPolicy) :
    systemEnergyPenalty sys
        (SamplingPolicy.periodic (expOptInterval sys.sampleWeight sys.waitWeight lam)
          (expOptInterval_pos (TauCeti.Probability.pos_of_hasLaw_expMeasure hT)
            sys.sampleWeight_pos sys.waitWeight_pos))
        T P ≤
      systemEnergyPenalty sys π T P :=
  energyPenalty_expMeasure_offset_ge sys.sampleWeight_pos sys.waitWeight_pos hT π

/-- Probabilistic uniqueness of the optimal policy for physical system parameters `sys`. -/
theorem systemEnergyPenalty_expMeasure_offset_eq_iff (sys : FeedbackSystemParams)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {lam : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (expMeasure lam) P)
    (π : SamplingPolicy) :
    systemEnergyPenalty sys π T P =
        systemEnergyPenalty sys
          (SamplingPolicy.periodic (expOptInterval sys.sampleWeight sys.waitWeight lam)
            (expOptInterval_pos (TauCeti.Probability.pos_of_hasLaw_expMeasure hT)
              sys.sampleWeight_pos sys.waitWeight_pos))
          T P ↔
      π.Ts = expOptInterval sys.sampleWeight sys.waitWeight lam ∧
        π.offset = expOptInterval sys.sampleWeight sys.waitWeight lam :=
  energyPenalty_expMeasure_offset_eq_iff sys.sampleWeight_pos sys.waitWeight_pos hT π

end Papers.arxiv_2109_09474
