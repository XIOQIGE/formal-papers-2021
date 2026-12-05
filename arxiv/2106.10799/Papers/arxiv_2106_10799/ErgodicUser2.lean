module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Al Amin, Soo Young Shin, "Performance
   Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol", arXiv:2106.10799 (v1),
   https://arxiv.org/abs/2106.10799. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10799.ProtocolModel
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import TauCeti.Probability.Distributions.Minimum

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Ergodic Capacity of the Far User ($UE_2$) for CNOMA-IHS

This module formalizes the analytical ergodic capacity expression claimed for the far user ($UE_2$)
in Ahmed Al Amin and Soo Young Shin, *Performance Evaluation of Cooperative NOMA-based Improved
Hybrid SWIPT Protocol* (`arXiv:2106.10799v1`), proves exact integral and two-hop NOMA-SNR
identities, and establishes formal counterexamples showing why the closed-form formula in Theorem 2
disagrees with the true ergodic capacity, under standard Lean axioms.

## Main declarations

* `paperFirstTermUE2`, `paperSecondTermUE2`, `ergodicCapUE2Paper`: Closed-form ergodic capacity
  formula claimed for $UE_2$ in Theorem 2.
* `expectedCapX1_eq`: Exact evaluation $\mathbb{E}[C_{x_1}] = \frac{\theta}{\ln 2}
  (-\mathrm{Ei}(-1 / (\lambda_{S,2} \rho)) e^{1 / (\lambda_{S,2} \rho)})$ matching the second
  term of Theorem 2.
* `paperFirstTermUE2_eq_twoHopNomaApprox`, `paperFirstTermUE2_pos`: Exact identification of the
  first term of Theorem 2 with the NOMA-transformed two-hop SNR minimum
  $Y = \min((1 - \delta)\rho |h_{S,1}|^2, \rho |h_{1,2}|^2)$, together with strict positivity.
* `exactRelaySurvival`, `ergodicCapX3Exact`, `ergodicCapUE2Exact`, `expectedCapX3_eq_exact`,
  `ergodicCapUE2_eq_exact`: Exact integral representation of $\mathbb{E}[C_{x_3}]$ and
  $C_2 = \mathbb{E}[C_{x_1}] + \mathbb{E}[C_{x_3}]$ derived via Tonelli's theorem.
* `expectedCapX3_le_relayBound`, `ergodicCapUE2_lt_paper_of_small_ehEff`,
  `exists_small_ehEff_ergodicCapUE2_lt_paper_benchmark`, `expectedCapX3_le_directBound`,
  `ergodicCapUE2_lt_paper_of_small_λS2`, `paperCdfM_eq_zero`, `paperCdfL_at_zero_ne_zero`:
  Upper bounds on $\mathbb{E}[C_{x_3}]$, strict counterexamples to Theorem 2 for small energy
  harvesting efficiency $\eta$ (including on `paperBenchmarkChannel`) and for small direct link
  gain $\lambda_{S,2}$ even at $\eta = 1$, and algebraic verification of the proof CDF issues.

## Source correspondence

* Section 2.3, Theorem 2 (compiled Equations (29) and (34)): `paperFirstTermUE2`,
  `paperSecondTermUE2`, `ergodicCapUE2Paper`, `paperFirstTermUE2_pos`.
* Section 2.3, Theorem 2 proof (compiled Equations (30)–(33)): `paperCdfM_eq_zero`,
  `paperCdfL_at_zero_ne_zero`.
* True ergodic capacity of $UE_2$ and counterexamples: `expectedCapX1_eq`,
  `paperFirstTermUE2_eq_twoHopNomaApprox`, `exactRelaySurvival`, `ergodicCapX3Exact`,
  `ergodicCapUE2Exact`, `expectedCapX3_eq_exact`, `ergodicCapUE2_eq_exact`,
  `expectedCapX3_le_relayBound`, `ergodicCapUE2_lt_paper_of_small_ehEff`,
  `exists_small_ehEff_ergodicCapUE2_lt_paper_benchmark`, `expectedCapX3_le_directBound`,
  `ergodicCapUE2_lt_paper_of_small_λS2`.

## Formalization notes

* Theorem 2 and proof CDFs: In the proof of Theorem 2, the printed CDF $F_m(M)$ in compiled
  Equation (32) simplifies identically to zero (`paperCdfM_eq_zero`), while the printed CDF
  $F_l(L)$ in compiled Equation (30) omits the $-p_N l$ denominator shift inside the exponential
  and the $\beta^2$ residual SIC factor, failing to vanish at zero (`paperCdfL_at_zero_ne_zero`).
  Consequently, the first term of Theorem 2 evaluates the NOMA-transformed two-hop SNR minimum
  `paperFirstTermUE2_eq_twoHopNomaApprox` rather than the true cooperative minimum capacity
  `ergodicCapX3Exact`, omitting both the energy-harvesting efficiency $\eta$ and the direct-link
  gain $\lambda_{S,2}$. As a result, Theorem 2 strictly overestimates the true ergodic capacity
  both for small $\eta \in (0, 1)$ on any Rayleigh relay channel (including
  `paperBenchmarkChannel`) and at $\eta = 1$ for small $\lambda_{S,2} > 0$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2106_10799

/-! ### Paper's Theorem 2 Closed-Form Expression -/

/-- First term of the closed-form ergodic capacity expression claimed for $UE_2$. -/
noncomputable def paperFirstTermUE2 (θ δ «λS1» «λ12» ρ pN : ℝ) : ℝ :=
  ((1 - θ) / (3 * Real.log 2)) *
    (-Real.cauchyExpIntegral (-(1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ))) *
        Real.exp (1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ)) +
      Real.cauchyExpIntegral (-(1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN))) *
        Real.exp (1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN)))

/-- Definitional equation for `paperFirstTermUE2`. -/
theorem paperFirstTermUE2_def (θ δ «λS1» «λ12» ρ pN : ℝ) :
    paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN = ((1 - θ) / (3 * Real.log 2)) *
      (-Real.cauchyExpIntegral (-(1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ))) *
          Real.exp (1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ)) +
        Real.cauchyExpIntegral (-(1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN))) *
          Real.exp (1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN))) := rfl

/-- Simplification rule for `paperFirstTermUE2`. -/
@[simp, grind =]
theorem paperFirstTermUE2_apply (θ δ «λS1» «λ12» ρ pN : ℝ) :
    paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN = ((1 - θ) / (3 * Real.log 2)) *
      (-Real.cauchyExpIntegral (-(1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ))) *
          Real.exp (1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ)) +
        Real.cauchyExpIntegral (-(1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN))) *
          Real.exp (1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN))) := rfl

/-- Second term of the closed-form ergodic capacity expression for $UE_2$, corresponding to
$\mathbb{E}[C_{x_1}]$. -/
noncomputable def paperSecondTermUE2 (θ «λS2» ρ : ℝ) : ℝ :=
  (θ / Real.log 2) * (-Real.cauchyExpIntegral (-1 / («λS2» * ρ)) * Real.exp (1 / («λS2» * ρ)))

/-- Definitional equation for `paperSecondTermUE2`. -/
theorem paperSecondTermUE2_def (θ «λS2» ρ : ℝ) : paperSecondTermUE2 θ «λS2» ρ =
    (θ / Real.log 2) * (-Real.cauchyExpIntegral (-1 / («λS2» * ρ)) *
      Real.exp (1 / («λS2» * ρ))) := rfl

/-- Simplification rule for `paperSecondTermUE2`. -/
@[simp, grind =]
theorem paperSecondTermUE2_apply (θ «λS2» ρ : ℝ) : paperSecondTermUE2 θ «λS2» ρ =
    (θ / Real.log 2) * (-Real.cauchyExpIntegral (-1 / («λS2» * ρ)) *
      Real.exp (1 / («λS2» * ρ))) := rfl

/-- Total closed-form ergodic capacity expression claimed for $UE_2$. -/
noncomputable def ergodicCapUE2Paper (θ δ «λS1» «λS2» «λ12» ρ pN : ℝ) : ℝ :=
  paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN + paperSecondTermUE2 θ «λS2» ρ

/-- Definitional equation for `ergodicCapUE2Paper`. -/
theorem ergodicCapUE2Paper_def (θ δ «λS1» «λS2» «λ12» ρ pN : ℝ) :
    ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN =
      paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN + paperSecondTermUE2 θ «λS2» ρ := rfl

/-- Simplification rule for `ergodicCapUE2Paper`. -/
@[simp, grind =]
theorem ergodicCapUE2Paper_apply (θ δ «λS1» «λS2» «λ12» ρ pN : ℝ) :
    ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN =
      paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN + paperSecondTermUE2 θ «λS2» ρ := rfl

/-! ### Exponential-Logarithmic Integrals and Two-Hop NOMA Interpretation -/

@[simp]
private noncomputable def sinrMin {Ω : Type*} [MeasurableSpace Ω] (ch : RayleighRelayChannel Ω)
    (θ δ η β ρ pN pF : ℝ) (ω : Ω) : ℝ := min (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
    (min (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)))

private lemma instCapX1_eq_mul_log (θ ρ : ℝ) (hS2 : ℂ) :
    instCapX1 θ ρ hS2 = (θ / Real.log 2) * Real.log (1 + ρ * ‖hS2‖ ^ 2) := by
  simp only [instCapX1_apply, sinrX1Phase1_apply]; rw [Real.logb]; ring

private lemma instCapX3_eq_mul_log (θ γ1 γ2 γ3 : ℝ) : instCapX3 θ γ1 γ2 γ3 =
    ((1 - θ) / (3 * Real.log 2)) * Real.log (1 + min γ1 (min γ2 γ3)) := by
  simp only [instCapX3_apply]; rw [Real.logb]; ring

private lemma integral_comp_add_right_Ioi (a c : ℝ) (f : ℝ → ℝ) :
    ∫ x in Set.Ioi a, f (x + c) = ∫ x in Set.Ioi (a + c), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun x ↦ (Set.Ioi (a + c)).indicator f x) c]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  have hiff : a + c < x + c ↔ a < x := by constructor <;> intro h <;> linarith
  by_cases hx : a < x <;> simp [hx, hiff]

private lemma intervalIntegrable_one_add_inv {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun s : ℝ ↦ (1 + s)⁻¹) volume 0 x := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx]
  exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1; change 1 + s ≠ 0; linarith

private lemma integral_one_add_inv {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in (0 : ℝ)..x, (1 + s)⁻¹ = Real.log (1 + x) := by
  have hftc : ∫ s in (0 : ℝ)..x, (1 + s)⁻¹ = Real.log (1 + x) - Real.log (1 + 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ Real.log (1 + u))
      (fun u hu ↦ ?_) (intervalIntegrable_one_add_inv hx)
    rw [uIcc_of_le hx] at hu; have hu0 : 0 ≤ u := hu.1
    simpa using ((hasDerivAt_id u).const_add 1).log (by dsimp only [id]; linarith)
  simpa using hftc

private lemma hasLaw_const_mul_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r c : ℝ} (hc : 0 < c) (hX : HasLaw X (expMeasure r) P) :
    HasLaw (fun ω ↦ c * X ω) (expMeasure (r / c)) P := by
  have h := (hasLaw_map (measurable_const_mul c).aemeasurable).comp hX
  rwa [TauCeti.Probability.expMeasure_map_const_mul hc] at h

private lemma hasLaw_const_mul_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {r c : ℝ} (hc : 0 < c) (hh : HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure r⁻¹) P) :
    HasLaw (fun ω ↦ c * ‖h ω‖ ^ 2) (expMeasure (1 / (r * c))) P := by
  simpa only [show r⁻¹ / c = 1 / (r * c) by ring] using hasLaw_const_mul_exp hc hh

private lemma integrable_normSq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {r : ℝ} (hr : 0 < r) (hh : HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure r⁻¹) P) :
    Integrable (fun ω ↦ ‖h ω‖ ^ 2) P :=
  hh.integrable_fun_comp ((TauCeti.Probability.integrable_pow_expMeasure (inv_pos.mpr hr) 1).congr
    (ae_of_all _ fun x ↦ pow_one x))

private lemma integral_normSq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {r : ℝ} (hr : 0 < r) (hh : HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure r⁻¹) P) :
    ∫ ω, ‖h ω‖ ^ 2 ∂P = r := by
  rw [hh.integral_eq, TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hr), inv_inv]

private lemma integrable_log_one_add_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x)) (expMeasure r) := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine ((TauCeti.Probability.integrable_pow_expMeasure hr 1).congr
    (ae_of_all _ fun x ↦ pow_one x)).mono'
    ((measurable_const.add measurable_id).log.aestronglyMeasurable) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

private lemma integral_log_one_add_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, Real.log (1 + x) ∂expMeasure r = -Real.cauchyExpIntegral (-r) * Real.exp r := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpos := TauCeti.Probability.ae_pos_expMeasure r
  have hcake := lintegral_comp_eq_lintegral_meas_lt_mul (expMeasure r) (hpos.mono fun _ h ↦ h.le)
    aemeasurable_id (fun _ ht ↦ intervalIntegrable_one_add_inv ht.le)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
  have hlhs : (∫⁻ x : ℝ, ENNReal.ofReal (∫ s in (0 : ℝ)..x, (1 + s)⁻¹) ∂expMeasure r) =
      ENNReal.ofReal (∫ x : ℝ, Real.log (1 + x) ∂expMeasure r) := by
    rw [lintegral_congr_ae (hpos.mono fun x hx ↦
        congrArg ENNReal.ofReal (integral_one_add_inv hx.le)),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_log_one_add_expMeasure hr)
        (hpos.mono fun x hx ↦ Real.log_nonneg (by linarith))]
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Set.Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) / (1 + t)) (Set.Ioi 0) := by
    refine hexp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (by positivity)]; exact div_le_self (Real.exp_pos _).le (by linarith)
  have hrhs : (∫⁻ t in Set.Ioi (0 : ℝ),
      (expMeasure r) {a : ℝ | t < a} * ENNReal.ofReal ((1 + t)⁻¹)) =
      ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r * t)) / (1 + t)) := by
    have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ),
        (expMeasure r) {a : ℝ | t < a} * ENNReal.ofReal ((1 + t)⁻¹)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r * t)) / (1 + t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      change (expMeasure r) (Set.Ioi t) * ENNReal.ofReal ((1 + t)⁻¹) = _
      rw [TauCeti.Probability.measure_Ioi_expMeasure hr t, ite_eq_left ht.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, div_eq_mul_inv]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hrhs_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)]
  have hmain : ∫ x : ℝ, Real.log (1 + x) ∂expMeasure r =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r * t)) / (1 + t) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae (hpos.mono fun x hx ↦ Real.log_nonneg (by linarith)))
      (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)).mp
      (hlhs.symm.trans (hcake.trans hrhs))
  have hshift : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r * t)) / (1 + t) =
      ∫ u in Set.Ioi (1 : ℝ), Real.exp r * (Real.exp (-(r * u)) / u) := by
    have h := integral_comp_add_right_Ioi 0 1 (fun u : ℝ ↦ Real.exp r * (Real.exp (-(r * u)) / u))
    rw [zero_add] at h; rw [← h]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_div_assoc', show Real.exp r * Real.exp (-(r * (t + 1))) = Real.exp (-(r * t)) by
      rw [← Real.exp_add]; congr 1; ring, add_comm]
  have hscale : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-(r * u)) / u =
      ∫ s in Set.Ioi r, Real.exp (-s) / s := by
    have h := integral_comp_mul_left_Ioi (fun s : ℝ ↦ Real.exp (-s) / s) 1 hr
    rw [mul_one, smul_eq_mul] at h
    have h1 : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-(r * u)) / u =
        r * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-(r * u)) / (r * u) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      field_simp [hr.ne', (zero_lt_one.trans (Set.mem_Ioi.mp hu)).ne']
    rw [h1, h, mul_inv_cancel_left₀ hr.ne']
  rw [hmain, hshift, integral_const_mul, hscale, ← Real.expIntegralE1_apply,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hr]; ring

private lemma integral_log_one_add_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) :
    ∫ ω, Real.log (1 + X ω) ∂P = -Real.cauchyExpIntegral (-r) * Real.exp r := by
  have hc := hX.integral_comp (f := fun x : ℝ ↦ Real.log (1 + x))
    ((measurable_const.add measurable_id).log.aestronglyMeasurable)
  rwa [integral_log_one_add_expMeasure hr] at hc

private lemma integrable_instCapX1 {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    (θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : Integrable (fun ω ↦ instCapX1 θ ρ (ch.hS2 ω)) P := by
  simp_rw [instCapX1_eq_mul_log]
  exact ((hasLaw_const_mul_normSq hρ hch.hS2_law).integrable_fun_comp
    (integrable_log_one_add_expMeasure (div_pos one_pos (mul_pos hch.«λS2_pos» hρ)))).const_mul _

/-- Exact evaluation of $\mathbb{E}[C_{x_1}]$ on a Rayleigh relay channel, matching the second
term of the paper's formula. -/
theorem expectedCapX1_eq {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ω, instCapX1 θ ρ (ch.hS2 ω) ∂P = paperSecondTermUE2 θ ch.«λS2» ρ := by
  have hr : 0 < 1 / (ch.«λS2» * ρ) := div_pos one_pos (mul_pos hch.«λS2_pos» hρ)
  simp_rw [instCapX1_eq_mul_log]; rw [integral_const_mul,
    integral_log_one_add_of_hasLaw hr (hasLaw_const_mul_normSq hρ hch.hS2_law),
    paperSecondTermUE2_apply, show -1 / (ch.«λS2» * ρ) = -(1 / (ch.«λS2» * ρ)) by ring]

/-- Exact identification of the first term in Theorem 2 with the expected capacity of the
two-hop SNR minimum $Y = \min((1 - \delta)\rho |h_{S,1}|^2, \rho |h_{1,2}|^2)$ transformed by
the NOMA SINR map $y \mapsto \frac{p_F y}{p_N y + 1}$. -/
theorem paperFirstTermUE2_eq_twoHopNomaApprox {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ ρ pN pF : ℝ} (hpNF : pN + pF = 1) (hpN : 0 < pN) (hδ : δ < 1) (hρ : 0 < ρ) :
    let Y : Ω → ℝ := fun ω ↦ min ((1 - δ) * ρ * ‖ch.hS1 ω‖ ^ 2) (ρ * ‖ch.h12 ω‖ ^ 2)
    ((1 - θ) / 3) * ∫ ω, Real.logb 2 (1 + (pF * Y ω) / (pN * Y ω + 1)) ∂P =
      paperFirstTermUE2 θ δ ch.«λS1» ch.«λ12» ρ pN := by
  intro Y
  have hS1 := «λS1_pos» (ch := ch) (P := P); have h12 := «λ12_pos» (ch := ch) (P := P)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ; have hc1 : 0 < (1 - δ) * ρ := mul_pos h1δ hρ
  set l : ℝ := 1 / (ch.«λS1» * ρ * (1 - δ)); set q : ℝ := 1 / (ch.«λ12» * ρ)
  set r : ℝ := 1 / (ch.«λS1» * ρ * pN * (1 - δ)); set s : ℝ := 1 / (ch.«λ12» * ρ * pN)
  have hl := div_pos one_pos (mul_pos (mul_pos hS1 hρ) h1δ)
  have hq := div_pos one_pos (mul_pos h12 hρ)
  have hX1 : HasLaw (fun ω ↦ (1 - δ) * ρ * ‖ch.hS1 ω‖ ^ 2) (expMeasure l) P := by
    simpa only [show 1 / (ch.«λS1» * ((1 - δ) * ρ)) = l by ring, mul_assoc]
      using hasLaw_const_mul_normSq hc1 hch.hS1_law
  have hY : HasLaw Y (expMeasure (l + q)) P := TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun
    hl hq ((indepFun_normSq_hS1_h12 (P := P)).comp (measurable_const_mul ((1 - δ) * ρ))
      (measurable_const_mul ρ)) hX1 (hasLaw_const_mul_normSq hρ hch.h12_law)
  have hrs_eq : (l + q) / pN = r + s := by
    dsimp only [l, q, r, s]; field_simp [hS1.ne', h12.ne', hρ.ne', h1δ.ne', hpN.ne']
  have hrs : 0 < r + s := hrs_eq ▸ div_pos (add_pos hl hq) hpN
  have hpNY := hrs_eq ▸ hasLaw_const_mul_exp hpN hY
  have hlog_eq : ∀ ω, Real.logb 2 (1 + (pF * Y ω) / (pN * Y ω + 1)) =
      (Real.log (1 + Y ω) - Real.log (1 + pN * Y ω)) / Real.log 2 := by
    intro ω
    have hY0 : 0 ≤ Y ω := le_min (mul_nonneg hc1.le (sq_nonneg _)) (mul_nonneg hρ.le (sq_nonneg _))
    have hden : 0 < pN * Y ω + 1 := by positivity
    have hfrac : 1 + (pF * Y ω) / (pN * Y ω + 1) = (1 + Y ω) / (1 + pN * Y ω) := by
      calc 1 + (pF * Y ω) / (pN * Y ω + 1)
        _ = ((pN + pF) * Y ω + 1) / (1 + pN * Y ω) := by field_simp [hden.ne']; ring
        _ = (1 + Y ω) / (1 + pN * Y ω) := by rw [hpNF, one_mul, add_comm]
    change Real.log (1 + (pF * Y ω) / (pN * Y ω + 1)) / Real.log 2 = _
    rw [hfrac, Real.log_div (by linarith : (1 + Y ω) ≠ 0) (by linarith : (1 + pN * Y ω) ≠ 0)]
  simp_rw [hlog_eq, integral_div, integral_sub
    (hY.integrable_fun_comp (integrable_log_one_add_expMeasure (add_pos hl hq)))
    (hpNY.integrable_fun_comp (integrable_log_one_add_expMeasure hrs))]
  rw [integral_log_one_add_of_hasLaw (add_pos hl hq) hY,
    integral_log_one_add_of_hasLaw hrs hpNY, paperFirstTermUE2_apply]
  dsimp only [l, q, r, s]; ring

private lemma strictAntiOn_neg_cauchyExpIntegral_mul_exp :
    StrictAntiOn (fun x : ℝ ↦ -Real.cauchyExpIntegral (-x) * Real.exp x) (Set.Ioi 0) := by
  intro x₁ (hx₁ : 0 < x₁) x₂ (hx₂ : 0 < x₂) hlt
  have hrep : ∀ x : ℝ, 0 < x → -Real.cauchyExpIntegral (-x) * Real.exp x =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (u + x) := by
    intro x hx
    rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hx, neg_neg, Real.expIntegralE1_apply]
    have hshift := integral_comp_add_right_Ioi 0 x (fun s : ℝ ↦ Real.exp (-s) / s)
    rw [zero_add] at hshift; rw [← hshift, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [div_mul_eq_mul_div, show Real.exp (-(u + x)) * Real.exp x = Real.exp (-u) by
      rw [← Real.exp_add]; congr 1; ring]
  have hint : ∀ x : ℝ, 0 < x → IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / (u + x)) (Set.Ioi 0) := by
    intro x hx
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    refine (hexp.div_const x).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx (by linarith)
  dsimp only
  rw [hrep x₁ hx₁, hrep x₂ hx₂, ← sub_pos, ← integral_sub (hint x₁ hx₁) (hint x₂ hx₂),
    integral_pos_iff_support_of_nonneg_ae]
  · have hsup : Set.Ioi (0 : ℝ) ⊆
        Function.support fun u ↦ Real.exp (-u) / (u + x₁) - Real.exp (-u) / (u + x₂) := by
      intro u (hu : 0 < u); simp only [Function.mem_support, ne_eq, sub_eq_zero]
      exact (div_lt_div_of_pos_left (Real.exp_pos _) (by linarith) (by linarith)).ne'
    have hnull : NullMeasurableSet (Function.support fun u : ℝ ↦
        Real.exp (-u) / (u + x₁) - Real.exp (-u) / (u + x₂)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((measurableSet_singleton 0).compl.preimage (by fun_prop)).nullMeasurableSet
    rw [Measure.restrict_apply₀ hnull, Set.inter_eq_right.mpr hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by linarith))
  · exact (hint x₁ hx₁).sub (hint x₂ hx₂)

/-- Strict positivity of `paperFirstTermUE2` in the standard parameter regime. -/
theorem paperFirstTermUE2_pos {θ δ «λS1» «λ12» ρ pN : ℝ}
    (hθ : θ < 1) (hδ : δ < 1) (hS1 : 0 < «λS1») (h12 : 0 < «λ12»)
    (hρ : 0 < ρ) (hpN0 : 0 < pN) (hpN1 : pN < 1) : 0 < paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  set x₁ : ℝ := 1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ)
  set x₂ : ℝ := 1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN)
  have hx₁ : 0 < x₁ := add_pos (div_pos one_pos (mul_pos (mul_pos hS1 hρ) h1δ))
    (div_pos one_pos (mul_pos h12 hρ))
  have hx₂ : 0 < x₂ := add_pos (div_pos one_pos (mul_pos (mul_pos (mul_pos hS1 hρ) hpN0) h1δ))
    (div_pos one_pos (mul_pos (mul_pos h12 hρ) hpN0))
  have hlt : x₁ < x₂ := add_lt_add
    (div_lt_div_of_pos_left one_pos (mul_pos (mul_pos (mul_pos hS1 hρ) hpN0) h1δ)
      (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right (mul_pos hS1 hρ) hpN1) h1δ))
    (div_lt_div_of_pos_left one_pos (mul_pos (mul_pos h12 hρ) hpN0)
      (mul_lt_of_lt_one_right (mul_pos h12 hρ) hpN1))
  have hanti := strictAntiOn_neg_cauchyExpIntegral_mul_exp hx₁ hx₂ hlt
  have hpref : 0 < (1 - θ) / (3 * Real.log 2) :=
    div_pos (sub_pos.mpr hθ) (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  rw [paperFirstTermUE2_apply]; exact mul_pos hpref (by linarith)

/-! ### Exact Integral Formula for True $\mathbb{E}[C_{x_3}]$ and $C_2$ -/

/-- Exact joint relay-link survival integral over $x_1 = |h_{S,1}|^2$ at SINR threshold $m$. -/
noncomputable def exactRelaySurvival («λS1» «λ12» c3 a1 b1 m : ℝ) : ℝ :=
  ∫ x1 in Set.Ioi (m / (a1 - b1 * m)),
    («λS1»⁻¹ * Real.exp (-(«λS1»⁻¹ * x1))) * Real.exp (-(«λ12»⁻¹ * (m / (c3 * x1))))

/-- Definitional equation for `exactRelaySurvival`. -/
theorem exactRelaySurvival_def («λS1» «λ12» c3 a1 b1 m : ℝ) :
    exactRelaySurvival «λS1» «λ12» c3 a1 b1 m = ∫ x1 in Set.Ioi (m / (a1 - b1 * m)),
      («λS1»⁻¹ * Real.exp (-(«λS1»⁻¹ * x1))) * Real.exp (-(«λ12»⁻¹ * (m / (c3 * x1)))) := rfl

/-- Simplification rule for `exactRelaySurvival`. -/
@[simp, grind =]
theorem exactRelaySurvival_apply («λS1» «λ12» c3 a1 b1 m : ℝ) :
    exactRelaySurvival «λS1» «λ12» c3 a1 b1 m = ∫ x1 in Set.Ioi (m / (a1 - b1 * m)),
      («λS1»⁻¹ * Real.exp (-(«λS1»⁻¹ * x1))) * Real.exp (-(«λ12»⁻¹ * (m / (c3 * x1)))) := rfl

/-- Exact integral formula for $\mathbb{E}[C_{x_3}]$ under independent Rayleigh fading. -/
noncomputable def ergodicCapX3Exact (θ δ η β «λS1» «λS2» «λ12» ρ pN pF : ℝ) : ℝ :=
  ((1 - θ) / (3 * Real.log 2)) * ∫ m in Set.Ioo 0 (pF / pN),
      (1 + m)⁻¹ * Real.exp (-(«λS2»⁻¹ * (m / (ρ * (pF - pN * m))))) *
        exactRelaySurvival «λS1» «λ12» (η * ρ * (3 * θ / (1 - θ) + δ))
          ((1 - δ) * ρ * pF) (β ^ 2 * (1 - δ) * ρ * pN) m

/-- Definitional equation for `ergodicCapX3Exact`. -/
theorem ergodicCapX3Exact_def (θ δ η β «λS1» «λS2» «λ12» ρ pN pF : ℝ) :
    ergodicCapX3Exact θ δ η β «λS1» «λS2» «λ12» ρ pN pF = ((1 - θ) / (3 * Real.log 2)) *
      ∫ m in Set.Ioo 0 (pF / pN), (1 + m)⁻¹ * Real.exp (-(«λS2»⁻¹ * (m / (ρ * (pF - pN * m))))) *
        exactRelaySurvival «λS1» «λ12» (η * ρ * (3 * θ / (1 - θ) + δ))
          ((1 - δ) * ρ * pF) (β ^ 2 * (1 - δ) * ρ * pN) m := rfl

/-- Simplification rule for `ergodicCapX3Exact`. -/
@[simp, grind =]
theorem ergodicCapX3Exact_apply (θ δ η β «λS1» «λS2» «λ12» ρ pN pF : ℝ) :
    ergodicCapX3Exact θ δ η β «λS1» «λS2» «λ12» ρ pN pF = ((1 - θ) / (3 * Real.log 2)) *
      ∫ m in Set.Ioo 0 (pF / pN), (1 + m)⁻¹ * Real.exp (-(«λS2»⁻¹ * (m / (ρ * (pF - pN * m))))) *
        exactRelaySurvival «λS1» «λ12» (η * ρ * (3 * θ / (1 - θ) + δ))
          ((1 - δ) * ρ * pF) (β ^ 2 * (1 - δ) * ρ * pN) m := rfl

/-- Exact integral formula for the total ergodic capacity $C_2 = \mathbb{E}[C_{x_1}] +
\mathbb{E}[C_{x_3}]$ of $UE_2$. -/
noncomputable def ergodicCapUE2Exact (θ δ η β «λS1» «λS2» «λ12» ρ pN pF : ℝ) : ℝ :=
  paperSecondTermUE2 θ «λS2» ρ + ergodicCapX3Exact θ δ η β «λS1» «λS2» «λ12» ρ pN pF

/-- Definitional equation for `ergodicCapUE2Exact`. -/
theorem ergodicCapUE2Exact_def (θ δ η β «λS1» «λS2» «λ12» ρ pN pF : ℝ) :
    ergodicCapUE2Exact θ δ η β «λS1» «λS2» «λ12» ρ pN pF =
      paperSecondTermUE2 θ «λS2» ρ + ergodicCapX3Exact θ δ η β «λS1» «λS2» «λ12» ρ pN pF := rfl

/-- Simplification rule for `ergodicCapUE2Exact`. -/
@[simp, grind =]
theorem ergodicCapUE2Exact_apply (θ δ η β «λS1» «λS2» «λ12» ρ pN pF : ℝ) :
    ergodicCapUE2Exact θ δ η β «λS1» «λS2» «λ12» ρ pN pF =
      paperSecondTermUE2 θ «λS2» ρ + ergodicCapX3Exact θ δ η β «λS1» «λS2» «λ12» ρ pN pF := rfl

private lemma indepFun_pair_normSq_hS1_h12_hS2 {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] :
    IndepFun (fun ω ↦ (‖ch.hS1 ω‖ ^ 2, ‖ch.h12 ω‖ ^ 2)) (fun ω ↦ ‖ch.hS2 ω‖ ^ 2) P := by
  have hind : iIndepFun (fun i ω ↦ ‖channelTuple ch i ω‖ ^ 2) P :=
    hch.indep.comp (fun _ (z : ℂ) ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hmeas : ∀ i : Fin 3, AEMeasurable (fun ω ↦ ‖channelTuple ch i ω‖ ^ 2) P :=
    fun i ↦ by fin_cases i <;> [exact hch.hS1_law.aemeasurable;
      exact hch.hS2_law.aemeasurable; exact hch.h12_law.aemeasurable]
  simpa using hind.indepFun_prodMk₀ hmeas 0 2 1 (by decide) (by decide)

private lemma hasLaw_pair_normSq_hS1_h12 {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} (P : Measure Ω) [hch : IsRayleighRelayChannel ch P] :
    HasLaw (fun ω ↦ (‖ch.hS1 ω‖ ^ 2, ‖ch.h12 ω‖ ^ 2))
      ((expMeasure ch.«λS1»⁻¹).prod (expMeasure ch.«λ12»⁻¹)) P := by
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  have hμ1 := isProbabilityMeasure_expMeasure (inv_pos.mpr («λS1_pos» (ch := ch) (P := P)))
  have hμ3 := isProbabilityMeasure_expMeasure (inv_pos.mpr («λ12_pos» (ch := ch) (P := P)))
  exact (indepFun_normSq_hS1_h12 (P := P)).hasLaw_prod hch.hS1_law hch.h12_law

private lemma prod_expMeasure_relaySurvival {«λS1» «λ12» c3 a1 b1 m : ℝ}
    (hS1 : 0 < «λS1») (h12 : 0 < «λ12») (hc3 : 0 < c3) (hm : 0 < m) (hab : 0 < a1 - b1 * m) :
    ((expMeasure «λS1»⁻¹).prod (expMeasure «λ12»⁻¹))
      {p : ℝ × ℝ | m / (a1 - b1 * m) < p.1 ∧ m / (c3 * p.1) < p.2} =
    ENNReal.ofReal (exactRelaySurvival «λS1» «λ12» c3 a1 b1 m) := by
  let μ₁ := expMeasure «λS1»⁻¹; let μ₃ := expMeasure «λ12»⁻¹
  have hμ₁ := isProbabilityMeasure_expMeasure (inv_pos.mpr hS1)
  have hμ₃ := isProbabilityMeasure_expMeasure (inv_pos.mpr h12)
  set t₀ : ℝ := m / (a1 - b1 * m); have ht₀ : 0 < t₀ := div_pos hm hab
  let S₁₃ : Set (ℝ × ℝ) := {p : ℝ × ℝ | t₀ < p.1 ∧ m / (c3 * p.1) < p.2}
  have hS₁₃ : MeasurableSet S₁₃ := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (measurable_const.div (measurable_const.mul measurable_fst)) measurable_snd)
  let ind : ℝ × ℝ → ℝ≥0∞ := S₁₃.indicator 1
  have hind_meas : AEMeasurable ind (μ₁.prod μ₃) := (measurable_one.indicator hS₁₃).aemeasurable
  have hprod : (μ₁.prod μ₃) S₁₃ = ∫⁻ x1 : ℝ, ∫⁻ x3 : ℝ, ind (x1, x3) ∂μ₃ ∂μ₁ := by
    rw [← lintegral_indicator_one hS₁₃]; exact (lintegral_prod_symm ind hind_meas).trans
      (lintegral_lintegral_swap (f := fun x1 x3 ↦ ind (x1, x3)) hind_meas).symm
  let g : ℝ → ℝ := (Set.Ioi t₀).indicator fun x1 ↦ Real.exp (-(«λ12»⁻¹ * (m / (c3 * x1))))
  have hinner : ∀ x1 : ℝ, (∫⁻ x3 : ℝ, ind (x1, x3) ∂μ₃) = ENNReal.ofReal (g x1) := by
    intro x1; by_cases hx1 : t₀ < x1
    · have hx1_pos : 0 < x1 := ht₀.trans hx1
      rw [show (fun x3 : ℝ ↦ ind (x1, x3)) = (Set.Ioi (m / (c3 * x1))).indicator 1 by
          ext x3; by_cases hx3 : m / (c3 * x1) < x3 <;> simp [ind, S₁₃, hx1, hx3],
        lintegral_indicator_one measurableSet_Ioi,
        TauCeti.Probability.measure_Ioi_expMeasure (inv_pos.mpr h12) (m / (c3 * x1)),
        ite_eq_left (div_nonneg hm.le (mul_pos hc3 hx1_pos).le)]; simp [g, hx1]
    · rw [show (fun x3 : ℝ ↦ ind (x1, x3)) = 0 by ext x3; simp [ind, S₁₃, hx1]]
      change ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ₃ = ENNReal.ofReal (g x1)
      rw [lintegral_zero, eq_comm, ENNReal.ofReal_eq_zero]
      dsimp only [g]; rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx1)]
  simp_rw [hinner] at hprod
  have hg_nn : ∀ x1 : ℝ, 0 ≤ g x1 :=
    fun x1 ↦ by by_cases hx1 : t₀ < x1 <;> simp [g, hx1, (Real.exp_pos _).le]
  have hg_int : Integrable g μ₁ := by
    refine Integrable.of_bound ((by fun_prop : Measurable fun x1 : ℝ ↦
      Real.exp (-(«λ12»⁻¹ * (m / (c3 * x1))))).indicator measurableSet_Ioi).aestronglyMeasurable
      1 (ae_of_all μ₁ fun x1 ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn x1)]; by_cases hx1 : t₀ < x1
    · have hx1_pos : 0 < x1 := ht₀.trans hx1
      simp only [g, Set.indicator_of_mem (Set.mem_Ioi.mpr hx1)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · simp [g, hx1]
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all μ₁ hg_nn)]
  congr 1; dsimp only [μ₁]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hS1) g,
    exactRelaySurvival_apply]; simp_rw [smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all volume fun x1 ↦ ?_); dsimp only [g]
  by_cases hx1 : t₀ < x1
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx1),
      Set.indicator_of_mem (Set.mem_Ioi.mpr (ht₀.trans hx1)),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hx1)]
  · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx1)]
    by_cases hx1_pos : 0 < x1
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx1_pos),
        Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx1), mul_zero]
    · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx1_pos)]

private lemma measure_lt_minSINR_eq {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF m : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : 0 < ρ) (hpN : 0 < pN)
    (hm0 : 0 < m) (hm1 : m < pF / pN) : P {ω | m < sinrMin ch θ δ η β ρ pN pF ω} =
      ENNReal.ofReal (Real.exp (-(ch.«λS2»⁻¹ * (m / (ρ * (pF - pN * m))))) *
        exactRelaySurvival ch.«λS1» ch.«λ12» (η * ρ * (3 * θ / (1 - θ) + δ))
          ((1 - δ) * ρ * pF) (β ^ 2 * (1 - δ) * ρ * pN) m) := by
  have hS1 := «λS1_pos» (ch := ch) (P := P); have h12 := «λ12_pos» (ch := ch) (P := P)
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  have hμ1 := isProbabilityMeasure_expMeasure (inv_pos.mpr hS1)
  have hμ3 := isProbabilityMeasure_expMeasure (inv_pos.mpr h12)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hpF_sub : 0 < pF - pN * m := sub_pos.mpr ((lt_div_iff₀' hpN).mp hm1)
  have hβ_sub : 0 < pF - β ^ 2 * pN * m := by
    have := mul_le_mul_of_nonneg_right (by nlinarith : β ^ 2 ≤ 1) (mul_pos hpN hm0).le; linarith
  set a1 : ℝ := (1 - δ) * ρ * pF; set b1 : ℝ := β ^ 2 * (1 - δ) * ρ * pN
  set c3 : ℝ := η * ρ * (3 * θ / (1 - θ) + δ)
  have hab : 0 < a1 - b1 * m := by
    rw [show a1 - b1 * m = (1 - δ) * ρ * (pF - β ^ 2 * pN * m) by dsimp only [a1, b1]; ring]
    positivity
  have hc3 : 0 < c3 := by
    have h3θ : 0 ≤ 3 * θ / (1 - θ) := div_nonneg (by linarith) h1θ.le; dsimp only [c3]; positivity
  let S2 : Set ℝ := {x2 : ℝ | m < (ρ * x2 * pF) / (ρ * x2 * pN + 1)}
  let S13 : Set (ℝ × ℝ) := {p : ℝ × ℝ | m < (a1 * p.1) / (b1 * p.1 + 1) ∧ m < c3 * p.1 * p.2}
  have hS2_meas : MeasurableSet S2 := measurableSet_lt measurable_const
    (by fun_prop : Measurable fun x2 : ℝ ↦ (ρ * x2 * pF) / (ρ * x2 * pN + 1))
  have hS13_meas : MeasurableSet S13 := (measurableSet_lt measurable_const
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (a1 * p.1) / (b1 * p.1 + 1))).inter
    (measurableSet_lt measurable_const (by fun_prop : Measurable fun p : ℝ × ℝ ↦ c3 * p.1 * p.2))
  have hset_eq : {ω | m < sinrMin ch θ δ η β ρ pN pF ω} =
      ((fun ω ↦ (‖ch.hS1 ω‖ ^ 2, ‖ch.h12 ω‖ ^ 2)) ⁻¹' S13) ∩
        ((fun ω ↦ ‖ch.hS2 ω‖ ^ 2) ⁻¹' S2) := by
    ext ω
    simp only [sinrMin, Set.mem_ofPred_eq, lt_min_iff, Set.mem_inter_iff, Set.mem_preimage,
      S13, S2, sinrX3ToX2Paper_apply, sinrX3Phase1_apply, sinrX3Phase2_apply, relayPower_apply,
      a1, b1, c3]
    rw [show (1 - δ) * ρ * ‖ch.hS1 ω‖ ^ 2 * pF = (1 - δ) * ρ * pF * ‖ch.hS1 ω‖ ^ 2 by ring,
      show β ^ 2 * (1 - δ) * ρ * ‖ch.hS1 ω‖ ^ 2 * pN =
        β ^ 2 * (1 - δ) * ρ * pN * ‖ch.hS1 ω‖ ^ 2 by ring,
      show ‖ch.h12 ω‖ ^ 2 * (η * ρ * ‖ch.hS1 ω‖ ^ 2 * (3 * θ / (1 - θ) + δ)) =
        η * ρ * (3 * θ / (1 - θ) + δ) * ‖ch.hS1 ω‖ ^ 2 * ‖ch.h12 ω‖ ^ 2 by ring]
    tauto
  have hind_sets :=
    (indepFun_pair_normSq_hS1_h12_hS2 (ch := ch) (P := P)).measure_inter_preimage_eq_mul
      S13 S2 hS13_meas hS2_meas
  have hP2 : P ((fun ω ↦ ‖ch.hS2 ω‖ ^ 2) ⁻¹' S2) =
      ENNReal.ofReal (Real.exp (-(ch.«λS2»⁻¹ * (m / (ρ * (pF - pN * m)))))) := by
    have hlaw2 : P ((fun ω ↦ ‖ch.hS2 ω‖ ^ 2) ⁻¹' S2) = (expMeasure ch.«λS2»⁻¹) S2 :=
      hch.hS2_law.measure_eq hS2_meas
    have hae : S2 =ᵐ[expMeasure ch.«λS2»⁻¹] Set.Ioi (m / (ρ * (pF - pN * m))) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure ch.«λS2»⁻¹] with x2 (hx2 : 0 < x2)
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, S2]
      have hden : 0 < ρ * x2 * pN + 1 := by positivity
      rw [lt_div_iff₀ hden, div_lt_iff₀' (mul_pos hρ hpF_sub)]; constructor <;> intro h <;> linarith
    rw [hlaw2, measure_congr hae, TauCeti.Probability.measure_Ioi_expMeasure
      (inv_pos.mpr hch.«λS2_pos») (m / (ρ * (pF - pN * m))),
      ite_eq_left (div_nonneg hm0.le (mul_pos hρ hpF_sub).le)]
  have hP13 : P ((fun ω ↦ (‖ch.hS1 ω‖ ^ 2, ‖ch.h12 ω‖ ^ 2)) ⁻¹' S13) =
      ENNReal.ofReal (exactRelaySurvival ch.«λS1» ch.«λ12» c3 a1 b1 m) := by
    have hlaw13 : P ((fun ω ↦ (‖ch.hS1 ω‖ ^ 2, ‖ch.h12 ω‖ ^ 2)) ⁻¹' S13) =
        ((expMeasure ch.«λS1»⁻¹).prod (expMeasure ch.«λ12»⁻¹)) S13 :=
      (hasLaw_pair_normSq_hS1_h12 P).measure_eq hS13_meas
    let T13 : Set (ℝ × ℝ) := {p : ℝ × ℝ | m / (a1 - b1 * m) < p.1 ∧ m / (c3 * p.1) < p.2}
    have hae : S13 =ᵐ[(expMeasure ch.«λS1»⁻¹).prod (expMeasure ch.«λ12»⁻¹)] T13 := by
      have hpos1 : ∀ᵐ p : ℝ × ℝ ∂((expMeasure ch.«λS1»⁻¹).prod (expMeasure ch.«λ12»⁻¹)),
          0 < p.1 := by
        rw [← ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi,
          Measure.map_fst_prod, measure_univ, one_smul]
        exact TauCeti.Probability.ae_pos_expMeasure ch.«λS1»⁻¹
      filter_upwards [hpos1] with p (hp1 : 0 < p.1)
      simp only [Set.mem_ofPred_eq, S13, T13]
      have hb1 : 0 ≤ b1 := by dsimp only [b1]; positivity
      have hden1 : 0 < b1 * p.1 + 1 := by positivity
      rw [lt_div_iff₀ hden1, div_lt_iff₀' hab, div_lt_iff₀' (mul_pos hc3 hp1)]
      constructor <;> rintro ⟨hA, hB⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hlaw13, measure_congr hae]; exact prod_expMeasure_relaySurvival hS1 h12 hc3 hm0 hab
  have hsurv_nn : 0 ≤ exactRelaySurvival ch.«λS1» ch.«λ12» c3 a1 b1 m :=
    setIntegral_nonneg measurableSet_Ioi fun x1 _ ↦ by positivity
  rw [hset_eq, hind_sets, hP13, hP2, ← ENNReal.ofReal_mul hsurv_nn, mul_comm]

private lemma aemeasurable_minSINR {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    (θ δ η β ρ pN pF : ℝ) : AEMeasurable (sinrMin ch θ δ η β ρ pN pF) P := by
  let g : ℝ × ℝ × ℝ → ℝ := fun z ↦ min
    (((1 - δ) * ρ * z.1 * pF) / (β ^ 2 * (1 - δ) * ρ * z.1 * pN + 1))
    (min ((ρ * z.2.1 * pF) / (ρ * z.2.1 * pN + 1))
      (z.2.2 * (η * ρ * z.1 * (3 * θ / (1 - θ) + δ))))
  have hcomp : sinrMin ch θ δ η β ρ pN pF =
      fun ω ↦ g (‖ch.hS1 ω‖ ^ 2, ‖ch.hS2 ω‖ ^ 2, ‖ch.h12 ω‖ ^ 2) := by
    ext ω; simp only [sinrMin, sinrX3ToX2Paper_apply, sinrX3Phase1_apply, sinrX3Phase2_apply,
      relayPower_apply, g]
  rw [hcomp]; exact (by fun_prop : Measurable g).comp_aemeasurable
    (hch.hS1_law.aemeasurable.prodMk (hch.hS2_law.aemeasurable.prodMk hch.h12_law.aemeasurable))

private lemma aestronglyMeasurable_instCapX3 {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [IsRayleighRelayChannel ch P]
    (θ δ η β ρ pN pF : ℝ) :
    AEStronglyMeasurable (fun ω ↦ instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
      (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω))) P := by
  simp_rw [instCapX3_eq_mul_log]
  exact (((aemeasurable_minSINR θ δ η β ρ pN pF).const_add 1).log.const_mul
    ((1 - θ) / (3 * Real.log 2))).aestronglyMeasurable

private lemma integrable_instCapX3 {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hpN : 0 < pN) (hpF : 0 < pF) :
    Integrable (fun ω ↦ instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
      (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω))) P := by
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  refine Integrable.of_bound (aestronglyMeasurable_instCapX3 θ δ η β ρ pN pF)
    (((1 - θ) / 3) * Real.logb 2 (1 + pF / pN)) (ae_of_all P fun ω ↦ ?_)
  have hnn : 0 ≤ instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
      (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) :=
    instCapX3_nonneg hθ1.le (sinrX3ToX2Paper_nonneg hδ1 hρ hpN.le hpF.le β _)
      (sinrX3Phase1_nonneg hρ hpN.le hpF.le _) (sinrX3Phase2_nonneg hη hρ hθ0 hθ1.le hδ0 _ _)
  rw [Real.norm_of_nonneg hnn]; simp only [instCapX3_apply]
  refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) (by linarith)
  · have hmin0 : 0 ≤ sinrMin ch θ δ η β ρ pN pF ω :=
      le_min (sinrX3ToX2Paper_nonneg hδ1 hρ hpN.le hpF.le β _)
        (le_min (sinrX3Phase1_nonneg hρ hpN.le hpF.le _)
          (sinrX3Phase2_nonneg hη hρ hθ0 hθ1.le hδ0 _ _))
    dsimp only [sinrMin] at hmin0; linarith
  · have hmin : sinrMin ch θ δ η β ρ pN pF ω ≤ sinrX3Phase1 ρ pN pF (ch.hS2 ω) :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [sinrMin] at hmin; linarith [sinrX3Phase1_lt_ratio hρ hpN hpF (ch.hS2 ω)]

/-- Exact integral formula for $\mathbb{E}[C_{x_3}]$ under independent Rayleigh fading. -/
theorem expectedCapX3_eq_exact {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : 0 < ρ) (hpN : 0 < pN) (hpF : 0 < pF) :
    ∫ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
        (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ∂P =
      ergodicCapX3Exact θ δ η β ch.«λS1» ch.«λS2» ch.«λ12» ρ pN pF := by
  have hS1 := «λS1_pos» (ch := ch) (P := P); have hprob := hch.indep.iIndep.isProbabilityMeasure
  let M : Ω → ℝ := sinrMin ch θ δ η β ρ pN pF
  have hM_nonneg : ∀ ω, 0 ≤ M ω := fun ω ↦
    le_min (sinrX3ToX2Paper_nonneg hδ1.le hρ.le hpN.le hpF.le β _)
      (le_min (sinrX3Phase1_nonneg hρ.le hpN.le hpF.le _)
        (sinrX3Phase2_nonneg hη.le hρ.le hθ0 hθ1.le hδ0.le _ _))
  have hM_lt : ∀ ω, M ω < pF / pN := fun ω ↦ ((min_le_right _ _).trans
    (min_le_left _ _)).trans_lt (sinrX3Phase1_lt_ratio hρ.le hpN hpF (ch.hS2 ω))
  have hint_cap := integrable_instCapX3 (ch := ch) (P := P) (β := β) hθ0 hθ1 hδ0.le hδ1.le
    hη.le hρ.le hpN hpF
  have hint_log : Integrable (fun ω ↦ Real.log (1 + M ω)) P := by
    have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [show (fun ω ↦ Real.log (1 + M ω)) = fun ω ↦ ((3 * Real.log 2) / (1 - θ)) *
        instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
          (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) by
      ext ω; rw [instCapX3_eq_mul_log]
      change Real.log (1 + M ω) = ((3 * Real.log 2) / (1 - θ)) *
        (((1 - θ) / (3 * Real.log 2)) * Real.log (1 + M ω)); field_simp [h1θ, hlog2]]
    exact hint_cap.const_mul _
  have hcake := lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all P hM_nonneg)
    (aemeasurable_minSINR θ δ η β ρ pN pF) (fun _ ht ↦ intervalIntegrable_one_add_inv ht.le)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
  have hlhs : (∫⁻ ω, ENNReal.ofReal (∫ s in (0 : ℝ)..M ω, (1 + s)⁻¹) ∂P) =
      ENNReal.ofReal (∫ ω, Real.log (1 + M ω) ∂P) := by
    rw [lintegral_congr fun ω ↦ congrArg ENNReal.ofReal (integral_one_add_inv (hM_nonneg ω)),
      ← ofReal_integral_eq_lintegral_ofReal hint_log
        (ae_of_all P fun ω ↦ Real.log_nonneg (by linarith [hM_nonneg ω]))]
  have hsurv_nn : ∀ m, 0 ≤ exactRelaySurvival ch.«λS1» ch.«λ12»
      (η * ρ * (3 * θ / (1 - θ) + δ)) ((1 - δ) * ρ * pF) (β ^ 2 * (1 - δ) * ρ * pN) m :=
    fun m ↦ setIntegral_nonneg measurableSet_Ioi fun x1 _ ↦ by positivity
  let F : ℝ → ℝ := fun m ↦ (1 + m)⁻¹ * Real.exp (-(ch.«λS2»⁻¹ * (m / (ρ * (pF - pN * m))))) *
    exactRelaySurvival ch.«λS1» ch.«λ12» (η * ρ * (3 * θ / (1 - θ) + δ))
      ((1 - δ) * ρ * pF) (β ^ 2 * (1 - δ) * ρ * pN) m
  have hF_nonneg : ∀ m ∈ Set.Ioo 0 (pF / pN), 0 ≤ F m := fun m hm ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith [hm.1])) (Real.exp_pos _).le) (hsurv_nn m)
  have hrhs_eq : (∫⁻ m in Set.Ioi (0 : ℝ), P {ω | m < M ω} * ENNReal.ofReal ((1 + m)⁻¹)) =
      ∫⁻ m in Set.Ioo 0 (pF / pN), ENNReal.ofReal (F m) := by
    have hsplit : (∫⁻ m in Set.Ioi (0 : ℝ), P {ω | m < M ω} * ENNReal.ofReal ((1 + m)⁻¹)) =
        ∫⁻ m in Set.Ioo 0 (pF / pN), P {ω | m < M ω} * ENNReal.ofReal ((1 + m)⁻¹) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun m ↦ ?_; by_cases hm_pos : 0 < m
      · by_cases hm_lt : m < pF / pN
        · simp [hm_pos, hm_lt]
        · have hemp : {ω | m < M ω} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            exact (hM_lt ω).le.trans (not_lt.mp hm_lt)
          simp [hm_pos, hm_lt, hemp]
      · simp [hm_pos, show m ∉ Set.Ioo 0 (pF / pN) from fun h ↦ hm_pos h.1]
    rw [hsplit]; refine setLIntegral_congr_fun measurableSet_Ioo fun m hm ↦ ?_
    have hm0 : 0 < m := hm.1
    rw [measure_lt_minSINR_eq (ch := ch) (P := P) hθ0 hθ1 hδ0 hδ1 hη hβ0 hβ1 hρ hpN hm.1 hm.2,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hsurv_nn m))]
    congr 1; dsimp only [F]; ring
  have hint_F : IntegrableOn F (Set.Ioo 0 (pF / pN)) := by
    let G : ℝ → ℝ := fun m ↦ P.real {ω | m < M ω} * (1 + m)⁻¹
    have hG_anti : Antitone fun m : ℝ ↦ P.real {ω | m < M ω} :=
      fun _ _ hm ↦ measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hm.trans_lt hω)
    have hG_int : IntegrableOn G (Set.Ioo 0 (pF / pN)) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (hG_anti.measurable.mul (by fun_prop)).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
      have hm0 : 0 < m := hm.1
      have h0 : 0 ≤ P.real {ω | m < M ω} := measureReal_nonneg
      have h1 : P.real {ω | m < M ω} ≤ 1 := measureReal_le_one
      rw [Real.norm_of_nonneg (mul_nonneg h0 (by positivity))]
      nlinarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + m)]
    refine hG_int.congr_fun (fun m hm ↦ ?_) measurableSet_Ioo
    dsimp only [G, F]
    rw [measureReal_def,
      measure_lt_minSINR_eq (ch := ch) (P := P) hθ0 hθ1 hδ0 hδ1 hη hβ0 hβ1 hρ hpN hm.1 hm.2,
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hsurv_nn m))]; ring
  have hlog_eq : ∫ ω, Real.log (1 + M ω) ∂P = ∫ m in Set.Ioo 0 (pF / pN), F m :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun ω ↦ Real.log_nonneg (by linarith [hM_nonneg ω]))
      (setIntegral_nonneg measurableSet_Ioo hF_nonneg)).mp
      (hlhs.symm.trans (hcake.trans (hrhs_eq.trans (ofReal_integral_eq_lintegral_ofReal hint_F
        (ae_restrict_of_forall_mem measurableSet_Ioo hF_nonneg)).symm)))
  simp_rw [instCapX3_eq_mul_log]; rw [integral_const_mul]
  change ((1 - θ) / (3 * Real.log 2)) * ∫ ω, Real.log (1 + M ω) ∂P = _
  rw [hlog_eq, ergodicCapX3Exact_apply]

/-- Exact integral formula for the total ergodic capacity $C_2 = \mathbb{E}[C_{x_1}] +
\mathbb{E}[C_{x_3}]$ of $UE_2$. -/
theorem ergodicCapUE2_eq_exact {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : 0 < ρ) (hpN : 0 < pN) (hpF : 0 < pF) :
    ∫ ω, (instCapX1 θ ρ (ch.hS2 ω) + instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
          (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω))) ∂P =
      ergodicCapUE2Exact θ δ η β ch.«λS1» ch.«λS2» ch.«λ12» ρ pN pF := by
  rw [integral_add (integrable_instCapX1 θ hρ) (integrable_instCapX3 hθ0 hθ1 hδ0.le hδ1.le
      hη.le hρ.le hpN hpF), expectedCapX1_eq hρ,
    expectedCapX3_eq_exact hθ0 hθ1 hδ0 hδ1 hη hβ0 hβ1 hρ hpN hpF, ergodicCapUE2Exact_apply]

/-! ### Upper Bounds and Counterexamples to Theorem 2 and Proof CDFs -/

private lemma integral_instCapX3_le_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF : ℝ} {B : Ω → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) (hpF : 0 ≤ pF)
    (hB : ∀ ω, sinrMin ch θ δ η β ρ pN pF ω ≤ B ω) (hB_int : Integrable B P) :
    0 ≤ ∫ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
        (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ∂P ∧
      ∫ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
        (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ∂P ≤
      ((1 - θ) / (3 * Real.log 2)) * ∫ ω, B ω ∂P := by
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  have h1θ := sub_nonneg.mpr hθ1.le; have hpref : 0 ≤ (1 - θ) / (3 * Real.log 2) := by positivity
  have h1 := fun ω ↦ sinrX3ToX2Paper_nonneg hδ1 hρ hpN hpF β (ch.hS1 ω)
  have h2 := fun ω ↦ sinrX3Phase1_nonneg hρ hpN hpF (ch.hS2 ω)
  have h3 := fun ω ↦ sinrX3Phase2_nonneg hη hρ hθ0 hθ1.le hδ0 (ch.hS1 ω) (ch.h12 ω)
  have hnn := fun ω ↦ instCapX3_nonneg hθ1.le (h1 ω) (h2 ω) (h3 ω)
  have hle : ∀ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
      (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ≤
      ((1 - θ) / (3 * Real.log 2)) * B ω := by
    intro ω
    have hm0 : 0 ≤ sinrMin ch θ δ η β ρ pN pF ω := le_min (h1 ω) (le_min (h2 ω) (h3 ω))
    have hlog : Real.log (1 + sinrMin ch θ δ η β ρ pN pF ω) ≤ sinrMin ch θ δ η β ρ pN pF ω := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + sinrMin ch θ δ η β ρ pN pF ω)]
    rw [instCapX3_eq_mul_log]; exact mul_le_mul_of_nonneg_left (hlog.trans (hB ω)) hpref
  have hint : Integrable (fun ω ↦ instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
      (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω))) P :=
    (hB_int.const_mul ((1 - θ) / (3 * Real.log 2))).mono'
      (aestronglyMeasurable_instCapX3 θ δ η β ρ pN pF)
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hnn ω)]; exact hle ω)
  refine ⟨integral_nonneg hnn,
    by rw [← integral_const_mul]; exact integral_mono hint (hB_int.const_mul _) hle⟩

/-- Relay-power upper bound on $\mathbb{E}[C_{x_3}]$ using independence of $|h_{S,1}|^2$ and
$|h_{1,2}|^2$. -/
theorem expectedCapX3_le_relayBound {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) :
    0 ≤ ∫ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
        (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ∂P ∧
      ∫ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
        (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ∂P ≤
      ((1 - θ) / (3 * Real.log 2)) * η * ρ * (3 * θ / (1 - θ) + δ) * ch.«λS1» * ch.«λ12» := by
  have hS1 := «λS1_pos» (ch := ch) (P := P); have h12 := «λ12_pos» (ch := ch) (P := P)
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  let c : ℝ := η * ρ * (3 * θ / (1 - θ) + δ)
  let B : Ω → ℝ := fun ω ↦ c * (‖ch.hS1 ω‖ ^ 2 * ‖ch.h12 ω‖ ^ 2)
  have hint1 := integrable_normSq_of_hasLaw hS1 hch.hS1_law
  have hint3 := integrable_normSq_of_hasLaw h12 hch.h12_law
  have hle_B : ∀ ω, sinrMin ch θ δ η β ρ pN pF ω ≤ B ω := fun ω ↦ ((min_le_right _ _).trans
    (min_le_right _ _)).trans_eq (by simp only [sinrX3Phase2_apply, relayPower_apply, B, c]; ring)
  have hbound := integral_instCapX3_le_of_pointwise hθ0 hθ1 hδ0 hδ1 hη hρ hpN hpF hle_B
    (((indepFun_normSq_hS1_h12 (P := P)).integrable_mul hint1 hint3).const_mul c)
  have hprod : ∫ ω, (‖ch.hS1 ω‖ ^ 2 * ‖ch.h12 ω‖ ^ 2) ∂P = ch.«λS1» * ch.«λ12» := by
    rw [show (fun ω ↦ ‖ch.hS1 ω‖ ^ 2 * ‖ch.h12 ω‖ ^ 2) =
        (fun ω ↦ ‖ch.hS1 ω‖ ^ 2) * (fun ω ↦ ‖ch.h12 ω‖ ^ 2) from rfl,
      (indepFun_normSq_hS1_h12 (P := P)).integral_mul_eq_mul_integral
        hint1.aestronglyMeasurable hint3.aestronglyMeasurable,
      integral_normSq_of_hasLaw hS1 hch.hS1_law, integral_normSq_of_hasLaw h12 hch.h12_law]
  exact ⟨hbound.1, hbound.2.trans_eq (by simp only [B, integral_const_mul, hprod, c]; ring)⟩

/-- For any Rayleigh relay channel and valid system parameters, Theorem 2 strictly overestimates the
true ergodic capacity $C_2$ for all sufficiently small energy-harvesting efficiencies
$\eta \in (0, 1)$. -/
theorem ergodicCapUE2_lt_paper_of_small_ehEff {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ ρ pN pF : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 < ρ) (hpN0 : 0 < pN) (hpN1 : pN < 1) (hpNF : pN + pF = 1) (β : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∫ ω, (instCapX1 θ ρ (ch.hS2 ω) +
        instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
          (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω))) ∂P <
      ergodicCapUE2Paper θ δ ch.«λS1» ch.«λS2» ch.«λ12» ρ pN := by
  have hS1 := «λS1_pos» (ch := ch) (P := P); have h12 := «λ12_pos» (ch := ch) (P := P)
  have hpF : 0 < pF := by linarith
  set T₁ : ℝ := paperFirstTermUE2 θ δ ch.«λS1» ch.«λ12» ρ pN
  have hT₁ := paperFirstTermUE2_pos hθ1 hδ1 hS1 h12 hρ hpN0 hpN1
  have h1θ := sub_pos.mpr hθ1; have hlog2 := Real.log_pos one_lt_two
  set K : ℝ := ((1 - θ) / (3 * Real.log 2)) * ρ * (3 * θ / (1 - θ) + δ) * ch.«λS1» * ch.«λ12»
  have hK : 0 < K := by
    have h3θ : 0 < 3 * θ / (1 - θ) + δ := by positivity
    dsimp only [K]; positivity
  refine ⟨min 1 (T₁ / K), lt_min zero_lt_one (div_pos hT₁ hK), min_le_left _ _,
    fun η hη0 hη_lt ↦ ?_⟩
  have hKη : K * η < T₁ := by
    rw [mul_comm]; exact (lt_div_iff₀ hK).mp (hη_lt.trans_le (min_le_right _ _))
  have hX3 := (expectedCapX3_le_relayBound hθ0.le hθ1 hδ0.le hδ1.le hη0.le hρ.le hpN0.le hpF.le
    (ch := ch) (P := P) (β := β)).2
  have hX3_lt : ∫ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
      (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ∂P < T₁ := by
    rw [show ((1 - θ) / (3 * Real.log 2)) * η * ρ * (3 * θ / (1 - θ) + δ) *
        ch.«λS1» * ch.«λ12» = K * η by dsimp only [K]; ring] at hX3
    exact hX3.trans_lt hKη
  rw [integral_add (integrable_instCapX1 θ hρ) (integrable_instCapX3 hθ0.le hθ1 hδ0.le hδ1.le
      hη0.le hρ.le hpN0 hpF), expectedCapX1_eq hρ, ergodicCapUE2Paper_apply]; linarith

/-- Specialization of the small-$\eta$ counterexample to `paperBenchmarkChannel` and
`paperBenchmarkConfig`. -/
theorem exists_small_ehEff_ergodicCapUE2_lt_paper_benchmark :
    let cfg := paperBenchmarkConfig
    let ch := paperBenchmarkChannel
    let P := canonicalRayleighMeasure (pathLossVariance (3 / 5) 2) (pathLossVariance 1 2)
      (pathLossVariance (2 / 5) 2)
    let ρ := transmitSNR cfg.power cfg.noiseVar
    let pN := nomaPowerNear cfg.rateTarget1 cfg.rateTarget2
    let pF := nomaPowerFar cfg.rateTarget1 cfg.rateTarget2
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∫ ω, (instCapX1 cfg.tsRatio ρ (ch.hS2 ω) + instCapX3 cfg.tsRatio
          (sinrX3ToX2Paper cfg.psRatio cfg.sicFactor ρ pN pF (ch.hS1 ω))
          (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
          (sinrX3Phase2 η ρ cfg.tsRatio cfg.psRatio (ch.hS1 ω) (ch.h12 ω))) ∂P <
      ergodicCapUE2Paper cfg.tsRatio cfg.psRatio ch.«λS1» ch.«λS2» ch.«λ12» ρ pN := by
  intro cfg ch P ρ pN pF; have hcfg := isAdmissibleSwiptNoma_paperBenchmark
  have hpN0 := nomaPowerNear_pos hcfg.rateTarget1_pos hcfg.rateTarget2_pos
  have hpN1 := nomaPowerNear_lt_one hcfg.rateTarget1_pos hcfg.rateTarget2_pos
  obtain ⟨η₀, hη₀_pos, _, hlt⟩ := ergodicCapUE2_lt_paper_of_small_ehEff hcfg.tsRatio_pos
    hcfg.tsRatio_lt_one hcfg.psRatio_pos hcfg.psRatio_lt_one (transmitSNR_config_pos cfg) hpN0 hpN1
    (nomaPowerNear_add_nomaPowerFar cfg.rateTarget1 cfg.rateTarget2)
    cfg.sicFactor (ch := ch) (P := P)
  exact ⟨η₀ / 2, half_pos hη₀_pos, by linarith,
    hlt (η₀ / 2) (half_pos hη₀_pos) (half_lt_self hη₀_pos)⟩

/-- Direct-link upper bound on $\mathbb{E}[C_{x_3}]$ using $\gamma_{x_3}^{t_1} \le
\rho |h_{S,2}|^2 p_F$. -/
theorem expectedCapX3_le_directBound {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) :
    ∫ ω, instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
        (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) ∂P ≤
      ((1 - θ) / (3 * Real.log 2)) * ρ * pF * ch.«λS2» := by
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  let B : Ω → ℝ := fun ω ↦ (ρ * pF) * ‖ch.hS2 ω‖ ^ 2
  have hle_B : ∀ ω, sinrMin ch θ δ η β ρ pN pF ω ≤ B ω := fun ω ↦ by
    refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_; simp only [sinrX3Phase1_apply, B]
    have hden : 1 ≤ ρ * ‖ch.hS2 ω‖ ^ 2 * pN + 1 := by
      linarith [mul_nonneg (mul_nonneg hρ (sq_nonneg ‖ch.hS2 ω‖)) hpN]
    exact (div_le_self (by positivity) hden).trans_eq (by ring)
  exact (integral_instCapX3_le_of_pointwise hθ0 hθ1 hδ0 hδ1 hη hρ hpN hpF hle_B
    ((integrable_normSq_of_hasLaw hch.«λS2_pos» hch.hS2_law).const_mul (ρ * pF))).2.trans_eq (by
      simp only [B, integral_const_mul, integral_normSq_of_hasLaw hch.«λS2_pos» hch.hS2_law]
      ring)

/-- Even at unit energy-harvesting efficiency $\eta = 1$ (and for every residual SIC factor $\beta$,
including both $\beta = 1$ and $\beta = 0$), Theorem 2 strictly overestimates the true ergodic
capacity on `canonicalRayleighChannel λS1 λS2 λ12` whenever $0 < \lambda_{S,2} <
\min(\lambda_{S,1}, \lambda_{1,2})$ is sufficiently small. -/
theorem «ergodicCapUE2_lt_paper_of_small_λS2» {θ δ «λS1» «λ12» ρ pN pF : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hS1 : 0 < «λS1») (h12 : 0 < «λ12»)
    (hρ : 0 < ρ) (hpN0 : 0 < pN) (hpN1 : pN < 1) (hpNF : pN + pF = 1) :
    ∃ u : ℝ, 0 < u ∧ u ≤ min «λS1» «λ12» ∧ ∀ «λS2» : ℝ, 0 < «λS2» → «λS2» < u → ∀ β : ℝ,
        let ch := canonicalRayleighChannel «λS1» «λS2» «λ12»
        let P := canonicalRayleighMeasure «λS1» «λS2» «λ12»
        ∫ ω, (instCapX1 θ ρ (ch.hS2 ω) +
          instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
            (sinrX3Phase2 1 ρ θ δ (ch.hS1 ω) (ch.h12 ω))) ∂P <
        ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN := by
  have hpF : 0 < pF := by linarith
  set T₁ : ℝ := paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN
  have hT₁ := paperFirstTermUE2_pos hθ1 hδ1 hS1 h12 hρ hpN0 hpN1
  have h1θ := sub_pos.mpr hθ1; have hlog2 := Real.log_pos one_lt_two
  set C : ℝ := ((1 - θ) / (3 * Real.log 2)) * ρ * pF
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min (min «λS1» «λ12») (T₁ / C),
    lt_min (lt_min hS1 h12) (div_pos hT₁ hC), min_le_left _ _, fun «λS2» hS2_pos hS2_lt β ↦ ?_⟩
  intro ch P
  have hS2_lt1 := (hS2_lt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hS2_lt2 := (hS2_lt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hch := isRayleighRelayChannel_canonical hS2_pos hS2_lt1 hS2_lt2
  have hC_lt : C * «λS2» < T₁ := by
    rw [mul_comm]; exact (lt_div_iff₀ hC).mp (hS2_lt.trans_le (min_le_right _ _))
  have hX3_lt := (expectedCapX3_le_directBound hθ0 hθ1 hδ0 hδ1.le zero_le_one hρ.le hpN0.le hpF.le
    (ch := ch) (P := P) (η := 1) (β := β)).trans_lt hC_lt
  rw [integral_add (integrable_instCapX1 θ hρ) (integrable_instCapX3 hθ0 hθ1 hδ0 hδ1.le
      zero_le_one hρ.le hpN0 hpF), expectedCapX1_eq hρ, ergodicCapUE2Paper_apply]
  have hlam2 : ch.«λS2» = «λS2» := rfl; rw [hlam2]; linarith

/-- The printed CDF formula for the minimum SINR $M$ in the proof of Theorem 2 simplifies
identically to zero. -/
theorem paperCdfM_eq_zero (m r s : ℝ) :
    (1 - Real.exp (-m / (r + s))) - (1 - Real.exp (-m / (r + s))) = 0 := by ring

/-- The printed CDF formula for $L$ in the proof of Theorem 2 evaluates to $p_N$ at zero when
$p_F + p_N = 1$, failing to vanish whenever $p_N \neq 0$. -/
theorem paperCdfL_at_zero_ne_zero {ρ «λS1» pF pN δ : ℝ}
    (hρ : ρ ≠ 0) (hlam : «λS1» ≠ 0) (hδ : δ ≠ 1) (hpFN : pF + pN = 1) :
    1 - (ρ * «λS1» * pF * (1 - δ)) / ((1 - δ) * (ρ * «λS1» * pF + ρ * «λS1» * pN)) *
      Real.exp 0 = pN := by
  have h1δ := sub_ne_zero.mpr hδ.symm
  rw [show ρ * «λS1» * pF + ρ * «λS1» * pN = ρ * «λS1» by rw [← mul_add, hpFN, mul_one],
    Real.exp_zero, mul_one]; field_simp [h1δ, hρ, hlam]; linarith

end Papers.arxiv_2106_10799
