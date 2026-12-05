module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamol Pender, Sergio Palomo, "Overlap Times
   in the Infinite Server Queue", arXiv:2104.14437v1, https://arxiv.org/abs/2104.14437v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Equilibrium

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions and Integral Identities for Overlap Times in the $M_t/G/\infty$ Queue

Foundational analytical, algebraic, and point-process definitions and deterministic identities for
Sergio Palomo and Jamol Pender, *Overlap Times in the Infinite Server Queue* (`arXiv:2104.14437`).

## Main declarations

* `Papers.arxiv_2104_14437.mtGInfMean`, `mtGInfMeanZero`, `mtGInfMeanZero_eq_mtGInfMean`,
  `mtGInfMeanZero_const`, `mtGInfMeanZero_exp`, `mtGInfMean_eq_expectation_integral`,
  `integrable_strip_of_integrableOn_Iic`, `integrable_strip_of_bdd_of_integrable_id`,
  `mtGInfMean_eq_excess`, `excessCdf`, `integral_Ioi_tail_eq_integral_id`,
  `excessCdf_eq_equilibriumExcessLaw`, `ode_solution_unique`: $M_t/G/\infty$ mean queue length,
  stationary excess distribution function, and linear ODE uniqueness.
* `Papers.arxiv_2104_14437.upperIncompleteGamma_eq_exp_mul_integral`,
  `not_upperIncompleteGamma_shift_lower_x`, `scaled_lowerIncompleteGamma_eq_integral`,
  `scaled_upperIncompleteGamma_eq_integral`: incomplete Gamma identities and Section 2.2
  counterexample.
* `Papers.arxiv_2104_14437.departureTime`, `overlapTime`, `overlapTime_nonneg`,
  `overlapTime_eq_min_posPart_departureTime`, `overlapTime_eq_min_posPart_add_sub`,
  `overlapTime_eq_min_posPart_sub`, `overlapTime_gt_iff`, `tripleOverlapTime`,
  `tripleOverlapTime_eq`: departure times and pairwise/triple overlap algebraic decompositions.
* `Papers.arxiv_2104_14437.arrivalIntensity`, `arrivalCount`, `arrivalsDuringService`,
  `queueLength`, `overlapCount`, `arrivalsDuringResidual`, `residualQueueLength`,
  `residualOverlapCount`: marked point-process intensity and queue/overlap count observables.

## Source correspondence (`main.tex`, `arXiv:2104.14437`)

* Section 2.1 (`\label{Stoc:Model}`, Eqs. (1)–(5), `\label{ode_soln}`): `mtGInfMean`,
  `mtGInfMeanZero`, `mtGInfMeanZero_eq_mtGInfMean`, `mtGInfMeanZero_const`, `mtGInfMeanZero_exp`,
  `mtGInfMean_eq_expectation_integral`, `mtGInfMean_eq_excess`, `excessCdf`,
  `integral_Ioi_tail_eq_integral_id`, `excessCdf_eq_equilibriumExcessLaw`, `ode_solution_unique`.
* Section 2.2: `upperIncompleteGamma_eq_exp_mul_integral`,
  `not_upperIncompleteGamma_shift_lower_x`, `scaled_lowerIncompleteGamma_eq_integral`,
  `scaled_upperIncompleteGamma_eq_integral`.
* Section 2.3 (Eqs. (6)–(11)) and Section 5: `departureTime`, `overlapTime`,
  `overlapTime_nonneg`, `overlapTime_eq_min_posPart_departureTime`,
  `overlapTime_eq_min_posPart_add_sub`, `overlapTime_eq_min_posPart_sub`, `overlapTime_gt_iff`,
  `tripleOverlapTime`, `tripleOverlapTime_eq`.
* Section 3 (Eqs. (21)–(26)) and Section 4 (Eqs. (49), (56)): `arrivalIntensity`,
  `arrivalCount`, `arrivalsDuringService`, `queueLength`, `overlapCount`,
  `arrivalsDuringResidual`, `residualQueueLength`, `residualOverlapCount`.

## Formalization Notes

* Section 2.2 (incomplete Gamma shifted integral): the source writes
  $\Gamma(a, x) = e^{-x} \int_x^\infty (t + x)^{a - 1} e^{-t}\,dt$ with lower limit $x$ instead
  of $0$; `not_upperIncompleteGamma_shift_lower_x` refutes limit $x$ at $(1, 1)$, and
  `upperIncompleteGamma_eq_exp_mul_integral` proves the corrected identity with lower limit $0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_14437

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### $M_t/G/\infty$ Mean, Equilibrium Excess CDF, and Linear ODE -/

/-- Time-varying mean queue length $\int_{-\infty}^t \overline{G}(t - u)\lambda(u)\,du$ of an
$M_t/G/\infty$ queue with arrival rate `lam` and service law `G`,
where $\overline{G}(x) = G((x, \infty))$. -/
def mtGInfMean (lam : ℝ → ℝ) (G : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ u in Iic t, G.real (Ioi (t - u)) * lam u

/-- Unfolding lemma for `mtGInfMean`. -/
theorem mtGInfMean_def (lam : ℝ → ℝ) (G : Measure ℝ) (t : ℝ) :
    mtGInfMean lam G t = ∫ u in Iic t, G.real (Ioi (t - u)) * lam u := rfl

/-- Time-varying mean queue length $\int_0^t \overline{G}(t - u)\lambda(u)\,du$ of an
$M_t/G/\infty$ queue initialized empty at time $0$. -/
def mtGInfMeanZero (lam : ℝ → ℝ) (G : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioc 0 t, G.real (Ioi (t - u)) * lam u

/-- Unfolding lemma for `mtGInfMeanZero`. -/
theorem mtGInfMeanZero_def (lam : ℝ → ℝ) (G : Measure ℝ) (t : ℝ) :
    mtGInfMeanZero lam G t = ∫ u in Ioc 0 t, G.real (Ioi (t - u)) * lam u := rfl

/-- When the arrival rate `lam` vanishes on $(-\infty, 0]$ and `0 ≤ t`, the empty-start
$M_t/G/\infty$ mean coincides with the full-history mean `mtGInfMean`. -/
theorem mtGInfMeanZero_eq_mtGInfMean {lam : ℝ → ℝ} (G : Measure ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hlam : ∀ u ≤ 0, lam u = 0) :
    mtGInfMeanZero lam G t = mtGInfMean lam G t := by
  rw [mtGInfMeanZero_def, mtGInfMean_def, ← Iic_union_Ioc_eq_Iic ht]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Iic.union measurableSet_Ioc) subset_union_right fun u hu ↦ ?_).symm
  have hu0 : u ≤ 0 := by
    simp only [Set.mem_sdiff, mem_union, mem_Iic, mem_Ioc, not_and, not_le] at hu
    rcases hu with ⟨h1 | h1, h2⟩
    · exact h1
    · linarith [h2 h1.1]
  rw [hlam u hu0, mul_zero]

/-- For a constant arrival rate `r` and `0 ≤ t`, `mtGInfMeanZero` reduces by the change of
variables $v = t - u$ to `r * ∫ u in Ioc 0 t, G.real (Ioi u)`. -/
theorem mtGInfMeanZero_const (r : ℝ) (G : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mtGInfMeanZero (fun _ ↦ r) G t = r * ∫ u in Ioc 0 t, G.real (Ioi u) := by
  rw [mtGInfMeanZero_def]
  have hcomm : (∫ u in Ioc 0 t, G.real (Ioi (t - u)) * r) =
      r * ∫ u in Ioc 0 t, G.real (Ioi (t - u)) := by
    simp_rw [mul_comm _ r]; exact integral_const_mul r _
  rw [hcomm, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun u ↦ G.real (Ioi u)) t,
    sub_self, sub_zero, intervalIntegral.integral_of_le ht]

/-- For constant arrival rate `r` and exponential service times of rate `μ > 0`, the empty-start
mean queue length at time `t ≥ 0` is $(r / \mu)(1 - e^{-\mu t})$. -/
theorem mtGInfMeanZero_exp (r : ℝ) {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    mtGInfMeanZero (fun _ ↦ r) (expMeasure μ) t = r / μ * (1 - Real.exp (-(μ * t))) := by
  rw [mtGInfMeanZero_const r (expMeasure μ) ht, ← intervalIntegral.integral_of_le ht]
  have hcongr : (∫ u in (0 : ℝ)..t, (expMeasure μ).real (Ioi u)) =
      ∫ u in (0 : ℝ)..t, Real.exp (-(μ * u)) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [uIoc_of_le ht] at hu
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hμ u, ite_eq_left hu.1.le]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -(Real.exp (-(μ * x)) / μ)) (Real.exp (-(μ * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(μ * x)) (-μ) u := by
      have h0 : HasDerivAt (fun x : ℝ ↦ -μ * x) (-μ) u := by
        simpa using (hasDerivAt_id u).const_mul (-μ)
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
    convert ((h1.exp).div_const μ).neg using 1
    field_simp [hμ.ne']
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(μ * u))) volume 0 t :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(μ * u))).intervalIntegrable 0 t
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  field_simp [hμ.ne']; ring

/-- Service-time expectation representation of the $M_t/G/\infty$ mean queue length:
$q^\infty(t) = \mathbb{E}\left[\int_{t - S}^t \lambda(u)\,du\right]$. -/
theorem mtGInfMean_eq_expectation_integral {lam : ℝ → ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] (t : ℝ)
    (hint : Integrable
      (Function.uncurry fun u s : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0)
      (volume.prod G)) :
    mtGInfMean lam G t = ∫ s, (∫ u in Ioc (t - s) t, lam u) ∂G := by
  have hinner_s : ∀ u : ℝ,
      (∫ s : ℝ, (if u ≤ t ∧ t - u < s then lam u else 0) ∂G) =
        (Iic t).indicator (fun x ↦ G.real (Ioi (t - x)) * lam x) u := by
    intro u
    by_cases hut : u ≤ t
    · have hfun : (fun s : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0) =
          (Ioi (t - u)).indicator (fun _ ↦ lam u) := by
        ext s; simp only [hut, true_and, indicator_apply, mem_Ioi]
      rw [hfun, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        indicator_of_mem (mem_Iic.2 hut)]
    · have hfun : (fun s : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0) = fun _ ↦ 0 := by
        ext s; simp [hut]
      rw [hfun, integral_zero, indicator_of_notMem (mt mem_Iic.1 hut)]
  have hinner_u : ∀ s : ℝ,
      (∫ u : ℝ, (if u ≤ t ∧ t - u < s then lam u else 0)) = ∫ u in Ioc (t - s) t, lam u := by
    intro s
    have hfun : (fun u : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0) =
        (Ioc (t - s) t).indicator lam := by
      ext u; simp only [indicator_apply, mem_Ioc]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨by linarith, h1.1⟩ h2
      · exact absurd ⟨h2.2, by linarith⟩ h1
      · rfl
    rw [hfun, integral_indicator measurableSet_Ioc]
  rw [mtGInfMean_def, ← integral_indicator measurableSet_Iic]
  simp_rw [← hinner_s, ← hinner_u]
  exact integral_integral_swap hint

/-- Product-integrability of the strip integrand `(u, s) ↦ if u ≤ t ∧ t - u < s then lam u else 0`
when `lam` is integrable on `(-∞, t]`. -/
theorem integrable_strip_of_integrableOn_Iic {lam : ℝ → ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {t : ℝ} (hlam : IntegrableOn lam (Iic t)) :
    Integrable
      (Function.uncurry fun u s : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0)
      (volume.prod G) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t ∧ t - p.1 < p.2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (Iic t).indicator lam p.1 * (1 : ℝ)) (volume.prod G) :=
    (hlam.integrable_indicator measurableSet_Iic).mul_prod (integrable_const (1 : ℝ))
  refine (hprod.indicator hS).congr (ae_of_all _ fun ⟨u, s⟩ ↦ ?_)
  simp only [S, indicator_apply, mem_ofPred_eq, mem_Iic, Function.uncurry_apply_pair]
  split_ifs with h1 h2 <;> [simp; exact absurd h1.1 h2; rfl]

/-- Product-integrability of the strip integrand `(u, s) ↦ if u ≤ t ∧ t - u < s then lam u else 0`
when `lam` is measurable and bounded and `G` is supported on `[0, ∞)` with finite first moment. -/
theorem integrable_strip_of_bdd_of_integrable_id {lam : ℝ → ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] (hlam : Measurable lam) (hbdd : ∃ C, ∀ u, |lam u| ≤ C)
    (hG0 : G (Iio 0) = 0) (hGint : Integrable id G) (t : ℝ) :
    Integrable
      (Function.uncurry fun u s : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0)
      (volume.prod G) := by
  obtain ⟨C, hC⟩ := hbdd
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t ∧ t - p.1 < p.2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
  have hS_lt_top : (volume.prod G) S < ∞ := by
    rw [Measure.prod_apply_symm hS]
    have hsec : ∀ s : ℝ, volume ((fun u : ℝ ↦ (u, s)) ⁻¹' S) = ENNReal.ofReal s := by
      intro s
      have heq : (fun u : ℝ ↦ (u, s)) ⁻¹' S = Ioc (t - s) t := by
        ext u; simp only [S, mem_preimage, mem_ofPred_eq, mem_Ioc]
        exact ⟨fun h ↦ ⟨by linarith, h.1⟩, fun h ↦ ⟨h.2, by linarith⟩⟩
      rw [heq, Real.volume_Ioc, sub_sub_cancel]
    simp_rw [hsec]
    have hnn : ∀ᵐ s ∂G, 0 ≤ s := by
      rw [ae_iff]; have hset : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext a; simp
      rw [hset, hG0]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_def id G).mp hGint.2)
    filter_upwards [hnn] with s hs
    rw [Real.eNorm_eq_ofReal_abs, id_eq, abs_of_nonneg hs]
  have hdom : Integrable (S.indicator (fun _ : ℝ × ℝ ↦ C)) (volume.prod G) :=
    (integrableOn_const hS_lt_top.ne).integrable_indicator hS
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun u s : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0)
      (volume.prod G) := by
    have heq : (Function.uncurry fun u s : ℝ ↦ if u ≤ t ∧ t - u < s then lam u else 0) =
        S.indicator (fun p : ℝ × ℝ ↦ lam p.1) := by ext ⟨u, s⟩; simp [S, indicator_apply]
    rw [heq]
    exact ((hlam.comp measurable_fst).indicator hS).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun ⟨u, s⟩ ↦ ?_)
  simp only [S, Function.uncurry_apply_pair, indicator_apply, mem_ofPred_eq]
  split_ifs with h
  · rw [Real.norm_eq_abs]; exact hC u
  · simp

/-- Stationary-excess representation of the $M_t/G/\infty$ mean queue length:
$q^\infty(t) = \mathbb{E}[\lambda(t - S_e)] \cdot \mathbb{E}[S]$ for a nonnegative service-time
law `G` with finite positive mean. -/
theorem mtGInfMean_eq_excess {lam : ℝ → ℝ} (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hG : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) G)
    (hGpos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂G) (t : ℝ) :
    mtGInfMean lam (G.map NNReal.toReal) t =
      (∫ x, lam (t - x) ∂G.equilibriumExcessLaw) * (∫ u : ℝ≥0, (u : ℝ) ∂G) := by
  have hmean_eq : ENNReal.ofReal (∫ u : ℝ≥0, (u : ℝ) ∂G) = ∫⁻ u, (u : ℝ≥0∞) ∂G := by
    rw [ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ fun u ↦ u.coe_nonneg)]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
  have hdens_meas : Measurable fun v : ℝ ↦ (∫⁻ u, (u : ℝ≥0∞) ∂G)⁻¹ * G {u | v < (u : ℝ)} :=
    Measurable.const_mul
      (Antitone.measurable fun _ _ h ↦ measure_mono fun _ hu ↦ h.trans_lt hu) _
  have hdens_lt_top : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
      (∫⁻ u, (u : ℝ≥0∞) ∂G)⁻¹ * G {u | v < (u : ℝ)} < ∞ := by
    refine ae_of_all _ fun v ↦ ENNReal.mul_lt_top ?_ (measure_lt_top G _)
    rw [ENNReal.inv_lt_top, ← hmean_eq]; exact ENNReal.ofReal_pos.mpr hGpos
  have hinv_toReal : ((∫⁻ u, (u : ℝ≥0∞) ∂G)⁻¹).toReal = (∫ u : ℝ≥0, (u : ℝ) ∂G)⁻¹ := by
    rw [ENNReal.toReal_inv, ← hmean_eq, ENNReal.toReal_ofReal hGpos.le]
  have hrhs : (∫ x, lam (t - x) ∂G.equilibriumExcessLaw) =
      (∫ u : ℝ≥0, (u : ℝ) ∂G)⁻¹ *
        ∫ v in Ioi (0 : ℝ), G.real {u : ℝ≥0 | v < (u : ℝ)} * lam (t - v) := by
    rw [Measure.equilibriumExcessLaw_def,
      integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
    have hcongr : (∫ v in Ioi (0 : ℝ),
        ((∫⁻ u, (u : ℝ≥0∞) ∂G)⁻¹ * G {u | v < (u : ℝ)}).toReal • lam (t - v)) =
        ∫ v in Ioi (0 : ℝ),
          (∫ u : ℝ≥0, (u : ℝ) ∂G)⁻¹ * (G.real {u : ℝ≥0 | v < (u : ℝ)} * lam (t - v)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_mul, hinv_toReal, measureReal_def, mul_assoc]
    rw [hcongr, integral_const_mul]
  have hlhs : mtGInfMean lam (G.map NNReal.toReal) t =
      ∫ v in Ioi (0 : ℝ), G.real {u : ℝ≥0 | v < (u : ℝ)} * lam (t - v) := by
    rw [mtGInfMean_def, integral_Iic_eq_integral_Iio]
    have hpre : (fun v : ℝ ↦ t - v) ⁻¹' Iio t = Ioi (0 : ℝ) := by ext v; simp
    have hmp := (volume.measurePreserving_sub_left t).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft t).measurableEmbedding
      (fun u ↦ (G.map NNReal.toReal).real (Ioi (t - u)) * lam u) (Iio t)
    change (∫ v in (fun v : ℝ ↦ t - v) ⁻¹' Iio t, _) = _ at hmp
    rw [hpre] at hmp; rw [← hmp]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [sub_sub_cancel, measureReal_def,
      Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi, measureReal_def]; rfl
  rw [hlhs, hrhs, mul_comm _ (∫ u : ℝ≥0, (u : ℝ) ∂G), ← mul_assoc,
    mul_inv_cancel₀ hGpos.ne', one_mul]

/-- The stationary excess (residual-lifetime) cumulative distribution function
$G_e(t) = \left(\int_0^\infty \overline{G}(u)\,du\right)^{-1} \int_0^t \overline{G}(u)\,du$
associated with a probability measure `G` on `ℝ`. -/
def excessCdf (G : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ u in Ioc 0 t, G.real (Ioi u)) / (∫ u in Ioi 0, G.real (Ioi u))

/-- Unfolding lemma for `excessCdf`. -/
theorem excessCdf_def (G : Measure ℝ) (t : ℝ) :
    excessCdf G t = (∫ u in Ioc 0 t, G.real (Ioi u)) / (∫ u in Ioi 0, G.real (Ioi u)) := rfl

/-- Layer-cake tail-integral identity: for a measure `G` on `ℝ` supported on `[0, ∞)`
with finite first moment, $\int_0^\infty G((u, \infty))\,du = \int x\,dG(x)$. -/
theorem integral_Ioi_tail_eq_integral_id {G : Measure ℝ}
    (hG0 : G (Iio 0) = 0) (hGint : Integrable id G) :
    ∫ u in Ioi 0, G.real (Ioi u) = ∫ x, x ∂G := by
  have hnn : ∀ᵐ a ∂G, 0 ≤ a := by
    rw [ae_iff]; have hset : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext a; simp
    rw [hset, hG0]
  exact (hGint.integral_eq_integral_meas_lt hnn).symm

/-- Identification of `excessCdf (G.map NNReal.toReal) t` with the cumulative distribution
function `(G.equilibriumExcessLaw).real (Iic t)` of the canonical equilibrium excess law. -/
theorem excessCdf_eq_equilibriumExcessLaw (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hG : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) G)
    (hGpos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂G) (t : ℝ) :
    excessCdf (G.map NNReal.toReal) t = G.equilibriumExcessLaw.real (Iic t) := by
  have hmap0 : (G.map NNReal.toReal) (Iio 0) = 0 := by
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iio]
    have hemp : NNReal.toReal ⁻¹' Iio (0 : ℝ) = ∅ := by ext u; simp [not_lt.2 u.coe_nonneg]
    rw [hemp, measure_empty]
  have hmap_int : Integrable (fun x : ℝ ↦ x) (G.map NNReal.toReal) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_coe_nnreal_real.aemeasurable).mpr hG
  have hdenom : (∫ u in Ioi 0, (G.map NNReal.toReal).real (Ioi u)) = ∫ u : ℝ≥0, (u : ℝ) ∂G := by
    rw [integral_Ioi_tail_eq_integral_id hmap0 hmap_int,
      integral_map measurable_coe_nnreal_real.aemeasurable
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
  have hmean_eq : ENNReal.ofReal (∫ u : ℝ≥0, (u : ℝ) ∂G) = ∫⁻ u, (u : ℝ≥0∞) ∂G := by
    rw [ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ fun u ↦ u.coe_nonneg)]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
  have hinv_toReal : ((∫⁻ u, (u : ℝ≥0∞) ∂G)⁻¹).toReal = (∫ u : ℝ≥0, (u : ℝ) ∂G)⁻¹ := by
    rw [ENNReal.toReal_inv, ← hmean_eq, ENNReal.toReal_ofReal hGpos.le]
  have hnum : (∫ u in Ioc 0 t, (G.map NNReal.toReal).real (Ioi u)) =
      ∫ u in Ioc 0 t, G.real {v : ℝ≥0 | u < (v : ℝ)} := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [measureReal_def, Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi,
      measureReal_def]; rfl
  rw [excessCdf_def, hnum, hdenom, Measure.equilibriumExcessLaw_real_Iic G t, hinv_toReal,
    div_eq_inv_mul]

/-- Uniqueness of solutions to the linear constant-coefficient differential equation
$\dot{q}(t) = \lambda - \mu q(t)$ with $\mu \neq 0$ and initial condition $q(0) = q_0$. -/
theorem ode_solution_unique {q : ℝ → ℝ} {lam mu q0 : ℝ} (hmu : mu ≠ 0) (hq0 : q 0 = q0)
    (hode : ∀ t, HasDerivAt q (lam - mu * q t) t) (t : ℝ) :
    q t = q0 * Real.exp (-(mu * t)) + lam / mu * (1 - Real.exp (-(mu * t))) := by
  let f : ℝ → ℝ := fun s ↦ (q s - lam / mu) * Real.exp (mu * s)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have hq_sub := (hode s).sub_const (lam / mu)
    have hexp : HasDerivAt (fun x ↦ Real.exp (mu * x)) (Real.exp (mu * s) * mu) s := by
      simpa using ((hasDerivAt_id s).const_mul mu).exp
    convert hq_sub.mul hexp using 1; field_simp [hmu]; ring
  have hf_const : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  have hft : (q t - lam / mu) * Real.exp (mu * t) = q0 - lam / mu := by
    simpa [f, hq0] using hf_const
  have hexp_inv : Real.exp (mu * t) * Real.exp (-(mu * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hqt : q t - lam / mu = (q0 - lam / mu) * Real.exp (-(mu * t)) := by
    calc q t - lam / mu
        = ((q t - lam / mu) * Real.exp (mu * t)) * Real.exp (-(mu * t)) := by
          rw [mul_assoc, hexp_inv, mul_one]
      _ = (q0 - lam / mu) * Real.exp (-(mu * t)) := by rw [hft]
  linarith

/-! ### Incomplete Gamma Identities and Shifted Integral Counterexample -/

/-- Shifted integral representation of the upper incomplete Gamma function for `0 ≤ x`:
$\Gamma(a, x) = e^{-x} \int_0^\infty (t + x)^{a - 1} e^{-t}\,dt$. -/
theorem upperIncompleteGamma_eq_exp_mul_integral {a x : ℝ} (hx : 0 ≤ x) :
    Real.upperIncompleteGamma a x =
      Real.exp (-x) * ∫ t in Ioi (0 : ℝ), (t + x) ^ (a - 1) * Real.exp (-t) := by
  rw [Real.upperIncompleteGamma_eq_integral hx]
  have hpre : (fun t : ℝ ↦ t + x) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext t; simp
  have hmp := (measurePreserving_add_right volume x).setIntegral_preimage_emb
    (MeasurableEquiv.addRight x).measurableEmbedding
    (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (Ioi x)
  change (∫ t in (fun t : ℝ ↦ t + x) ⁻¹' Ioi x, _) = _ at hmp
  rw [hpre] at hmp; rw [← hmp]
  have hcongr : (∫ t in Ioi (0 : ℝ), (t + x) ^ (a - 1) * Real.exp (-(t + x))) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-x) * ((t + x) ^ (a - 1) * Real.exp (-t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [neg_add_rev, Real.exp_add]; ring
  rw [hcongr, integral_const_mul]

/-- Counterexample showing that replacing the lower integration limit $0$ by $x$ in the shifted
integral formula for $\Gamma(a, x)$ fails at $(a, x) = (1, 1)$. -/
theorem not_upperIncompleteGamma_shift_lower_x :
    Real.upperIncompleteGamma 1 1 ≠
      Real.exp (-1) * ∫ t in Ioi (1 : ℝ), (t + 1) ^ ((1 : ℝ) - 1) * Real.exp (-t) := by
  have hint_eq : (∫ t in Ioi (1 : ℝ), (t + 1) ^ ((1 : ℝ) - 1) * Real.exp (-t)) =
      Real.upperIncompleteGamma 1 1 := by
    rw [Real.upperIncompleteGamma_eq_integral zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; simp
  rw [hint_eq, Real.upperIncompleteGamma_one_one]
  intro h
  have hexp_one : Real.exp (-1) = 1 := by
    have hmul : Real.exp (-1) * 1 = Real.exp (-1) * Real.exp (-1) := by simp at h
    exact (mul_left_cancel₀ (Real.exp_ne_zero (-1)) hmul).symm
  have hneg : (-1 : ℝ) = 0 := Real.exp_injective (hexp_one.trans Real.exp_zero.symm)
  norm_num at hneg

/-- Scaling identity for the lower incomplete Gamma function with `0 < c` and `0 ≤ x`:
$c^{-a} \gamma(a, c x) = \int_0^x t^{a - 1} e^{-c t}\,dt$. -/
theorem scaled_lowerIncompleteGamma_eq_integral {a c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    c ^ (-a) * TauCeti.lowerIncompleteGamma a (c * x) =
      ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-(c * t)) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hc.le hx)]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (a := 0) (b := x) hc.ne'
  simp only [mul_zero, smul_eq_mul] at hsub
  have hcongr : (∫ t in (0 : ℝ)..x, (c * t) ^ (a - 1) * Real.exp (-(c * t))) =
      c ^ (a - 1) * ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-(c * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le hx] at ht; rw [Real.mul_rpow hc.le ht.1.le]; ring
  rw [hcongr] at hsub
  have hc_pow : c ^ (-a) = c ^ (1 - a) * c⁻¹ := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]; ring_nf
  have hc_cancel : c ^ (1 - a) * c ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hc, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  rw [hc_pow, mul_assoc, ← hsub, ← mul_assoc, hc_cancel, one_mul]

/-- Scaling identity for the upper incomplete Gamma function with `0 < c` and `0 ≤ x`:
$c^{-a} \Gamma(a, c x) = \int_x^\infty t^{a - 1} e^{-c t}\,dt$. -/
theorem scaled_upperIncompleteGamma_eq_integral {a c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    c ^ (-a) * Real.upperIncompleteGamma a (c * x) =
      ∫ t in Ioi x, t ^ (a - 1) * Real.exp (-(c * t)) :=
  (Real.integral_Ioi_rpow_mul_exp_neg_mul a hc hx).symm

/-! ### Departure and Overlap Time Algebraic Identities -/

/-- Departure time $D = S + A$ of a customer arriving at time $A$ with service duration $S$. -/
def departureTime (A S : ℝ) : ℝ := S + A

/-- Unfolding lemma for `departureTime`. -/
theorem departureTime_def (A S : ℝ) : departureTime A S = S + A := rfl

/-- Pairwise overlap time $O = (\min(D_1, D_2) - A_2)^+$ between a customer arriving at $A_1$
with service time $S_1$ and a subsequent customer arriving at $A_2$ with service time $S_2$. -/
def overlapTime (A₁ S₁ A₂ S₂ : ℝ) : ℝ :=
  max (min (departureTime A₁ S₁) (departureTime A₂ S₂) - A₂) 0

/-- Unfolding lemma for `overlapTime`. -/
theorem overlapTime_def (A₁ S₁ A₂ S₂ : ℝ) :
    overlapTime A₁ S₁ A₂ S₂ =
      max (min (departureTime A₁ S₁) (departureTime A₂ S₂) - A₂) 0 := rfl

/-- Pairwise overlap time is always nonnegative. -/
theorem overlapTime_nonneg (A₁ S₁ A₂ S₂ : ℝ) : 0 ≤ overlapTime A₁ S₁ A₂ S₂ :=
  le_max_right _ 0

/-- Intermediate departure-time decomposition $O = (D_1 - A_2)^+ \wedge S_2$ for `0 ≤ S₂`. -/
theorem overlapTime_eq_min_posPart_departureTime {A₁ S₁ A₂ S₂ : ℝ} (hS₂ : 0 ≤ S₂) :
    overlapTime A₁ S₁ A₂ S₂ = min (max (departureTime A₁ S₁ - A₂) 0) S₂ := by
  rw [overlapTime_def, departureTime_def A₂ S₂]
  simp only [min_def, max_def]; split_ifs <;> linarith

/-- Intermediate arrival-service decomposition $O = (S_1 + A_1 - A_2)^+ \wedge S_2$ for `0 ≤ S₂`. -/
theorem overlapTime_eq_min_posPart_add_sub {A₁ S₁ A₂ S₂ : ℝ} (hS₂ : 0 ≤ S₂) :
    overlapTime A₁ S₁ A₂ S₂ = min (max (S₁ + A₁ - A₂) 0) S₂ := by
  rw [overlapTime_eq_min_posPart_departureTime hS₂, departureTime_def]

/-- Inter-arrival decomposition $O = (S_1 - (A_2 - A_1))^+ \wedge S_2$ for `0 ≤ S₂`. -/
theorem overlapTime_eq_min_posPart_sub {A₁ S₁ A₂ S₂ : ℝ} (hS₂ : 0 ≤ S₂) :
    overlapTime A₁ S₁ A₂ S₂ = min (max (S₁ - (A₂ - A₁)) 0) S₂ := by
  rw [overlapTime_eq_min_posPart_add_sub hS₂]; ring_nf

/-- Strict threshold characterization of `overlapTime` for `0 ≤ t`:
$t < O \iff t < S_1 - (A_2 - A_1) \land t < S_2$. -/
theorem overlapTime_gt_iff {A₁ S₁ A₂ S₂ t : ℝ} (ht : 0 ≤ t) :
    t < overlapTime A₁ S₁ A₂ S₂ ↔ t < S₁ - (A₂ - A₁) ∧ t < S₂ := by
  rw [overlapTime_def, departureTime_def, departureTime_def, lt_max_iff]
  simp only [not_lt.2 ht, or_false, lt_sub_iff_add_lt, lt_min_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Three-customer overlap time $O_{1,2,3} = (\min(D_1, D_2, D_3) - A_3)^+$. -/
def tripleOverlapTime (A₁ S₁ A₂ S₂ A₃ S₃ : ℝ) : ℝ :=
  max (min (departureTime A₁ S₁) (min (departureTime A₂ S₂) (departureTime A₃ S₃)) - A₃) 0

/-- Unfolding lemma for `tripleOverlapTime`. -/
theorem tripleOverlapTime_def (A₁ S₁ A₂ S₂ A₃ S₃ : ℝ) :
    tripleOverlapTime A₁ S₁ A₂ S₂ A₃ S₃ =
      max (min (departureTime A₁ S₁) (min (departureTime A₂ S₂) (departureTime A₃ S₃)) - A₃) 0 :=
  rfl

/-- Algebraic decomposition of the three-customer overlap time for `0 ≤ S₃`:
$O_{1,2,3} = (S_1 + A_1 - A_3)^+ \wedge (S_2 + A_1 + (A_2 - A_1) - A_3)^+ \wedge S_3$. -/
theorem tripleOverlapTime_eq {A₁ S₁ A₂ S₂ A₃ S₃ : ℝ} (hS₃ : 0 ≤ S₃) :
    tripleOverlapTime A₁ S₁ A₂ S₂ A₃ S₃ =
      min (max (S₁ + A₁ - A₃) 0) (min (max (S₂ + A₁ + (A₂ - A₁) - A₃) 0) S₃) := by
  rw [tripleOverlapTime_def, departureTime_def, departureTime_def, departureTime_def]
  simp only [min_def, max_def]; split_ifs <;> linarith

/-! ### Marked Point-Process Queue and Overlap Count Definitions -/

/-- Mean intensity measure $\Lambda(du, ds) = \lambda(u)\,du \otimes G(ds)$ on
$\mathbb{R} \times \mathbb{R}$ of the marked arrival-service Poisson point process. -/
def arrivalIntensity (lam : ℝ → ℝ) (G : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G

/-- Unfolding lemma for `arrivalIntensity`. -/
theorem arrivalIntensity_def (lam : ℝ → ℝ) (G : Measure ℝ) :
    arrivalIntensity lam G = (volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G := rfl

/-- Number of arrivals $N((0, t] \times \mathbb{R})$ in $(0, t]$ extracted from a marked point
measure `N` on $\mathbb{R} \times \mathbb{R}$. -/
def arrivalCount (N : Measure (ℝ × ℝ)) (t : ℝ) : ℕ :=
  ⌊(N (Ioc 0 t ×ˢ univ)).toNNReal⌋₊

/-- Unfolding lemma for `arrivalCount`. -/
theorem arrivalCount_def (N : Measure (ℝ × ℝ)) (t : ℝ) :
    arrivalCount N t = ⌊(N (Ioc 0 t ×ˢ univ)).toNNReal⌋₊ := rfl

/-- Number of customers arriving during the service period $(t, t + S_{\mathrm{tag}}^+]$ of a
tagged customer arriving at time `t` with service duration `S_tag`. -/
def arrivalsDuringService (N : Measure (ℝ × ℝ)) (t S_tag : ℝ) : ℕ :=
  ⌊(N (Ioc t (t + max S_tag 0) ×ˢ univ)).toNNReal⌋₊

/-- Unfolding lemma for `arrivalsDuringService`. -/
theorem arrivalsDuringService_def (N : Measure (ℝ × ℝ)) (t S_tag : ℝ) :
    arrivalsDuringService N t S_tag = ⌊(N (Ioc t (t + max S_tag 0) ×ˢ univ)).toNNReal⌋₊ := rfl

/-- Number of customers present in the empty-start infinite-server queue at time `t`, counting
points `(A, S)` with `0 < A < t < A + S`. -/
def queueLength (N : Measure (ℝ × ℝ)) (t : ℝ) : ℕ :=
  ⌊(N {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < t ∧ t < p.1 + p.2}).toNNReal⌋₊

/-- Unfolding lemma for `queueLength`. -/
theorem queueLength_def (N : Measure (ℝ × ℝ)) (t : ℝ) :
    queueLength N t = ⌊(N {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < t ∧ t < p.1 + p.2}).toNNReal⌋₊ := rfl

/-- Total number of customers $O(t)$ overlapping with a tagged customer arriving at time `t`
with service time `S_tag`. -/
def overlapCount (N : Measure (ℝ × ℝ)) (t S_tag : ℝ) : ℕ :=
  arrivalsDuringService N t S_tag + queueLength N t

/-- Unfolding lemma for `overlapCount`. -/
theorem overlapCount_def (N : Measure (ℝ × ℝ)) (t S_tag : ℝ) :
    overlapCount N t S_tag = arrivalsDuringService N t S_tag + queueLength N t := rfl

/-- Number of customers arriving during $(t, t + (S_{\mathrm{tag}} - \delta)^+]$ whose own
service duration is at least `δ`. -/
def arrivalsDuringResidual (N : Measure (ℝ × ℝ)) (t δ S_tag : ℝ) : ℕ :=
  ⌊(N (Ioc t (t + max (S_tag - δ) 0) ×ˢ Ici δ)).toNNReal⌋₊

/-- Unfolding lemma for `arrivalsDuringResidual`. -/
theorem arrivalsDuringResidual_def (N : Measure (ℝ × ℝ)) (t δ S_tag : ℝ) :
    arrivalsDuringResidual N t δ S_tag =
      ⌊(N (Ioc t (t + max (S_tag - δ) 0) ×ˢ Ici δ)).toNNReal⌋₊ := rfl

/-- Number of customers in the system at time `t` whose remaining service time $(A + S - t)^+$
is at least `δ`. -/
def residualQueueLength (N : Measure (ℝ × ℝ)) (t δ : ℝ) : ℕ :=
  ⌊(N {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t ∧ δ ≤ max (p.1 + p.2 - t) 0}).toNNReal⌋₊

/-- Unfolding lemma for `residualQueueLength`. -/
theorem residualQueueLength_def (N : Measure (ℝ × ℝ)) (t δ : ℝ) :
    residualQueueLength N t δ =
      ⌊(N {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t ∧ δ ≤ max (p.1 + p.2 - t) 0}).toNNReal⌋₊ := rfl

/-- Residual overlap count $O(t, \delta)$: number of customers overlapping for at least `δ` time
units with a tagged customer arriving at time `t` with service duration `S_tag`. -/
def residualOverlapCount (N : Measure (ℝ × ℝ)) (t δ S_tag : ℝ) : ℕ :=
  arrivalsDuringResidual N t δ S_tag + if δ ≤ S_tag then residualQueueLength N t δ else 0

/-- Unfolding lemma for `residualOverlapCount`. -/
theorem residualOverlapCount_def (N : Measure (ℝ × ℝ)) (t δ S_tag : ℝ) :
    residualOverlapCount N t δ S_tag =
      arrivalsDuringResidual N t δ S_tag + if δ ≤ S_tag then residualQueueLength N t δ else 0 := rfl

end Papers.arxiv_2104_14437

end
