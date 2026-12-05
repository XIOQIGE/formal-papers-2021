module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2102_13083.AdditiveBalancedLoss
public import Papers.arxiv_2102_13083.CompositeBalancedLoss
public import Papers.arxiv_2102_13083.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2102_13083.LossExamples
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Uniform Distribution on a Ball and Ball-Mixture Illustrations

This module formalizes Sections 2.3.3 and 3.2.2 of Hobbad, Marchand, and Ouassou
(`arXiv:2102.13083`), verifying spherical location density membership, Beta radial/squared-norm
laws, closed-form cutoffs for $\rho(t) = \log(1 + t)$ (`d = 4`) and $\ell(t) = t^q$, robustness
under unknown radius $m \ge \underline{m}$, and random mixtures $M \ge \underline{m}$ a.s.

## Main declarations

- `Papers.arxiv_2102_13083.uniformBallDensity`,
  `Papers.arxiv_2102_13083.sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_uniformBallDensity`.
- `Papers.arxiv_2102_13083.additiveCutoff₄_uniformBall_four_log_one_add`,
  `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_uniformBall_four_log_one_add`,
  `isMinimaxDetEstimator_baranchik_additiveBalanced_uniformBall_four_log_one_add`,
  `Papers.arxiv_2102_13083.compositeCutoffLq_uniformBall`.
- `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_uniformBall_of_ge`,
  `Papers.arxiv_2102_13083.weaklyDominatesUnder_compositeBalancedRisk_uniformBall_of_ge`,
  `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_uniformBall_witness`,
  `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_uniformBall_mixture`,
  `Papers.arxiv_2102_13083.weaklyDominatesUnder_compositeBalancedRisk_uniformBall_mixture`.

## Source correspondence

- `manuscrit.tex`: Section 2.3.3 (lines 349–359),
  Section 3.2.2 (lines 466–472).

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

section UniformBallModel

/-- Radial density profile (``) of the uniform distribution on the ball
$B_{m,\theta} \subset \mathbb{R}^d$ of radius `m > 0`:
$f(t) = \frac{\Gamma(d/2 + 1)}{m^d \pi^{d/2}} \mathbb{I}_{[0, m^2)}(t)$. -/
def uniformBallDensity (d : ℕ) (m t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < m ^ 2 then
    Real.Gamma ((d : ℝ) / 2 + 1) / (m ^ d * Real.pi ^ ((d : ℝ) / 2))
  else 0

lemma uniformBallDensity_def (d : ℕ) (m t : ℝ) :
    uniformBallDensity d m t = if 0 ≤ t ∧ t < m ^ 2 then
      Real.Gamma ((d : ℝ) / 2 + 1) / (m ^ d * Real.pi ^ ((d : ℝ) / 2))
    else 0 := rfl

lemma measurable_uniformBallDensity (d : ℕ) (m : ℝ) : Measurable (uniformBallDensity d m) := by
  unfold uniformBallDensity
  exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const measurable_const

theorem uniformBallDensity_nonneg (d : ℕ) {m : ℝ} (hm : 0 < m) (t : ℝ) :
    0 ≤ uniformBallDensity d m t := by
  rw [uniformBallDensity_def]
  split_ifs
  · have hΓ := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
    positivity
  · exact le_rfl

theorem antitoneOn_uniformBallDensity (d : ℕ) {m : ℝ} (hm : 0 < m) :
    AntitoneOn (uniformBallDensity d m) (Set.Ici 0) := by
  have hΓ := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
  have hc : 0 ≤ Real.Gamma ((d : ℝ) / 2 + 1) / (m ^ d * Real.pi ^ ((d : ℝ) / 2)) := by positivity
  intro t₁ ht₁ t₂ _ht₂ hle
  rw [uniformBallDensity_def, uniformBallDensity_def]
  by_cases h1 : 0 ≤ t₁ ∧ t₁ < m ^ 2 <;> by_cases h2 : 0 ≤ t₂ ∧ t₂ < m ^ 2
  · simp [h1, h2]
  · simp [h1, h2, hc]
  · exact absurd ⟨ht₁, lt_of_le_of_lt hle h2.2⟩ h1
  · simp [h1, h2]

/-- Exact identification of `sphericalLocationMeasure (uniformBallDensity (finrank ℝ E) m) θ`
with `TauCeti.Probability.uniformBallMeasure θ m` (`m > 0`). -/
theorem sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {m : ℝ} (hm : 0 < m) (θ : E) :
    sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) θ =
      TauCeti.Probability.uniformBallMeasure θ m := by
  classical
  set d := Module.finrank ℝ E
  have hvol_eq : (volume : Measure E) (ball θ m) =
      ENNReal.ofReal (m ^ d * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rw [InnerProductSpace.volume_ball θ m, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ _),
      ← Real.rpow_mul Real.pi_pos.le, show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
      ← ENNReal.ofReal_pow hm.le,
      ← ENNReal.ofReal_mul (pow_nonneg hm.le d)]
    congr 1; ring
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hc_pos : 0 < m ^ d * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  rw [sphericalLocationMeasure_def, TauCeti.Probability.uniformBallMeasure_eq_withDensity hm.ne']
  congr 1; ext x
  by_cases hx : x ∈ ball θ m
  · have hlt : ‖x - θ‖ ^ 2 < m ^ 2 := by
      have hx' : ‖x - θ‖ < m := by simpa [dist_eq_norm] using mem_ball.mp hx
      exact pow_lt_pow_left₀ hx' (norm_nonneg _) two_ne_zero
    rw [uniformBallDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨sq_nonneg _, hlt⟩ h),
      pdf.uniformPDF_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      hvol_eq, ← ENNReal.ofReal_inv_of_pos hc_pos, inv_div]
  · have hge : m ≤ ‖x - θ‖ := by simpa [mem_ball, dist_eq_norm] using hx
    have hnot : ¬ (0 ≤ ‖x - θ‖ ^ 2 ∧ ‖x - θ‖ ^ 2 < m ^ 2) := fun h ↦
      (pow_le_pow_left₀ hm.le hge 2).not_gt h.2
    rw [uniformBallDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ENNReal.ofReal_zero,
      pdf.uniformPDF_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]

theorem isSphericalLocationDensity_uniformBallDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {m : ℝ} (hm : 0 < m) :
    IsSphericalLocationDensity (uniformBallDensity (Module.finrank ℝ E) m) E :=
  ⟨measurable_uniformBallDensity _ m, fun t _ ↦ uniformBallDensity_nonneg _ hm t, by
    rw [sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure hm (0 : E)]
    exact TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hm.le⟩

/-- Under `uniformBallDensity d m`, `(‖x - θ‖ ^ 2) / m ^ 2` has law `Beta(d / 2, 1)`. -/
theorem map_sq_norm_sub_div_uniformBallDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {m : ℝ} (hm : 0 < m) (θ : E) :
    (sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) θ).map
        (fun x : E ↦ ‖x - θ‖ ^ 2 / m ^ 2) =
      betaMeasure ((Module.finrank ℝ E : ℝ) / 2) 1 := by
  rw [sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure hm θ]
  have heq : (fun x : E ↦ ‖x - θ‖ ^ 2 / m ^ 2) = fun x : E ↦ (‖x - θ‖ / m) ^ 2 := by
    ext x; ring
  rw [heq]
  exact TauCeti.Probability.map_sq_norm_sub_div_uniformBallMeasure θ hm

theorem integrable_sq_norm_uniformBallDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {m : ℝ} (hm : 0 < m) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) (0 : E)) := by
  rw [sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure hm (0 : E)]
  refine (integrable_const (m ^ 2)).mono' (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) m] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) 2

theorem integrable_rpow_sq_norm_uniformBallDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {m p : ℝ} (hm : 0 < m) (hp : 0 < (Module.finrank ℝ E : ℝ) / 2 + p) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ p)
      (sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) (0 : E)) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 :=
    half_pos (Nat.cast_pos.mpr Module.finrank_pos)
  have hbeta_int : Integrable (fun u : ℝ ↦ m ^ (2 * p) * (u ^ p * (1 - u) ^ (0 : ℝ)))
      (betaMeasure ((Module.finrank ℝ E : ℝ) / 2) 1) :=
    ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hd_pos zero_lt_one).mpr
      ⟨hp, by norm_num⟩).const_mul _
  have hmap := map_sq_norm_sub_div_uniformBallDensity hm (0 : E)
  rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)] at hbeta_int
  refine hbeta_int.congr ?_
  filter_upwards [ae_ne_zero_sphericalLocationMeasure _ (0 : E)] with x hx
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  simp only [Function.comp_apply, sub_zero, Real.rpow_zero, mul_one]
  rw [Real.div_rpow hx_pos.le (sq_nonneg m),
    ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le,
    show (2 : ℝ) * p = p * ↑(2 : ℕ) by push_cast; ring]
  field_simp [(Real.rpow_pos_of_pos hm _).ne']

theorem integral_rpow_sq_norm_uniformBallDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {m p : ℝ} (hm : 0 < m) (hp : 0 < (Module.finrank ℝ E : ℝ) / 2 + p) :
    (∫ x : E, (‖x‖ ^ 2) ^ p
        ∂sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) (0 : E)) =
      m ^ (2 * p) * ((Module.finrank ℝ E : ℝ) / 2) / ((Module.finrank ℝ E : ℝ) / 2 + p) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 :=
    half_pos (Nat.cast_pos.mpr Module.finrank_pos)
  have hbeta := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
    (α := (Module.finrank ℝ E : ℝ) / 2) (β := 1) (q := p) (s := 0)
    hd_pos zero_lt_one hp (by norm_num)
  have hmap := map_sq_norm_sub_div_uniformBallDensity hm (0 : E)
  have hLHS : (∫ u : ℝ, u ^ p * (1 - u) ^ (0 : ℝ)
        ∂betaMeasure ((Module.finrank ℝ E : ℝ) / 2) 1) =
      m ^ (-(2 * p)) * ∫ x : E, (‖x‖ ^ 2) ^ p
        ∂sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) (0 : E) := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure _ (0 : E)] with x hx
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    simp only [sub_zero, Real.rpow_zero, mul_one]
    rw [Real.div_rpow hx_pos.le (sq_nonneg m),
      ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le, Real.rpow_neg hm.le,
      show (2 : ℝ) * p = ↑(2 : ℕ) * p by push_cast; ring]
    field_simp [(Real.rpow_pos_of_pos hm _).ne']
  have hbeta_ratio : beta ((Module.finrank ℝ E : ℝ) / 2 + p) (1 + 0) /
      beta ((Module.finrank ℝ E : ℝ) / 2) 1 =
      ((Module.finrank ℝ E : ℝ) / 2) / ((Module.finrank ℝ E : ℝ) / 2 + p) := by
    rw [add_zero, ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one, mul_one, mul_one,
      Real.Gamma_add_one hp.ne', Real.Gamma_add_one hd_pos.ne']
    have hG1 : Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + p) ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
    have hG2 : Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
    rw [div_mul_cancel_right₀ hG1 _, div_mul_cancel_right₀ hG2 _, inv_div_inv]
  rw [hLHS, hbeta_ratio] at hbeta
  have hmul := congrArg (m ^ (2 * p) * ·) hbeta
  rw [← mul_assoc, Real.rpow_neg hm.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm _).ne',
    one_mul] at hmul
  simpa only [mul_div_assoc] using hmul

/-- **Section 2.3.3 closed-form cutoff (`manuscrit.tex` line 357)**: for `dim_ℝ E = 4`,
`X ~ U(B_{m,θ})` (`m > 0`), and $\rho(t) = \log(1 + t)$,
$$a_0 = \frac{\{m^2 - \log(1 + m^2)\}^2}
{\{\omega m^4 / 2 + (1 - \omega)(m^2 - \log(1 + m^2))\} \log(1 + m^2)}.$$ -/
theorem additiveCutoff₄_uniformBall_four_log_one_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hd : Module.finrank ℝ E = 4) (ω : ℝ) {m : ℝ} (hm : 0 < m) :
    additiveCutoff₄ ω (uniformBallDensity 4 m) (fun t : ℝ ↦ Real.log (1 + t)) E =
      (m ^ 2 - Real.log (1 + m ^ 2)) ^ 2 /
        ((ω * m ^ 4 / 2 + (1 - ω) * (m ^ 2 - Real.log (1 + m ^ 2))) *
          Real.log (1 + m ^ 2)) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  set c : ℝ := 2 / (m ^ 4 * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  have hdens_val : ∀ w ∈ Set.Ioo (0 : ℝ) (m ^ 2), uniformBallDensity 4 m w = c := fun w hw ↦ by
    rw [uniformBallDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hw.1.le, hw.2⟩ h)]
    have hΓ3 : Real.Gamma ((4 : ℕ) / 2 + 1 : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
      norm_num [Nat.factorial]
    have hpi2 : Real.pi ^ (((4 : ℕ) : ℝ) / 2) = Real.pi ^ 2 := by
      rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
    rw [hΓ3, hpi2]
  have hlog_deriv : ∀ w > 0, deriv (fun t : ℝ ↦ Real.log (1 + t)) w = (1 + w)⁻¹ := fun w hw ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 w := (hasDerivAt_id w).const_add 1
    simpa using (hd1.log (by linarith)).deriv
  have hI1_eval : additiveMomentIntegral (uniformBallDensity 4 m) (fun t : ℝ ↦ Real.log (1 + t))
      (4 / 2 - 1) = c * Real.log (1 + m ^ 2) := by
    rw [additiveMomentIntegral_def]
    have hsplit : (∫ w in Set.Ioi (0 : ℝ),
        w ^ ((4 / 2 - 1 : ℝ) - 1) * (Set.Ioi (0 : ℝ)).indicator
          (deriv (fun t : ℝ ↦ Real.log (1 + t))) w * uniformBallDensity 4 m w) =
        ∫ w in Set.Ioo (0 : ℝ) (m ^ 2), c * (1 + w)⁻¹ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw0 : 0 < w
      · by_cases hwm : w < m ^ 2
        · have hw_exp : w ^ ((4 / 2 - 1 : ℝ) - 1) = 1 := by
            rw [show (4 / 2 - 1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]
          rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hw0,
            Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) (m ^ 2)) ⟨hw0, hwm⟩,
            Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hw0,
            hlog_deriv w hw0, hdens_val w ⟨hw0, hwm⟩, hw_exp]
          ring
        · have hnot : ¬ (0 ≤ w ∧ w < m ^ 2) := fun h ↦ hwm h.2
          rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hw0,
            Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) (m ^ 2)) (fun h ↦ hwm h.2),
            uniformBallDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hw0,
          Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) (m ^ 2)) (fun h ↦ hw0 h.1)]
    rw [hsplit, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hm2.le]
    have hFTC : ∫ w in (0 : ℝ)..m ^ 2, (1 + w)⁻¹ = Real.log (1 + m ^ 2) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w ↦ Real.log (1 + w))
        (f' := fun w ↦ (1 + w)⁻¹)
        (fun w hw ↦ by
          have hw0 : 0 ≤ w := (uIcc_of_le hm2.le ▸ hw).1
          have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 w := (hasDerivAt_id w).const_add 1
          exact (hd1.log (by linarith)).congr_deriv (one_div _))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hm2.le]
          exact ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ by linarith [hw.1]))
      simpa using h
    rw [hFTC]
  have hI2_eval : additiveMomentIntegral (uniformBallDensity 4 m) (fun t : ℝ ↦ Real.log (1 + t))
      (4 / 2) = c * (m ^ 2 - Real.log (1 + m ^ 2)) := by
    rw [additiveMomentIntegral_def]
    have hsplit : (∫ w in Set.Ioi (0 : ℝ),
        w ^ ((4 / 2 : ℝ) - 1) * (Set.Ioi (0 : ℝ)).indicator
          (deriv (fun t : ℝ ↦ Real.log (1 + t))) w * uniformBallDensity 4 m w) =
        ∫ w in Set.Ioo (0 : ℝ) (m ^ 2), c * (1 - (1 + w)⁻¹) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw0 : 0 < w
      · by_cases hwm : w < m ^ 2
        · have hw_exp : w ^ ((4 / 2 : ℝ) - 1) = w := by
            rw [show (4 / 2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
          rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hw0,
            Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) (m ^ 2)) ⟨hw0, hwm⟩,
            Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hw0,
            hlog_deriv w hw0, hdens_val w ⟨hw0, hwm⟩, hw_exp]
          have h1w : (1 + w : ℝ) ≠ 0 := by linarith
          field_simp [h1w]; ring
        · have hnot : ¬ (0 ≤ w ∧ w < m ^ 2) := fun h ↦ hwm h.2
          rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hw0,
            Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) (m ^ 2)) (fun h ↦ hwm h.2),
            uniformBallDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hw0,
          Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) (m ^ 2)) (fun h ↦ hw0 h.1)]
    rw [hsplit, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hm2.le]
    have hFTC : ∫ w in (0 : ℝ)..m ^ 2, (1 - (1 + w)⁻¹) = m ^ 2 - Real.log (1 + m ^ 2) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun w ↦ w - Real.log (1 + w)) (f' := fun w ↦ 1 - (1 + w)⁻¹)
        (fun w hw ↦ by
          have hw0 : 0 ≤ w := (uIcc_of_le hm2.le ▸ hw).1
          have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 w := (hasDerivAt_id w).const_add 1
          exact (hasDerivAt_id w).sub ((hd1.log (by linarith)).congr_deriv (one_div _)))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hm2.le]
          exact continuousOn_const.sub (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ by
            linarith [hw.1])))
      simpa using h
    rw [hFTC]
  rw [additiveCutoff₄_def, hd]
  dsimp only
  rw [show ((4 : ℕ) : ℝ) / 2 - 1 = (4 / 2 - 1 : ℝ) by norm_num,
    show ((4 : ℕ) : ℝ) / 2 = (4 / 2 : ℝ) by norm_num, hI2_eval, hI1_eval]
  have hΓ2 : Real.Gamma (4 / 2 : ℝ) = 1 := by
    rw [show (4 / 2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
    norm_num [Nat.factorial]
  have hpi2 : Real.pi ^ (4 / 2 : ℝ) = Real.pi ^ 2 := by
    rw [show (4 / 2 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two]
  rw [hΓ2, hpi2]
  have hpi_eq : (1 / Real.pi ^ 2 : ℝ) = c * (m ^ 4 / 2) := by
    dsimp [c]; field_simp [Real.pi_pos.ne', hm.ne']
  rw [hpi_eq]
  have hid : (2 * (((4 : ℕ) - 2) / (4 : ℕ) : ℝ) * (c * (m ^ 2 - Real.log (1 + m ^ 2))) ^ 2) /
      ((ω * (c * (m ^ 4 / 2)) + (1 - ω) * (c * (m ^ 2 - Real.log (1 + m ^ 2)))) *
        (c * Real.log (1 + m ^ 2))) =
      c ^ 2 * (m ^ 2 - Real.log (1 + m ^ 2)) ^ 2 /
        (c ^ 2 * ((ω * m ^ 4 / 2 + (1 - ω) * (m ^ 2 - Real.log (1 + m ^ 2))) *
          Real.log (1 + m ^ 2))) := by norm_num; ring
  rw [hid, mul_div_mul_left _ _ (pow_ne_zero 2 hc_pos.ne')]

private lemma uniformBall_four_log_one_add_setup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 4) {m : ℝ} (hm : 0 < m) :
    IsSphericalLocationDensity (uniformBallDensity 4 m) E ∧
      Integrable (fun x : E ↦ ‖x‖ ^ 2)
        (sphericalLocationMeasure (uniformBallDensity 4 m) (0 : E)) ∧
      Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
        (sphericalLocationMeasure (uniformBallDensity 4 m) (0 : E)) ∧
      derivWithin (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) 0 = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hf : IsSphericalLocationDensity (uniformBallDensity 4 m) E := by
    rw [← hd]; exact isSphericalLocationDensity_uniformBallDensity (E := E) hm
  have hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (uniformBallDensity 4 m) (0 : E)) := by
    rw [← hd]; exact integrable_sq_norm_uniformBallDensity (E := E) hm
  have hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (uniformBallDensity 4 m) (0 : E)) := by
    rw [← hd]
    simpa only [Real.rpow_neg_one] using
      integrable_rpow_sq_norm_uniformBallDensity (E := E) (p := -1) hm (by rw [hd]; norm_num)
  have hρ1 : derivWithin (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) 0 = 1 := by
    have hd0 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    exact hd0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  exact ⟨hf, hnorm_sq, hinv0, hρ1⟩

/-- **Section 2.3.3 dominance (`manuscrit.tex` lines 351–357)**: for `dim_ℝ E = 4`, `ω ∈ [0, 1)`,
`X ~ U(B_{m, θ})` (`m > 0`), Baranchik weight `s`, and $\rho(t) = \log(1 + t)$,
`baranchikEstimator ω a s` strictly dominates `id` whenever
$0 < a < \frac{(m^2 - \log(1 + m^2))^2}{(\omega m^4 / 2 + (1 - \omega)(m^2 - \log(1 + m^2)))
\log(1 + m^2)}$. -/
theorem dominatesUnder_additiveBalancedRisk_uniformBall_four_log_one_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : Module.finrank ℝ E = 4) {ω m : ℝ} {s : ℝ → ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hm : 0 < m) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < (m ^ 2 - Real.log (1 + m ^ 2)) ^ 2 /
      ((ω * m ^ 4 / 2 + (1 - ω) * (m ^ 2 - Real.log (1 + m ^ 2))) * Real.log (1 + m ^ 2))) :
    DominatesUnder
      (additiveBalancedRisk ω (fun t : ℝ ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := E) (uniformBallDensity 4 m)))
      (baranchikEstimator ω a s) id := by
  obtain ⟨hf, hnorm_sq, hinv0, hρ1⟩ := uniformBall_four_log_one_add_setup (E := E) hd hm
  rw [← additiveCutoff₄_uniformBall_four_log_one_add (E := E) hd ω hm] at ha_lt
  exact dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₄ (by omega) hω hf hnorm_sq
    hinv0 isAdditiveLossFn_log_one_add hρ1 hs ha_pos ha_lt

/-- **Section 2.3.3 minimaxity (`manuscrit.tex` lines 351–357)**: for `dim_ℝ E = 4`, `ω ∈ [0, 1)`,
`X ~ U(B_{m, θ})` (`m > 0`), Baranchik weight `s`, and $\rho(t) = \log(1 + t)$,
`baranchikEstimator ω a s` is minimax among `AdditiveBalancedIntegrable` estimators whenever
$0 < a \le \frac{(m^2 - \log(1 + m^2))^2}{(\omega m^4 / 2 + (1 - \omega)(m^2 - \log(1 + m^2)))
\log(1 + m^2)}$. -/
theorem isMinimaxDetEstimator_baranchik_additiveBalanced_uniformBall_four_log_one_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : Module.finrank ℝ E = 4) {ω m : ℝ} {s : ℝ → ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hm : 0 < m) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ (m ^ 2 - Real.log (1 + m ^ 2)) ^ 2 /
      ((ω * m ^ 4 / 2 + (1 - ω) * (m ^ 2 - Real.log (1 + m ^ 2))) * Real.log (1 + m ^ 2))) :
    IsMinimaxDetEstimator
      (additiveBalancedRisk ω (fun t : ℝ ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := E) (uniformBallDensity 4 m)))
      (AdditiveBalancedIntegrable ω (fun t : ℝ ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure (E := E) (uniformBallDensity 4 m)))
      (baranchikEstimator ω a s) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨hf, hnorm_sq, hinv0, hρ1⟩ := uniformBall_four_log_one_add_setup (E := E) hd hm
  have hρ := isAdditiveLossFn_log_one_add
  rw [← additiveCutoff₄_uniformBall_four_log_one_add (E := E) hd ω hm,
    ← additiveCutoff₂_eq_additiveCutoff₄ ω hf hρ hρ1,
    ← additiveCutoff₁_eq_additiveCutoff₂ ω hf hρ hinv0] at ha_le
  exact isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitone (by omega) hω hf
    (antitoneOn_uniformBallDensity 4 hm) hnorm_sq hinv0 hρ hs ha_pos ha_le

/-- **Section 3.2.2 closed-form $L^{q/2}$ cutoff (`manuscrit.tex` line 470)**:
for `X ~ U(B_{m, θ})` (`m > 0`) in dimension `d ≥ 4` and $\ell(t) = t^q$ ($q > 0$),
$$a_0(m) = \frac{2(d - 2) m^2}{d} \frac{2q + d - 4}{2q + d - 2}.$$ -/
theorem compositeCutoffLq_uniformBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E)
    {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) m) E q =
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) * m ^ 2 *
        ((2 * q + (Module.finrank ℝ E : ℝ) - 4) / (2 * q + (Module.finrank ℝ E : ℝ) - 2)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hd4 : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have h1 : 0 < (Module.finrank ℝ E : ℝ) / 2 + (q - 1) := by linarith
  have h2 : 0 < (Module.finrank ℝ E : ℝ) / 2 + (q - 2) := by linarith
  have hI1 := integral_rpow_sq_norm_uniformBallDensity (E := E) hm h1
  have hI2 := integral_rpow_sq_norm_uniformBallDensity (E := E) hm h2
  rw [compositeCutoffLq_def, hI1, hI2]
  have hpow : m ^ (2 * (q - 1)) = m ^ 2 * m ^ (2 * (q - 2)) := by
    rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm]
    congr 1; ring
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have hden1 : 2 * q + (Module.finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
  have hden2 : 2 * q + (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hmr : m ^ (2 * (q - 2)) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  rw [hpow, show (Module.finrank ℝ E : ℝ) / 2 + (q - 1) =
      (2 * q + (Module.finrank ℝ E : ℝ) - 2) / 2 by ring,
    show (Module.finrank ℝ E : ℝ) / 2 + (q - 2) =
      (2 * q + (Module.finrank ℝ E : ℝ) - 4) / 2 by ring]
  field_simp [hd_pos.ne', hden1, hden2, hmr]

private lemma uniformBall_ge_cutoff_setup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {q₀ mUnder m : ℝ} (hq₀ : 0 < q₀) (hmUnder : 0 < mUnder)
    (hm : mUnder ≤ m) :
    IsSphericalLocationDensity (uniformBallDensity (Module.finrank ℝ E) m) E ∧
      Integrable (fun x : E ↦ ‖x‖ ^ 2)
        (sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) (0 : E)) ∧
      Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
        (sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) (0 : E)) ∧
      compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) mUnder) E q₀ ≤
        compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) m) E q₀ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hm_pos : 0 < m := lt_of_lt_of_le hmUnder hm
  have hf := isSphericalLocationDensity_uniformBallDensity (E := E) hm_pos
  have hnorm_sq := integrable_sq_norm_uniformBallDensity (E := E) hm_pos
  have hd4 : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (uniformBallDensity (Module.finrank ℝ E) m) (0 : E)) := by
    simpa only [Real.rpow_neg_one] using
      integrable_rpow_sq_norm_uniformBallDensity (E := E) (p := -1) hm_pos (by linarith)
  have hcut_le : compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) mUnder) E q₀ ≤
      compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) m) E q₀ := by
    rw [compositeCutoffLq_uniformBall hd hmUnder hq₀, compositeCutoffLq_uniformBall hd hm_pos hq₀]
    have hcoeff_nn : 0 ≤ 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) := by
      have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 2 := by linarith
      positivity
    have hratio_nn : 0 ≤ (2 * q₀ + (Module.finrank ℝ E : ℝ) - 4) /
        (2 * q₀ + (Module.finrank ℝ E : ℝ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    gcongr
  exact ⟨hf, hnorm_sq, hinv0, hcut_le⟩

/-- **Unknown-radius robustness (Section 3.2.2 line 471)**: if $m \ge \underline{m} > 0$, then a
Baranchik estimator with $0 < a < a_0(\underline{m})$ (for $\ell(t) = t^{q_0}$, $0 < q_0 \le 1$)
simultaneously dominates $\delta_0(X) = X$ under every model $U(B_{m, \theta})$ ($m \ge
\underline{m}$)
and across all power losses $t^q$ with $q \in [q_0, 1]$. -/
theorem dominatesUnder_compositeBalancedRisk_uniformBall_of_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ mUnder m : ℝ} {s : ℝ → ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hmUnder : 0 < mUnder)
    (hm : mUnder ≤ m) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) mUnder) E q₀) :
    ∀ q ∈ Set.Icc q₀ 1,
      DominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := E) (uniformBallDensity (Module.finrank ℝ E) m)))
        (baranchikEstimator ω a s) id := by
  obtain ⟨hf, hnorm_sq, hinv0, hcut_le⟩ := uniformBall_ge_cutoff_setup (E := E) hd hq₀ hmUnder hm
  exact simultaneous_dominatesUnder_compositeBalancedRisk_rpow hd hω hq₀ hq₀1 hf hnorm_sq
    hinv0 hs ha_pos (lt_of_lt_of_le ha_lt hcut_le)

/-- **Boundary unknown-radius robustness (Section 3.2.2 lines 470–471)**: if
$m \ge \underline{m} > 0$, then a Baranchik estimator with $0 < a \le a_0(\underline{m})$
(for $\ell(t) = t^{q_0}$, $0 < q_0 \le 1$) simultaneously weakly dominates $\delta_0(X) = X$
under every model $U(B_{m, \theta})$ ($m \ge \underline{m}$) and across all power losses
$t^q$ with $q \in [q_0, 1]$. -/
theorem weaklyDominatesUnder_compositeBalancedRisk_uniformBall_of_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ mUnder m : ℝ} {s : ℝ → ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hmUnder : 0 < mUnder)
    (hm : mUnder ≤ m) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) mUnder) E q₀) :
    ∀ q ∈ Set.Icc q₀ 1,
      WeaklyDominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := E) (uniformBallDensity (Module.finrank ℝ E) m)))
        (baranchikEstimator ω a s) id := by
  obtain ⟨hf, hnorm_sq, hinv0, hcut_le⟩ := uniformBall_ge_cutoff_setup (E := E) hd hq₀ hmUnder hm
  exact simultaneous_weaklyDominatesUnder_compositeBalancedRisk_rpow hd hω hq₀ hq₀1 hf hnorm_sq
    hinv0 hs ha_pos (le_trans ha_le hcut_le)

/-- Unconditional joint-hypothesis witness instantiating
`dominatesUnder_compositeBalancedRisk_uniformBall_of_ge` on `EuclideanSpace ℝ (Fin 4)` with
`ω = 1 / 2`, `q₀ = 1 / 2`, `mUnder = 1`, `m = 2`, `s = fun _ ↦ 1`, and `a = 1 / 4 < 1 / 3`. -/
theorem dominatesUnder_compositeBalancedRisk_uniformBall_witness :
    ∀ q ∈ Set.Icc (1 / 2 : ℝ) 1,
      DominatesUnder
        (compositeBalancedRisk (1 / 2 : ℝ) (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 4)) (uniformBallDensity 4 2)))
        (baranchikEstimator (1 / 2 : ℝ) (1 / 4 : ℝ) (fun _ : ℝ ↦ (1 : ℝ))) id := by
  have hd : 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin]
  have hω : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hq₀1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmUnder : (0 : ℝ) < 1 := zero_lt_one
  have hm : (1 : ℝ) ≤ 2 := by norm_num
  have hs : IsBaranchikWeight (fun _ : ℝ ↦ (1 : ℝ)) := isBaranchikWeight_const_one
  have ha_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have ha_lt : (1 / 4 : ℝ) < compositeCutoffLq
      (uniformBallDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) 1)
      (EuclideanSpace ℝ (Fin 4)) (1 / 2) := by
    rw [compositeCutoffLq_uniformBall hd hmUnder hq₀, finrank_euclideanSpace_fin]
    norm_num
  have hdom := dominatesUnder_compositeBalancedRisk_uniformBall_of_ge
    (E := EuclideanSpace ℝ (Fin 4)) hd hω hq₀ hq₀1 hmUnder hm hs ha_pos ha_lt
  simpa only [finrank_euclideanSpace_fin] using hdom

/-- Mixture of uniform-on-ball densities over a random radius distribution `M` carried on
`[\underline{m}, \infty)` (`\underline{m} > 0`):
$$f(t) = \int_{[\underline{m}, \infty)} \frac{\Gamma(d/2 + 1)}{m^d \pi^{d/2}}
\mathbb{I}_{[0, m^2)}(t)\, dM(m).$$ -/
def uniformBallMixtureDensity (d : ℕ) (M : Measure ℝ) (mUnder t : ℝ) : ℝ :=
  ∫ m in Set.Ici mUnder, uniformBallDensity d m t ∂M

lemma uniformBallMixtureDensity_def (d : ℕ) (M : Measure ℝ) (mUnder t : ℝ) :
    uniformBallMixtureDensity d M mUnder t =
      ∫ m in Set.Ici mUnder, uniformBallDensity d m t ∂M := rfl

lemma measurable_uniformBallMixtureDensity (d : ℕ) (M : Measure ℝ) [SFinite M] (mUnder : ℝ) :
    Measurable (uniformBallMixtureDensity d M mUnder) := by
  unfold uniformBallMixtureDensity
  have hjoint : StronglyMeasurable (Function.uncurry fun t m : ℝ ↦ uniformBallDensity d m t) := by
    have hm : Measurable (Function.uncurry fun t m : ℝ ↦ uniformBallDensity d m t) := by
      unfold Function.uncurry uniformBallDensity
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact (measurableSet_Ici.preimage measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.pow_const 2))
    exact hm.stronglyMeasurable
  exact (hjoint.integral_prod_right).measurable

theorem uniformBallMixtureDensity_nonneg (d : ℕ) (M : Measure ℝ) {mUnder : ℝ} (hmUnder : 0 < mUnder)
    (t : ℝ) : 0 ≤ uniformBallMixtureDensity d M mUnder t := by
  rw [uniformBallMixtureDensity_def]
  refine setIntegral_nonneg measurableSet_Ici fun m hm ↦ ?_
  exact uniformBallDensity_nonneg d (lt_of_lt_of_le hmUnder hm) t

theorem isSphericalLocationDensity_uniformBallMixtureDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {M : Measure ℝ} [IsProbabilityMeasure M] {mUnder : ℝ} (hmUnder : 0 < mUnder)
    (hM : M (Set.Ici mUnder)ᶜ = 0) :
    IsSphericalLocationDensity (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder) E ∧
      sphericalLocationMeasure (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder) (0 : E) =
        M.bind (fun m ↦ TauCeti.Probability.uniformBallMeasure (0 : E) m) := by
  set d := Module.finrank ℝ E
  have hmeas_joint : Measurable (Function.uncurry fun (m : ℝ) (x : E) ↦
      ENNReal.ofReal (uniformBallDensity d m (‖x‖ ^ 2))) := by
    have h1 : Measurable (Function.uncurry fun (m : ℝ) (x : E) ↦
        uniformBallDensity d m (‖x‖ ^ 2)) := by
      unfold Function.uncurry uniformBallDensity
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact (measurableSet_Ici.preimage (by fun_prop : Measurable fun p : ℝ × E ↦ ‖p.2‖ ^ 2)).inter
        (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × E ↦ ‖p.2‖ ^ 2)
          (by fun_prop : Measurable fun p : ℝ × E ↦ p.1 ^ 2))
    exact h1.ennreal_ofReal
  have hint_m : ∀ t : ℝ, IntegrableOn (fun m : ℝ ↦ uniformBallDensity d m t) (Set.Ici mUnder) M :=
  by
    intro t
    have hm_t : Measurable (fun m : ℝ ↦ uniformBallDensity d m t) := by
      unfold uniformBallDensity
      have hpow2 : Measurable (fun m : ℝ ↦ m ^ 2) := by fun_prop
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact ((measurableSet_Ici (a := (0 : ℝ))).preimage measurable_const).inter
        (measurableSet_lt measurable_const hpow2)
    refine (integrableOn_const (C := Real.Gamma ((d : ℝ) / 2 + 1) /
      (mUnder ^ d * Real.pi ^ ((d : ℝ) / 2))) (hs := measure_ne_top M _)).mono'
      hm_t.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with m hm
    have hm_le : mUnder ≤ m := hm
    have hm_pos : 0 < m := lt_of_lt_of_le hmUnder hm_le
    rw [Real.norm_of_nonneg (uniformBallDensity_nonneg d hm_pos t), uniformBallDensity_def]
    split_ifs
    · have hΓ : 0 ≤ Real.Gamma ((d : ℝ) / 2 + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
      gcongr
    · positivity
  have hbind : (M.bind fun m ↦ TauCeti.Probability.uniformBallMeasure (0 : E) m) =
      sphericalLocationMeasure (uniformBallMixtureDensity d M mUnder) (0 : E) := by
    have hae : (fun m : ℝ ↦ TauCeti.Probability.uniformBallMeasure (0 : E) m) =ᵐ[M]
        fun m : ℝ ↦ (volume : Measure E).withDensity
          fun x ↦ ENNReal.ofReal (uniformBallDensity d m (‖x‖ ^ 2)) := by
      filter_upwards [ae_iff.mpr hM] with m hm
      have hm_pos : 0 < m := lt_of_lt_of_le hmUnder hm
      change _ = (volume : Measure E).withDensity
        fun x ↦ ENNReal.ofReal (uniformBallDensity (Module.finrank ℝ E) m (‖x‖ ^ 2))
      rw [← sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure hm_pos (0 : E),
        sphericalLocationMeasure_def]
      simp only [sub_zero]
    rw [Measure.bind_eq_withDensity_of_ae_eq M (volume : Measure E) hmeas_joint hae,
      sphericalLocationMeasure_def]
    simp only [sub_zero]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hM_eq : M.restrict (Set.Ici mUnder) = M := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
    hM)
    dsimp only [Function.uncurry_def]
    rw [uniformBallMixtureDensity_def, ofReal_integral_eq_lintegral_ofReal (hint_m _) ?_, hM_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ici] with m hm
    exact uniformBallDensity_nonneg d (lt_of_lt_of_le hmUnder hm) _
  have hprob : IsProbabilityMeasure (M.bind fun m ↦ TauCeti.Probability.uniformBallMeasure (0 : E)
  m) :=
    MeasureTheory.isProbabilityMeasure_bind
      (by
        have hae_meas : Measurable (fun m : ℝ ↦ (volume : Measure E).withDensity
            fun x ↦ ENNReal.ofReal (uniformBallDensity d m (‖x‖ ^ 2))) :=
          MeasureTheory.measurable_withDensity hmeas_joint
        have hae : (fun m : ℝ ↦ TauCeti.Probability.uniformBallMeasure (0 : E) m) =ᵐ[M]
            fun m : ℝ ↦ (volume : Measure E).withDensity
              fun x ↦ ENNReal.ofReal (uniformBallDensity d m (‖x‖ ^ 2)) := by
          filter_upwards [ae_iff.mpr hM] with m hm
          change _ = (volume : Measure E).withDensity
            fun x ↦ ENNReal.ofReal (uniformBallDensity (Module.finrank ℝ E) m (‖x‖ ^ 2))
          rw [← sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure
            (lt_of_lt_of_le hmUnder hm) (0 : E), sphericalLocationMeasure_def]
          simp only [sub_zero]
        exact hae_meas.aemeasurable.congr hae.symm)
      (by filter_upwards [ae_iff.mpr hM] with m hm
          exact TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure
            (lt_of_lt_of_le hmUnder hm).le)
  exact ⟨⟨measurable_uniformBallMixtureDensity d M mUnder,
    fun t _ ↦ uniformBallMixtureDensity_nonneg d M hmUnder t, hbind ▸ hprob⟩, hbind.symm⟩

private lemma uniformBallMixture_cutoff_setup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {q₀ mUnder : ℝ} {M : Measure ℝ} [IsProbabilityMeasure M]
    (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hmUnder : 0 < mUnder) (hM : M (Set.Ici mUnder)ᶜ = 0)
    (hM_sq : Integrable (fun m : ℝ ↦ m ^ 2) M) :
    IsSphericalLocationDensity (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder) E ∧
      Integrable (fun x : E ↦ ‖x‖ ^ 2)
        (sphericalLocationMeasure (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder)
          (0 : E)) ∧
      Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
        (sphericalLocationMeasure (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder)
          (0 : E)) ∧
      compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) mUnder) E q₀ ≤
        compositeCutoffLq (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder) E q₀ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set d := Module.finrank ℝ E
  obtain ⟨hf_mix, hbind⟩ := isSphericalLocationDensity_uniformBallMixtureDensity (E := E) hmUnder hM
  have hM_ae : ∀ᵐ m ∂M, mUnder ≤ m := ae_iff.mpr hM
  have hmeas_joint : Measurable (Function.uncurry fun (m : ℝ) (x : E) ↦
      ENNReal.ofReal (uniformBallDensity d m (‖x‖ ^ 2))) := by
    have h1 : Measurable (Function.uncurry fun (m : ℝ) (x : E) ↦
        uniformBallDensity d m (‖x‖ ^ 2)) := by
      unfold Function.uncurry uniformBallDensity
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact (measurableSet_Ici.preimage (by fun_prop : Measurable fun p : ℝ × E ↦ ‖p.2‖ ^ 2)).inter
        (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × E ↦ ‖p.2‖ ^ 2)
          (by fun_prop : Measurable fun p : ℝ × E ↦ p.1 ^ 2))
    exact h1.ennreal_ofReal
  let K : ℝ → Measure E := fun m ↦ (volume : Measure E).withDensity
    fun x ↦ ENNReal.ofReal (uniformBallDensity d m (‖x‖ ^ 2))
  have hK_meas : Measurable K := MeasureTheory.measurable_withDensity hmeas_joint
  have hK_ae : (fun m : ℝ ↦ TauCeti.Probability.uniformBallMeasure (0 : E) m) =ᵐ[M] K := by
    filter_upwards [hM_ae] with m hm
    change _ = (volume : Measure E).withDensity
      fun x ↦ ENNReal.ofReal (uniformBallDensity (Module.finrank ℝ E) m (‖x‖ ^ 2))
    rw [← sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure
      (lt_of_lt_of_le hmUnder hm) (0 : E), sphericalLocationMeasure_def]
    simp only [sub_zero]
  have hbind_K : sphericalLocationMeasure (uniformBallMixtureDensity d M mUnder) (0 : E) =
      M.bind K := by
    rw [hbind]; exact Measure.bind_congr_right hK_ae
  have hmom_bind : ∀ {p : ℝ}, 0 < (d : ℝ) / 2 + p →
      Integrable (fun m : ℝ ↦ m ^ (2 * p)) M →
      Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ p)
        (sphericalLocationMeasure (uniformBallMixtureDensity d M mUnder) (0 : E)) ∧
      (∫ x : E, (‖x‖ ^ 2) ^ p
          ∂sphericalLocationMeasure (uniformBallMixtureDensity d M mUnder) (0 : E)) =
        (((d : ℝ) / 2) / ((d : ℝ) / 2 + p)) * ∫ m : ℝ, m ^ (2 * p) ∂M := by
    intro p hp hMp
    rw [hbind_K]
    have hpt_int : ∀ᵐ m ∂M, Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ p) (K m) := by
      filter_upwards [hK_ae, hM_ae] with m hKm hm
      have hm_pos := lt_of_lt_of_le hmUnder hm
      rw [← hKm,
        ← sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure hm_pos (0 : E)]
      exact integrable_rpow_sq_norm_uniformBallDensity hm_pos hp
    have hnorm_eq : (fun m : ℝ ↦ ∫ x : E, ‖(‖x‖ ^ 2) ^ p‖ ∂K m) =ᵐ[M]
        fun m : ℝ ↦ (((d : ℝ) / 2) / ((d : ℝ) / 2 + p)) * m ^ (2 * p) := by
      filter_upwards [hK_ae, hM_ae] with m hKm hm
      have hm_pos := lt_of_lt_of_le hmUnder hm
      rw [← hKm,
        ← sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure hm_pos (0 : E)]
      have hev : (∫ x : E, ‖(‖x‖ ^ 2) ^ p‖ ∂sphericalLocationMeasure
          (uniformBallDensity d m) (0 : E)) =
          ∫ x : E, (‖x‖ ^ 2) ^ p ∂sphericalLocationMeasure (uniformBallDensity d m) (0 : E) :=
        integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _)
        _))
      rw [hev, integral_rpow_sq_norm_uniformBallDensity hm_pos hp]
      ring
    have hint_bind : Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ p) (M.bind K) := by
      rw [MeasureTheory.Measure.integrable_bind_iff hK_meas
        (by fun_prop : Measurable fun x : E ↦ (‖x‖ ^ 2) ^ p).aestronglyMeasurable]
      refine ⟨hpt_int, (hMp.const_mul (((d : ℝ) / 2) / ((d : ℝ) / 2 + p))).congr hnorm_eq.symm⟩
    have heq_bind : (∫ x : E, (‖x‖ ^ 2) ^ p ∂(M.bind K)) =
        (((d : ℝ) / 2) / ((d : ℝ) / 2 + p)) * ∫ m : ℝ, m ^ (2 * p) ∂M := by
      rw [MeasureTheory.Measure.integral_bind hK_meas.aemeasurable hint_bind]
      have hcongr : (fun m : ℝ ↦ ∫ x : E, (‖x‖ ^ 2) ^ p ∂K m) =ᵐ[M]
          fun m : ℝ ↦ (((d : ℝ) / 2) / ((d : ℝ) / 2 + p)) * m ^ (2 * p) := by
        filter_upwards [hK_ae, hM_ae] with m hKm hm
        have hm_pos := lt_of_lt_of_le hmUnder hm
        rw [← hKm,
          ← sphericalLocationMeasure_uniformBallDensity_eq_uniformBallMeasure hm_pos (0 : E),
          integral_rpow_sq_norm_uniformBallDensity hm_pos hp]
        ring
      rw [integral_congr_ae hcongr, integral_const_mul]
    exact ⟨hint_bind, heq_bind⟩
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (uniformBallMixtureDensity d M mUnder) (0 : E)) := by
    obtain ⟨h1, _⟩ := hmom_bind (p := 1) (by linarith) (by simpa using hM_sq)
    refine h1.congr (ae_of_all _ fun x ↦ by simp)
  have hMp_bdd : ∀ {p : ℝ}, p ≤ 0 → Integrable (fun m : ℝ ↦ m ^ (2 * p)) M := fun {p} hp ↦ by
    refine (integrable_const (mUnder ^ (2 * p))).mono' (by fun_prop) ?_
    filter_upwards [hM_ae] with m hm
    have hm_pos := lt_of_lt_of_le hmUnder hm
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
    exact Real.rpow_le_rpow_of_nonpos hmUnder hm (by linarith)
  obtain ⟨hinv0', _⟩ := hmom_bind (p := -1) (by linarith) (hMp_bdd (by norm_num))
  have hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (uniformBallMixtureDensity d M mUnder) (0 : E)) := by
    refine hinv0'.congr (ae_of_all _ fun x ↦ by simp [Real.rpow_neg_one])
  obtain ⟨_, hI1_eq⟩ := hmom_bind (p := q₀ - 1) (by linarith) (hMp_bdd (by linarith))
  obtain ⟨_, hI2_eq⟩ := hmom_bind (p := q₀ - 2) (by linarith) (hMp_bdd (by linarith))
  have hm_int2_pos : 0 < ∫ m : ℝ, m ^ (2 * (q₀ - 2)) ∂M := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ (hMp_bdd (by linarith))).mpr ?_
    · filter_upwards [hM_ae] with m hm
      exact Real.rpow_nonneg (lt_of_lt_of_le hmUnder hm).le _
    · have hae_supp : ∀ᵐ m ∂M, m ∈ Function.support (fun t : ℝ ↦ t ^ (2 * (q₀ - 2))) := by
        filter_upwards [hM_ae] with m hm
        exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hmUnder hm) _).ne'
      have h1 : M (Function.support (fun t : ℝ ↦ t ^ (2 * (q₀ - 2)))) = 1 := by
        rw [← measure_univ (μ := M)]; exact measure_congr (eventuallyEqSet_univ.mpr hae_supp)
      rw [h1]; exact zero_lt_one
  have hm_ratio : mUnder ^ 2 * ∫ m : ℝ, m ^ (2 * (q₀ - 2)) ∂M ≤
      ∫ m : ℝ, m ^ (2 * (q₀ - 1)) ∂M := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((hMp_bdd (by linarith)).const_mul _) (hMp_bdd (by linarith)) ?_
    filter_upwards [hM_ae] with m hm
    have hm_pos := lt_of_lt_of_le hmUnder hm
    have hpow : m ^ (2 * (q₀ - 1)) = m ^ 2 * m ^ (2 * (q₀ - 2)) := by
      rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm_pos]; congr 1; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmUnder.le hm 2)
      (Real.rpow_nonneg hm_pos.le _)
  have hcut_le : compositeCutoffLq (uniformBallDensity d mUnder) E q₀ ≤
      compositeCutoffLq (uniformBallMixtureDensity d M mUnder) E q₀ := by
    rw [compositeCutoffLq_uniformBall hd hmUnder hq₀, compositeCutoffLq_def, hI1_eq, hI2_eq]
    change 2 * (((d : ℝ) - 2) / (d : ℝ)) * mUnder ^ 2 *
        ((2 * q₀ + (d : ℝ) - 4) / (2 * q₀ + (d : ℝ) - 2)) ≤
      2 * (((d : ℝ) - 2) / (d : ℝ)) *
        (((d : ℝ) / 2) / ((d : ℝ) / 2 + (q₀ - 1)) * ∫ m : ℝ, m ^ (2 * (q₀ - 1)) ∂M) /
        (((d : ℝ) / 2) / ((d : ℝ) / 2 + (q₀ - 2)) * ∫ m : ℝ, m ^ (2 * (q₀ - 2)) ∂M)
    have hden1 : 0 < 2 * q₀ + (d : ℝ) - 4 := by linarith
    have hden2 : 0 < 2 * q₀ + (d : ℝ) - 2 := by linarith
    have hc1 : ((d : ℝ) / 2) / ((d : ℝ) / 2 + (q₀ - 1)) = (d : ℝ) / (2 * q₀ + d - 2) := by
      rw [div_eq_div_iff (by linarith) hden2.ne']; ring
    have hc2 : ((d : ℝ) / 2) / ((d : ℝ) / 2 + (q₀ - 2)) = (d : ℝ) / (2 * q₀ + d - 4) := by
      rw [div_eq_div_iff (by linarith) hden1.ne']; ring
    rw [hc1, hc2, mul_assoc (2 * (((d : ℝ) - 2) / (d : ℝ)))]
    have hdiv_le : mUnder ^ 2 ≤
        (∫ m : ℝ, m ^ (2 * (q₀ - 1)) ∂M) / ∫ m : ℝ, m ^ (2 * (q₀ - 2)) ∂M :=
      (le_div_iff₀ hm_int2_pos).mpr hm_ratio
    have hcoeff_nn : 0 ≤ 2 * (((d : ℝ) - 2) / (d : ℝ)) := by
      have : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
      positivity
    have hfrac_nn : 0 ≤ (2 * q₀ + (d : ℝ) - 4) / (2 * q₀ + (d : ℝ) - 2) := by positivity
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_le hfrac_nn) hcoeff_nn
    have hfin : 2 * (((d : ℝ) - 2) / (d : ℝ)) *
          ((∫ m : ℝ, m ^ (2 * (q₀ - 1)) ∂M) / (∫ m : ℝ, m ^ (2 * (q₀ - 2)) ∂M) *
            ((2 * q₀ + (d : ℝ) - 4) / (2 * q₀ + (d : ℝ) - 2))) =
        2 * (((d : ℝ) - 2) / (d : ℝ)) *
          ((d : ℝ) / (2 * q₀ + (d : ℝ) - 2) * ∫ m : ℝ, m ^ (2 * (q₀ - 1)) ∂M) /
          ((d : ℝ) / (2 * q₀ + (d : ℝ) - 4) * ∫ m : ℝ, m ^ (2 * (q₀ - 2)) ∂M) := by
      have hd_ne : (d : ℝ) ≠ 0 := by linarith
      field_simp [hd_ne, hden1.ne', hden2.ne', hm_int2_pos.ne']
    exact hstep.trans_eq hfin
  exact ⟨hf_mix, hnorm_sq, hinv0, hcut_le⟩

/-- **Random ball-radius mixture robustness (Section 3.2.2 line 471)**: if a random radius
$M \ge \underline{m} > 0$ almost surely satisfies $\mathbb{E}[M^2] < \infty$, then any Baranchik
estimator with $0 < a < a_0(\underline{m})$ (evaluated at $\underline{m}$ for $\ell(t) = t^{q_0}$)
simultaneously dominates $\delta_0(X) = X$ under the scale-mixture-of-balls law
`uniformBallMixtureDensity d M \underline{m}` for all power losses $t^q$, $q \in [q_0, 1]$. -/
theorem dominatesUnder_compositeBalancedRisk_uniformBall_mixture {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ mUnder : ℝ} {M : Measure ℝ} [IsProbabilityMeasure M]
    {s : ℝ → ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1)
    (hmUnder : 0 < mUnder) (hM : M (Set.Ici mUnder)ᶜ = 0)
    (hM_sq : Integrable (fun m : ℝ ↦ m ^ 2) M) (hs : IsBaranchikWeight s) {a : ℝ}
    (ha_pos : 0 < a)
    (ha_lt : a < compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) mUnder) E q₀) :
    ∀ q ∈ Set.Icc q₀ 1,
      DominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := E)
            (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder)))
        (baranchikEstimator ω a s) id := by
  obtain ⟨hf_mix, hnorm_sq, hinv0, hcut_le⟩ :=
    uniformBallMixture_cutoff_setup (E := E) hd hq₀ hq₀1 hmUnder hM hM_sq
  exact simultaneous_dominatesUnder_compositeBalancedRisk_rpow hd hω hq₀ hq₀1 hf_mix hnorm_sq
    hinv0 hs ha_pos (lt_of_lt_of_le ha_lt hcut_le)

/-- **Boundary random ball-radius mixture robustness (Section 3.2.2 lines 470–471)**: if a random
radius $M \ge \underline{m} > 0$ almost surely satisfies $\mathbb{E}[M^2] < \infty$, then any
Baranchik estimator with $0 < a \le a_0(\underline{m})$ (evaluated at $\underline{m}$ for
$\ell(t) = t^{q_0}$) simultaneously weakly dominates $\delta_0(X) = X$ under the
scale-mixture-of-balls law `uniformBallMixtureDensity d M \underline{m}` for all power losses
$t^q$, $q \in [q_0, 1]$. -/
theorem weaklyDominatesUnder_compositeBalancedRisk_uniformBall_mixture {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ mUnder : ℝ} {M : Measure ℝ}
    [IsProbabilityMeasure M] {s : ℝ → ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀)
    (hq₀1 : q₀ ≤ 1) (hmUnder : 0 < mUnder) (hM : M (Set.Ici mUnder)ᶜ = 0)
    (hM_sq : Integrable (fun m : ℝ ↦ m ^ 2) M) (hs : IsBaranchikWeight s) {a : ℝ}
    (ha_pos : 0 < a)
    (ha_le : a ≤ compositeCutoffLq (uniformBallDensity (Module.finrank ℝ E) mUnder) E q₀) :
    ∀ q ∈ Set.Icc q₀ 1,
      WeaklyDominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := E)
            (uniformBallMixtureDensity (Module.finrank ℝ E) M mUnder)))
        (baranchikEstimator ω a s) id := by
  obtain ⟨hf_mix, hnorm_sq, hinv0, hcut_le⟩ :=
    uniformBallMixture_cutoff_setup (E := E) hd hq₀ hq₀1 hmUnder hM hM_sq
  exact simultaneous_weaklyDominatesUnder_compositeBalancedRisk_rpow hd hω hq₀ hq₀1 hf_mix hnorm_sq
    hinv0 hs ha_pos (le_trans ha_le hcut_le)

end UniformBallModel

end Papers.arxiv_2102_13083
