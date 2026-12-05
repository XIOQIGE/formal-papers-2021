module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Junchang
   Sun, Jia Shi, Han Zhang, Chao Shen, Shiyin Li, "Covert Beamforming Design for Intelligent
   Reflecting Surface Assisted IoT Networks", arXiv:2109.00324 (v1),
   https://arxiv.org/abs/2109.00324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00324.SystemModel

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Willie's Likelihood Ratio Detection and KL Level-Set Analysis

Formalizes Section IV-A (`\eqref{criterion}`–`(30b)`), KL level-set reformulations in Sections
IV-B/C (`\eqref{barab}`, `\eqref{C_39}`, `(38)`), and detection-probability and KL-strictness
results in Section V of Shuai Ma et al., *Covert Beamforming Design for Intelligent Reflecting
Surface Assisted IoT Networks* (`arXiv:2109.00324v1`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2109_00324

/-! ### 1. Optimal Likelihood Ratio Test and Threshold -/

section OptimalLRT

/-- Optimal squared-magnitude detection threshold (`\eqref{phi}`) at Willie. -/
noncomputable def willieOptThreshold (lam₀ lam₁ : ℝ) : ℝ :=
  (lam₀ * lam₁ / (lam₁ - lam₀)) * Real.log (lam₁ / lam₀)

/-- Definitional unfolding of `willieOptThreshold`. -/
theorem willieOptThreshold_def (lam₀ lam₁ : ℝ) : willieOptThreshold lam₀ lam₁ =
    (lam₀ * lam₁ / (lam₁ - lam₀)) * Real.log (lam₁ / lam₀) := by rfl

/-- Strict positivity of `willieOptThreshold lam₀ lam₁` when `0 < lam₀ < lam₁`. -/
theorem willieOptThreshold_pos {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h01 : lam₀ < lam₁) :
    0 < willieOptThreshold lam₀ lam₁ := by
  rw [willieOptThreshold_def]
  exact mul_pos (div_pos (mul_pos h0 (h0.trans h01)) (sub_pos.mpr h01))
    (Real.log_pos ((one_lt_div h0).mpr h01))

/-- Strict likelihood-ratio acceptance region `{y : ℂ | p₀(y) < p₁(y)}`. -/
def willieLRTRegion (lam₀ lam₁ : ℝ) : Set ℂ :=
  {y : ℂ | willieLikelihood lam₀ y < willieLikelihood lam₁ y}

/-- Definitional unfolding of `willieLRTRegion`. -/
theorem willieLRTRegion_def (lam₀ lam₁ : ℝ) : willieLRTRegion lam₀ lam₁ =
    {y : ℂ | willieLikelihood lam₀ y < willieLikelihood lam₁ y} := by rfl

/-- Membership characterization for `willieLRTRegion`. -/
@[simp, grind =]
theorem mem_willieLRTRegion_iff (lam₀ lam₁ : ℝ) (y : ℂ) :
    y ∈ willieLRTRegion lam₀ lam₁ ↔ willieLikelihood lam₀ y < willieLikelihood lam₁ y := by rfl

/-- Non-strict likelihood-ratio acceptance region `{y : ℂ | p₀(y) ≤ p₁(y)}`. -/
def willieLRTRegionLe (lam₀ lam₁ : ℝ) : Set ℂ :=
  {y : ℂ | willieLikelihood lam₀ y ≤ willieLikelihood lam₁ y}

/-- Definitional unfolding of `willieLRTRegionLe`. -/
theorem willieLRTRegionLe_def (lam₀ lam₁ : ℝ) : willieLRTRegionLe lam₀ lam₁ =
    {y : ℂ | willieLikelihood lam₀ y ≤ willieLikelihood lam₁ y} := by rfl

/-- Membership characterization for `willieLRTRegionLe`. -/
@[simp, grind =]
theorem mem_willieLRTRegionLe_iff (lam₀ lam₁ : ℝ) (y : ℂ) :
    y ∈ willieLRTRegionLe lam₀ lam₁ ↔ willieLikelihood lam₀ y ≤ willieLikelihood lam₁ y := by rfl

/-- `willieLRTRegion lam₀ lam₁` is Borel-measurable. -/
theorem measurableSet_willieLRTRegion (lam₀ lam₁ : ℝ) : MeasurableSet (willieLRTRegion lam₀ lam₁) :=
  measurableSet_lt (measurable_willieLikelihood lam₀) (measurable_willieLikelihood lam₁)

/-- `willieLRTRegionLe lam₀ lam₁` is Borel-measurable. -/
theorem measurableSet_willieLRTRegionLe (lam₀ lam₁ : ℝ) :
    MeasurableSet (willieLRTRegionLe lam₀ lam₁) :=
  measurableSet_le (measurable_willieLikelihood lam₀) (measurable_willieLikelihood lam₁)

private lemma log_willieLikelihood_sub {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h01 : lam₀ < lam₁)
    (y : ℂ) :
    Real.log (willieLikelihood lam₁ y) - Real.log (willieLikelihood lam₀ y) =
      ((lam₁ - lam₀) / (lam₀ * lam₁)) * (‖y‖ ^ 2 - willieOptThreshold lam₀ lam₁) := by
  have h1 : 0 < lam₁ := h0.trans h01
  rw [willieLikelihood_def, willieLikelihood_def, willieOptThreshold_def,
    Real.log_mul (inv_ne_zero (mul_pos Real.pi_pos h1).ne') (Real.exp_pos _).ne',
    Real.log_mul (inv_ne_zero (mul_pos Real.pi_pos h0).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_inv, Real.log_exp, Real.log_exp, Real.log_mul Real.pi_pos.ne' h1.ne',
    Real.log_mul Real.pi_pos.ne' h0.ne', Real.log_div h1.ne' h0.ne']
  field_simp [h0.ne', h1.ne', (sub_pos.mpr h01).ne']; ring

/-- Equivalence `p₀(y) < p₁(y) ↔ \phi^* < |y|^2` (`\eqref{criterion}`–`\eqref{phi}`). -/
theorem willieLikelihood_lt_iff_willieOptThreshold {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀)
    (h01 : lam₀ < lam₁) (y : ℂ) :
    willieLikelihood lam₀ y < willieLikelihood lam₁ y ↔ willieOptThreshold lam₀ lam₁ < ‖y‖ ^ 2 := by
  rw [← Real.log_lt_log_iff (willieLikelihood_pos h0 y) (willieLikelihood_pos (h0.trans h01) y),
    ← sub_pos, log_willieLikelihood_sub h0 h01 y,
    mul_pos_iff_of_pos_left (div_pos (sub_pos.mpr h01) (mul_pos h0 (h0.trans h01))), sub_pos]

/-- Non-strict equivalence `p₀(y) ≤ p₁(y) ↔ \phi^* ≤ |y|^2`. -/
theorem willieLikelihood_le_iff_willieOptThreshold {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀)
    (h01 : lam₀ < lam₁) (y : ℂ) :
    willieLikelihood lam₀ y ≤ willieLikelihood lam₁ y ↔ willieOptThreshold lam₀ lam₁ ≤ ‖y‖ ^ 2 := by
  rw [← Real.log_le_log_iff (willieLikelihood_pos h0 y) (willieLikelihood_pos (h0.trans h01) y),
    ← sub_nonneg, log_willieLikelihood_sub h0 h01 y,
    mul_nonneg_iff_of_pos_left (div_pos (sub_pos.mpr h01) (mul_pos h0 (h0.trans h01))), sub_nonneg]

/-- Ratio equivalence `1 < p₁(y) / p₀(y) ↔ \phi^* < |y|^2` (`\eqref{criterion}`). -/
theorem one_lt_willieLikelihood_div_iff {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h01 : lam₀ < lam₁)
    (y : ℂ) : 1 < willieLikelihood lam₁ y / willieLikelihood lam₀ y ↔
      willieOptThreshold lam₀ lam₁ < ‖y‖ ^ 2 :=
  (one_lt_div (willieLikelihood_pos h0 y)).trans
    (willieLikelihood_lt_iff_willieOptThreshold h0 h01 y)

/-- Set identity `willieLRTRegion lam₀ lam₁ = {y : ℂ | willieOptThreshold lam₀ lam₁ < ‖y‖ ^ 2}`. -/
theorem willieLRTRegion_eq_setOf_normSq_gt {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h01 : lam₀ < lam₁) :
    willieLRTRegion lam₀ lam₁ = {y : ℂ | willieOptThreshold lam₀ lam₁ < ‖y‖ ^ 2} :=
  Set.ext fun y ↦ willieLikelihood_lt_iff_willieOptThreshold h0 h01 y

/-- Set identity `willieLRTRegionLe lam₀ lam₁ = {y | willieOptThreshold lam₀ lam₁ ≤ ‖y‖ ^ 2}`. -/
theorem willieLRTRegionLe_eq_setOf_normSq_ge {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h01 : lam₀ < lam₁) :
    willieLRTRegionLe lam₀ lam₁ = {y : ℂ | willieOptThreshold lam₀ lam₁ ≤ ‖y‖ ^ 2} :=
  Set.ext fun y ↦ willieLikelihood_le_iff_willieOptThreshold h0 h01 y

end OptimalLRT

/-! ### 2. Radial Exponential CDF of Centered Complex Gaussian Laws -/

section RadialCDF

private lemma lintegral_willieLikelihood_eq_polar {v : ℝ} (hv : 0 < v) {S : Set ℂ}
    (hS : MeasurableSet S) :
    (InformationTheory.complexGaussian1D 0 v) S =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * S.indicator (fun y ↦ ENNReal.ofReal (willieLikelihood v y))
          (Complex.polarCoord.symm (ρ, θ)) := by
  let F : ℂ → ℝ≥0∞ := S.indicator fun y ↦ ENNReal.ofReal (willieLikelihood v y)
  have hF : Measurable F := (measurable_willieLikelihood v).ennreal_ofReal.indicator hS
  rw [complexGaussian1D_zero_eq_withDensity hv, withDensity_apply _ hS, ← lintegral_indicator hS,
    ← Complex.lintegral_comp_polarCoord_symm F]
  change ∫⁻ q in Complex.polarCoord.target, ENNReal.ofReal q.1 * F (Complex.polarCoord.symm q) = _
  rw [Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod _ ((ENNReal.measurable_ofReal.comp measurable_fst).mul
    (hF.comp (Complex.measurableEquivRealProd.symm.measurable.comp
      continuous_polarCoord_symm.measurable))).aemeasurable

/-- Every sphere `{y : ℂ | ‖y‖ ^ 2 = t}` has measure zero under `complexGaussian1D 0 v`. -/
theorem complexGaussian1D_sphere_eq_zero {v : ℝ} (hv : 0 < v) (t : ℝ) :
    (InformationTheory.complexGaussian1D 0 v) {y : ℂ | ‖y‖ ^ 2 = t} = 0 := by
  let S : Set ℂ := {y : ℂ | ‖y‖ ^ 2 = t}
  rw [lintegral_willieLikelihood_eq_polar hv
    (measurableSet_eq_fun (continuous_norm.measurable.pow_const 2) measurable_const)]
  have hae : (fun ρ : ℝ ↦ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal ρ * S.indicator (fun y ↦ ENNReal.ofReal (willieLikelihood v y))
        (Complex.polarCoord.symm (ρ, θ))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun _ ↦ 0 := by
    have hnot : ∀ᵐ ρ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ρ ≠ Real.sqrt t := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
      exact measure_mono_null (fun _ h ↦ by simpa using h.1)
        (Real.volume_singleton (a := Real.sqrt t))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnot] with ρ hρ0 hρne
    have hzero (θ : ℝ) : ENNReal.ofReal ρ * S.indicator
        (fun y ↦ ENNReal.ofReal (willieLikelihood v y)) (Complex.polarCoord.symm (ρ, θ)) = 0 := by
      rw [Set.indicator_of_notMem, mul_zero]
      simp only [S, mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hρ0]
      exact fun hsq ↦ hρne (by rw [← hsq, Real.sqrt_sq hρ0.le])
    simp_rw [hzero, lintegral_zero]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Radial exponential CDF (`\eqref{C_9}`):
for `0 < v` and `0 ≤ t`, `(complexGaussian1D 0 v).real {y | ‖y‖ ^ 2 ≤ t} = 1 - exp (-t / v)`. -/
theorem complexGaussian1D_normSq_le_eq {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    (InformationTheory.complexGaussian1D 0 v).real {y : ℂ | ‖y‖ ^ 2 ≤ t} =
      1 - Real.exp (-t / v) := by
  let S : Set ℂ := {y : ℂ | ‖y‖ ^ 2 ≤ t}
  let g : ℝ → ℝ := fun ρ ↦ (2 * ρ / v) * Real.exp (-(ρ ^ 2) / v)
  have hmeas : (InformationTheory.complexGaussian1D 0 v) S =
      ENNReal.ofReal (1 - Real.exp (-t / v)) := by
    rw [lintegral_willieLikelihood_eq_polar hv
      (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const)]
    have hinner : ∀ ρ ∈ Set.Ioi (0 : ℝ),
        (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ * S.indicator (fun y ↦ ENNReal.ofReal (willieLikelihood v y))
            (Complex.polarCoord.symm (ρ, θ))) =
          (Set.Ioc 0 (Real.sqrt t)).indicator (fun ρ ↦ ENNReal.ofReal (g ρ)) ρ := by
      intro ρ hρ0
      have hn (θ : ℝ) : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
      by_cases hρle : ρ ≤ Real.sqrt t
      · rw [Set.indicator_of_mem (s := Set.Ioc 0 (Real.sqrt t)) ⟨hρ0, hρle⟩]
        have hcongr (θ : ℝ) : ENNReal.ofReal ρ * S.indicator
            (fun y ↦ ENNReal.ofReal (willieLikelihood v y)) (Complex.polarCoord.symm (ρ, θ)) =
            ENNReal.ofReal (ρ * ((Real.pi * v)⁻¹ * Real.exp (-(ρ ^ 2) / v))) := by
          rw [Set.indicator_of_mem (by
            simp only [S, mem_ofPred_eq, hn]
            exact (pow_le_pow_left₀ hρ0.le hρle 2).trans_eq (Real.sq_sqrt ht)),
            willieLikelihood_def, hn, ← ENNReal.ofReal_mul hρ0.le]
        simp_rw [hcongr]
        rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm,
          ← ENNReal.ofReal_mul Real.two_pi_pos.le]
        congr 1; dsimp only [g]; field_simp [Real.pi_pos.ne', hv.ne']
      · rw [Set.indicator_of_notMem (s := Set.Ioc 0 (Real.sqrt t)) fun h ↦ hρle h.2]
        have hzero (θ : ℝ) : ENNReal.ofReal ρ * S.indicator
            (fun y ↦ ENNReal.ofReal (willieLikelihood v y))
              (Complex.polarCoord.symm (ρ, θ)) = 0 := by
          rw [Set.indicator_of_notMem, mul_zero]
          simp only [S, mem_ofPred_eq, hn, not_le]
          nlinarith [lt_of_not_ge hρle, Real.sqrt_nonneg t, Real.sq_sqrt ht]
        simp_rw [hzero, lintegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun _ hρ ↦
          mul_nonneg (div_nonneg (mul_nonneg two_pos.le hρ.1.le) hv.le) (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg t)]
    have hderiv (ρ : ℝ) (_ : ρ ∈ uIcc 0 (Real.sqrt t)) :
        HasDerivAt (fun r : ℝ ↦ -Real.exp (-(r ^ 2) / v)) (g ρ) ρ := by
      have hpow : HasDerivAt (fun r : ℝ ↦ -(r ^ 2) / v) (-((2 : ℝ) * ρ) / v) ρ := by
        simpa [div_eq_mul_inv] using (((hasDerivAt_pow 2 ρ).neg).div_const v).congr_deriv (by ring)
      exact (hpow.exp).neg.congr_deriv (by dsimp only [g]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable 0 (Real.sqrt t)), Real.sq_sqrt ht]
    congr 1; norm_num; ring
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hv.le))]

/-- Open-ball radial CDF `(complexGaussian1D 0 v).real {y | ‖y‖ ^ 2 < t} = 1 - exp (-t / v)`. -/
theorem complexGaussian1D_normSq_lt_eq {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    (InformationTheory.complexGaussian1D 0 v).real {y : ℂ | ‖y‖ ^ 2 < t} =
      1 - Real.exp (-t / v) := by
  have hμ : (InformationTheory.complexGaussian1D 0 v) {y : ℂ | ‖y‖ ^ 2 ≤ t} =
      (InformationTheory.complexGaussian1D 0 v) {y : ℂ | ‖y‖ ^ 2 < t} := by
    rw [show {y : ℂ | ‖y‖ ^ 2 ≤ t} = {y : ℂ | ‖y‖ ^ 2 < t} ∪ {y : ℂ | ‖y‖ ^ 2 = t} by
        ext; simp [le_iff_lt_or_eq],
      measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2)
        (measurableSet_eq_fun (continuous_norm.measurable.pow_const 2) measurable_const),
      complexGaussian1D_sphere_eq_zero hv t, add_zero]
  rw [← complexGaussian1D_normSq_le_eq hv ht, Measure.real, Measure.real, hμ]

/-- Radial survival tail `(complexGaussian1D 0 v).real {y | t ≤ ‖y‖ ^ 2} = exp (-t / v)`. -/
theorem complexGaussian1D_normSq_ge_eq {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    (InformationTheory.complexGaussian1D 0 v).real {y : ℂ | t ≤ ‖y‖ ^ 2} = Real.exp (-t / v) := by
  rw [show {y : ℂ | t ≤ ‖y‖ ^ 2} = {y : ℂ | ‖y‖ ^ 2 < t}ᶜ by ext; simp [not_lt],
    measureReal_compl (measurableSet_lt (continuous_norm.measurable.pow_const 2)
      measurable_const), complexGaussian1D_normSq_lt_eq hv ht]; simp [Measure.real]

/-- Strict radial survival tail `(complexGaussian1D 0 v).real {y | t < ‖y‖ ^ 2} = exp (-t / v)`. -/
theorem complexGaussian1D_normSq_gt_eq {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    (InformationTheory.complexGaussian1D 0 v).real {y : ℂ | t < ‖y‖ ^ 2} = Real.exp (-t / v) := by
  rw [show {y : ℂ | t < ‖y‖ ^ 2} = {y : ℂ | ‖y‖ ^ 2 ≤ t}ᶜ by ext; simp [not_le],
    measureReal_compl (measurableSet_le (continuous_norm.measurable.pow_const 2)
      measurable_const), complexGaussian1D_normSq_le_eq hv ht]; simp [Measure.real]

end RadialCDF

/-! ### 3. False Alarm, Missed Detection, LRT Optimality, and Strict Inequality -/

section DetectionPerformance

/-- Willie's optimal LRT false-alarm probability (`(30a)`). -/
noncomputable def willieFalseAlarm (lam₀ lam₁ : ℝ) : ℝ :=
  (lam₁ / lam₀) ^ (-(lam₁ / (lam₁ - lam₀)))

/-- Definitional unfolding of `willieFalseAlarm`. -/
theorem willieFalseAlarm_def (lam₀ lam₁ : ℝ) :
    willieFalseAlarm lam₀ lam₁ = (lam₁ / lam₀) ^ (-(lam₁ / (lam₁ - lam₀))) := by rfl

/-- Willie's optimal LRT missed-detection probability (`(30b)`). -/
noncomputable def willieMissDetection (lam₀ lam₁ : ℝ) : ℝ :=
  1 - (lam₁ / lam₀) ^ (-(lam₀ / (lam₁ - lam₀)))

/-- Definitional unfolding of `willieMissDetection`. -/
theorem willieMissDetection_def (lam₀ lam₁ : ℝ) :
    willieMissDetection lam₀ lam₁ = 1 - (lam₁ / lam₀) ^ (-(lam₀ / (lam₁ - lam₀))) := by rfl

/-- Closed-form false-alarm probability (`(30a)`) for centered circular complex Gaussians. -/
theorem complexGaussian1D_willieLRTRegion_eq {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h01 : lam₀ < lam₁) :
    (InformationTheory.complexGaussian1D 0 lam₀).real (willieLRTRegion lam₀ lam₁) =
      willieFalseAlarm lam₀ lam₁ := by
  rw [willieLRTRegion_eq_setOf_normSq_gt h0 h01,
    complexGaussian1D_normSq_gt_eq h0 (willieOptThreshold_pos h0 h01).le, willieOptThreshold_def,
    willieFalseAlarm_def, Real.rpow_def_of_pos (div_pos (h0.trans h01) h0)]
  congr 1; field_simp [h0.ne']

/-- Closed-form missed-detection probability (`(30b)`) for centered circular complex Gaussians. -/
theorem complexGaussian1D_compl_willieLRTRegion_eq {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀)
    (h01 : lam₀ < lam₁) :
    (InformationTheory.complexGaussian1D 0 lam₁).real (willieLRTRegion lam₀ lam₁)ᶜ =
      willieMissDetection lam₀ lam₁ := by
  have h1 : 0 < lam₁ := h0.trans h01
  rw [show (willieLRTRegion lam₀ lam₁)ᶜ = {y : ℂ | ‖y‖ ^ 2 ≤ willieOptThreshold lam₀ lam₁} by
      rw [willieLRTRegion_eq_setOf_normSq_gt h0 h01]; ext y; simp,
    complexGaussian1D_normSq_le_eq h1 (willieOptThreshold_pos h0 h01).le,
    willieOptThreshold_def, willieMissDetection_def, Real.rpow_def_of_pos (div_pos h1 h0)]
  congr 2; field_simp [h1.ne']

/-- Willie's LRT false-alarm probability (`(30a)`) for `IRSNetwork`. -/
theorem willieLawNull_willieLRTRegion_eq {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    {q : Fin M → ℂ} {w_b : EuclideanSpace ℂ (Fin N)}
    (hlt : willieVarNull net < willieVarAlt net q w_b) :
    (willieLawNull net).real (willieLRTRegion (willieVarNull net) (willieVarAlt net q w_b)) =
      willieFalseAlarm (willieVarNull net) (willieVarAlt net q w_b) := by
  rw [willieLawNull_def]; exact complexGaussian1D_willieLRTRegion_eq (willieVarNull_pos net hσ) hlt

/-- Willie's LRT missed-detection probability (`(30b)`) for `IRSNetwork`. -/
theorem willieLawAlt_compl_willieLRTRegion_eq {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    {q : Fin M → ℂ} {w_b : EuclideanSpace ℂ (Fin N)}
    (hlt : willieVarNull net < willieVarAlt net q w_b) :
    (willieLawAlt net q w_b).real (willieLRTRegion (willieVarNull net) (willieVarAlt net q w_b))ᶜ =
      willieMissDetection (willieVarNull net) (willieVarAlt net q w_b) := by
  rw [willieLawAlt_def]
  exact complexGaussian1D_compl_willieLRTRegion_eq (willieVarNull_pos net hσ) hlt

private lemma integrable_willieLikelihood {v : ℝ} (hv : 0 < v) :
    Integrable (willieLikelihood v) volume := by
  refine ⟨(measurable_willieLikelihood v).aestronglyMeasurable, ?_⟩
  have hu := measure_univ (μ := InformationTheory.complexGaussian1D 0 v)
  rw [complexGaussian1D_zero_eq_withDensity hv, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hu
  rw [HasFiniteIntegral, show (fun y : ℂ ↦ ‖willieLikelihood v y‖ₑ) =
      fun y : ℂ ↦ ENNReal.ofReal (willieLikelihood v y) from funext fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (willieLikelihood_pos hv y)], hu]
  exact ENNReal.one_lt_top

private lemma complexGaussian1D_real_eq_setIntegral {v : ℝ} (hv : 0 < v) {A : Set ℂ}
    (hA : MeasurableSet A) :
    (InformationTheory.complexGaussian1D 0 v).real A = ∫ y in A, willieLikelihood v y := by
  have hof : ENNReal.ofReal (∫ y in A, willieLikelihood v y) =
      ∫⁻ y in A, ENNReal.ofReal (willieLikelihood v y) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_willieLikelihood hv).integrableOn
      (Eventually.of_forall fun y ↦ (willieLikelihood_pos hv y).le)
  rw [complexGaussian1D_zero_eq_withDensity hv, Measure.real, withDensity_apply _ hA, ← hof,
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun y _ ↦ (willieLikelihood_pos hv y).le)]

/-- Neyman-Pearson optimality of Willie's LRT (`\eqref{criterion}`):
`willieLRTRegion lam₀ lam₁` minimizes `detectionErrorProb` among all measurable regions `D₁`. -/
theorem willieLRT_optimality {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h1 : 0 < lam₁)
    {D₁ : Set ℂ} (hD : MeasurableSet D₁) :
    detectionErrorProb (InformationTheory.complexGaussian1D 0 lam₀)
        (InformationTheory.complexGaussian1D 0 lam₁) (willieLRTRegion lam₀ lam₁) ≤
      detectionErrorProb (InformationTheory.complexGaussian1D 0 lam₀)
        (InformationTheory.complexGaussian1D 0 lam₁) D₁ := by
  let p₀ := InformationTheory.complexGaussian1D 0 lam₀
  let p₁ := InformationTheory.complexGaussian1D 0 lam₁
  let L := willieLRTRegion lam₀ lam₁
  have hL : MeasurableSet L := measurableSet_willieLRTRegion lam₀ lam₁
  rw [detectionErrorProb_eq_one_sub p₀ p₁ hL, detectionErrorProb_eq_one_sub p₀ p₁ hD]
  let g : ℂ → ℝ := fun y ↦ willieLikelihood lam₁ y - willieLikelihood lam₀ y
  have hg : Integrable g volume :=
    (integrable_willieLikelihood h1).sub (integrable_willieLikelihood h0)
  have h_eq {A : Set ℂ} (hA : MeasurableSet A) : p₁.real A - p₀.real A = ∫ y, A.indicator g y := by
    rw [complexGaussian1D_real_eq_setIntegral h1 hA, complexGaussian1D_real_eq_setIntegral h0 hA,
      ← integral_sub (integrable_willieLikelihood h1).integrableOn
        (integrable_willieLikelihood h0).integrableOn, ← integral_indicator hA]
  have hpt (y : ℂ) : D₁.indicator g y ≤ L.indicator g y := by
    by_cases hyL : y ∈ L <;> by_cases hyD : y ∈ D₁
    · rw [Set.indicator_of_mem hyD, Set.indicator_of_mem hyL]
    · rw [Set.indicator_of_notMem hyD, Set.indicator_of_mem hyL]
      exact sub_nonneg.mpr (le_of_lt hyL)
    · rw [Set.indicator_of_mem hyD, Set.indicator_of_notMem hyL]
      exact sub_nonpos.mpr (not_lt.mp hyL)
    · rw [Set.indicator_of_notMem hyD, Set.indicator_of_notMem hyL]
  have hsub := integral_mono (hg.indicator hD) (hg.indicator hL) hpt
  rw [← h_eq hD, ← h_eq hL] at hsub; linarith

/-- Exact total-variation attainment (`\eqref{C_7}`): Willie's LRT achieves `1 - covertTV p₀ p₁`. -/
theorem willieLRT_achieves_covertTV {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀) (h1 : 0 < lam₁) :
    detectionErrorProb (InformationTheory.complexGaussian1D 0 lam₀)
        (InformationTheory.complexGaussian1D 0 lam₁) (willieLRTRegion lam₀ lam₁) =
      1 - covertTV (InformationTheory.complexGaussian1D 0 lam₀)
        (InformationTheory.complexGaussian1D 0 lam₁) := by
  refine le_antisymm ?_
    (detectionErrorProb_ge_one_sub_covertTV _ _ (measurableSet_willieLRTRegion lam₀ lam₁))
  rw [← iInf_detectionErrorProb_eq_one_sub_covertTV]
  exact le_ciInf fun D₁ ↦ willieLRT_optimality h0 h1 D₁.2

/-- Closed-form sum `P_FA + P_MD = 1 - covertTV p₀ p₁` when `0 < lam₀ < lam₁`. -/
theorem willieFalseAlarm_add_willieMissDetection {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀)
    (h01 : lam₀ < lam₁) :
    willieFalseAlarm lam₀ lam₁ + willieMissDetection lam₀ lam₁ =
      1 - covertTV (InformationTheory.complexGaussian1D 0 lam₀)
        (InformationTheory.complexGaussian1D 0 lam₁) := by
  rw [← complexGaussian1D_willieLRTRegion_eq h0 h01, ← complexGaussian1D_compl_willieLRTRegion_eq
    h0 h01, ← detectionErrorProb_def, willieLRT_achieves_covertTV h0 (h0.trans h01)]

/-- `IRSNetwork` instantiation of `willieLRT_optimality`. -/
theorem willieLaw_willieLRT_optimality {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) {D₁ : Set ℂ} (hD : MeasurableSet D₁) :
    detectionErrorProb (willieLawNull net) (willieLawAlt net q w_b)
        (willieLRTRegion (willieVarNull net) (willieVarAlt net q w_b)) ≤
      detectionErrorProb (willieLawNull net) (willieLawAlt net q w_b) D₁ := by
  rw [willieLawNull_def, willieLawAlt_def]
  exact willieLRT_optimality (willieVarNull_pos net hσ) (willieVarAlt_pos net hσ q w_b) hD

/-- `IRSNetwork` instantiation of `willieLRT_achieves_covertTV`. -/
theorem willieLaw_willieLRT_achieves_covertTV {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    detectionErrorProb (willieLawNull net) (willieLawAlt net q w_b)
        (willieLRTRegion (willieVarNull net) (willieVarAlt net q w_b)) =
      1 - covertTV (willieLawNull net) (willieLawAlt net q w_b) := by
  rw [willieLawNull_def, willieLawAlt_def]
  exact willieLRT_achieves_covertTV (willieVarNull_pos net hσ) (willieVarAlt_pos net hσ q w_b)

/-- Strict detection asymmetry (`L1285`, `L1304`): for all `0 < lam₀ < lam₁`,
$P(\mathcal{D}_1 \mid \mathcal{H}_0) < P(\mathcal{D}_0 \mid \mathcal{H}_1)$. -/
theorem willieFalseAlarm_lt_willieMissDetection {lam₀ lam₁ : ℝ} (h0 : 0 < lam₀)
    (h01 : lam₀ < lam₁) :
    willieFalseAlarm lam₀ lam₁ < willieMissDetection lam₀ lam₁ := by
  let r : ℝ := lam₁ / lam₀
  have hr : 1 < r := (one_lt_div h0).mpr h01
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  let g : ℝ → ℝ := fun t ↦ (t - 1) * Real.log (t + 1) - t * Real.log t
  let g' : ℝ → ℝ := fun c ↦ Real.log (1 + 1 / c) - 2 / (c + 1)
  have hg_cont : ContinuousOn g (Set.Icc 1 r) := ((continuousOn_id.sub continuousOn_const).mul
      ((continuousOn_id.add continuousOn_const).log fun _ ht ↦ by dsimp; linarith [ht.1])).sub
      (continuousOn_id.mul (continuousOn_id.log fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'))
  have hg_deriv : ∀ c ∈ Set.Ioo 1 r, HasDerivAt g (g' c) c := fun c hc ↦ by
    have hc0 : 0 < c := zero_lt_one.trans hc.1
    have hc1 : 0 < c + 1 := by linarith
    refine ((((hasDerivAt_id' c).sub_const 1).mul
      (((hasDerivAt_id' c).add_const 1).log hc1.ne')).sub
      ((hasDerivAt_id' c).mul (hasDerivAt_log hc0.ne'))).congr_deriv ?_
    have hlog : Real.log (c + 1) - Real.log c = Real.log (1 + 1 / c) := by
      rw [← Real.log_div hc1.ne' hc0.ne', show (c + 1) / c = 1 + 1 / c by field_simp [hc0.ne']]
    have hrat : (c - 1) * (1 / (c + 1)) - c * c⁻¹ = -(2 / (c + 1)) := by
      field_simp [hc0.ne', hc1.ne']; ring
    dsimp only [g']; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hr hg_cont hg_deriv
  have hc0 : 0 < c := zero_lt_one.trans hc.1
  have hderiv_neg : g' c < 0 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / c)
    have h2 : 1 / c - 2 / (c + 1) = (1 - c) / (c * (c + 1)) := by
      field_simp [hc0.ne', (add_pos hc0 zero_lt_one).ne']; ring
    have h3 := div_neg_of_neg_of_pos (sub_neg.mpr hc.1) (mul_pos hc0 (add_pos hc0 zero_lt_one))
    dsimp only [g']; linarith
  have hgr : g r < 0 := by
    rw [show g 1 = 0 by simp [g], sub_zero] at hslope
    simpa [div_lt_iff₀ hr1] using (hslope ▸ hderiv_neg : g r / (r - 1) < 0)
  have hpow_lt : (r + 1) / r < r ^ (1 / (r - 1)) := by
    refine (Real.log_lt_log_iff (div_pos (by linarith) hr0) (Real.rpow_pos_of_pos hr0 _)).mp ?_
    rw [Real.log_div (by linarith) hr0.ne', Real.log_rpow hr0]
    exact (lt_div_iff₀' hr1).mpr (by dsimp only [g] at hgr; linarith) |>.trans_eq (by ring)
  have hsum_lt : (r⁻¹ + 1) * r ^ (-(1 / (r - 1))) < 1 := by
    rw [show r⁻¹ + 1 = (r + 1) / r by field_simp [hr0.ne']; ring, Real.rpow_neg hr0.le]
    exact (mul_lt_mul_of_pos_right hpow_lt
      (inv_pos.mpr (Real.rpow_pos_of_pos hr0 _))).trans_eq
      (mul_inv_cancel₀ (Real.rpow_pos_of_pos hr0 _).ne')
  have hfa_eq : willieFalseAlarm lam₀ lam₁ = r⁻¹ * r ^ (-(1 / (r - 1))) := by
    rw [willieFalseAlarm_def, show lam₁ / lam₀ = r from rfl,
      show -(lam₁ / (lam₁ - lam₀)) = (-1 : ℝ) + -(1 / (r - 1)) by
        dsimp only [r]; field_simp [h0.ne', (sub_pos.mpr h01).ne']; ring,
      Real.rpow_add hr0, Real.rpow_neg_one]
  have hmd_eq : willieMissDetection lam₀ lam₁ = 1 - r ^ (-(1 / (r - 1))) := by
    rw [willieMissDetection_def, show lam₁ / lam₀ = r from rfl,
      show -(lam₀ / (lam₁ - lam₀)) = -(1 / (r - 1)) by
        dsimp only [r]; field_simp [h0.ne', (sub_pos.mpr h01).ne']]
  rw [hfa_eq, hmd_eq]; linarith

end DetectionPerformance

/-! ### 4. KL Level Sets and Strictness Between Covertness Constraints -/

section KLLevelSets

/-- Unimodal KL ratio kernel $f(x) = \ln x + x^{-1} - 1$ (`L886`, `\eqref{C_5}`–`\eqref{C_6}`). -/
noncomputable def klUnitRatio (x : ℝ) : ℝ := Real.log x + x⁻¹ - 1

/-- Definitional unfolding of `klUnitRatio`. -/
theorem klUnitRatio_def (x : ℝ) : klUnitRatio x = Real.log x + x⁻¹ - 1 := by rfl

/-- `klUnitRatio 1 = 0`. -/
@[simp]
theorem klUnitRatio_one : klUnitRatio 1 = 0 := by simp [klUnitRatio_def]

/-- `0 ≤ klUnitRatio x` for all `0 < x`. -/
theorem klUnitRatio_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ klUnitRatio x := by
  rw [klUnitRatio_def]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx); rw [Real.log_inv] at h; linarith

/-- Zero characterization `klUnitRatio x = 0 ↔ x = 1` for `0 < x`. -/
theorem klUnitRatio_eq_zero_iff {x : ℝ} (hx : 0 < x) : klUnitRatio x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact klUnitRatio_one⟩
  by_contra hx1
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx)
    fun hi ↦ hx1 (by simpa using congrArg Inv.inv hi)
  rw [Real.log_inv] at hlt; rw [klUnitRatio_def] at h; linarith

private lemma continuousOn_klUnitRatio {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x) :
    ContinuousOn klUnitRatio s :=
  ((continuousOn_id.log fun x hx ↦ (hs x hx).ne').add
    (continuousOn_id.inv₀ fun x hx ↦ (hs x hx).ne')).sub continuousOn_const

private lemma hasDerivAt_klUnitRatio {c : ℝ} (hc : 0 < c) :
    HasDerivAt klUnitRatio ((c - 1) / c ^ 2) c := by
  refine (((hasDerivAt_log hc.ne').add (hasDerivAt_inv hc.ne')).sub_const 1).congr_deriv ?_
  field_simp [hc.ne']; ring

/-- `klUnitRatio` is strictly decreasing on `(0, 1]`. -/
theorem klUnitRatio_strictAntiOn : StrictAntiOn klUnitRatio (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope klUnitRatio (fun x ↦ (x - 1) / x ^ 2) hab
    (continuousOn_klUnitRatio fun _ hx ↦ ha.1.trans_le hx.1)
    fun c hc ↦ hasDerivAt_klUnitRatio (ha.1.trans hc.1)
  have hneg : (c - 1) / c ^ 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr (hc.2.trans_le hb.2)) (sq_pos_of_pos (ha.1.trans hc.1))
  linarith [(div_lt_iff₀ (sub_pos.mpr hab)).mp
    (hslope ▸ hneg : (klUnitRatio b - klUnitRatio a) / (b - a) < 0)]

/-- `klUnitRatio` is strictly increasing on `[1, ∞)`. -/
theorem klUnitRatio_strictMonoOn : StrictMonoOn klUnitRatio (Set.Ici (1 : ℝ)) := by
  intro a ha b _ hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope klUnitRatio (fun x ↦ (x - 1) / x ^ 2) hab
    (continuousOn_klUnitRatio fun _ hx ↦ zero_lt_one.trans_le (ha.trans hx.1))
    fun c hc ↦ hasDerivAt_klUnitRatio ((zero_lt_one.trans_le ha).trans hc.1)
  have hc1 : 1 < c := lt_of_le_of_lt ha hc.1
  have hpos : 0 < (c - 1) / c ^ 2 :=
    div_pos (sub_pos.mpr hc1) (sq_pos_of_pos (zero_lt_one.trans hc1))
  linarith [(lt_div_iff₀ (sub_pos.mpr hab)).mp
    (hslope ▸ hpos : 0 < (klUnitRatio b - klUnitRatio a) / (b - a))]

private lemma exists_klLowerBound {y : ℝ} (hy : 0 ≤ y) :
    ∃ a ∈ Set.Ioc (0 : ℝ) 1, klUnitRatio a = y := by
  let u : ℝ := max 16 (2 * (y + 2))
  have hu0 : 0 < u := by linarith [le_max_left (16 : ℝ) (2 * (y + 2))]
  have hsqrt_ge : 4 ≤ Real.sqrt u :=
    (Real.le_sqrt (by norm_num) hu0.le).mpr (by linarith [le_max_left (16 : ℝ) (2 * (y + 2))])
  have hlog_u : Real.log u ≤ 2 * Real.sqrt u - 2 := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu0)
    rw [show Real.log u = 2 * Real.log (Real.sqrt u) by
      rw [← Real.sq_sqrt hu0.le, Real.log_pow, Real.sq_sqrt hu0.le, Nat.cast_ofNat]]; linarith
  have hsqrt_le : 2 * Real.sqrt u ≤ u / 2 := by nlinarith [Real.sq_sqrt hu0.le]
  have ha₀_ge : y ≤ klUnitRatio u⁻¹ := by
    rw [klUnitRatio_def, inv_inv, Real.log_inv]; linarith [le_max_right (16 : ℝ) (2 * (y + 2))]
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc'
    (inv_le_one_of_one_le₀ (by linarith [le_max_left (16 : ℝ) (2 * (y + 2))]))
    (continuousOn_klUnitRatio fun _ hx ↦ (inv_pos.mpr hu0).trans_le hx.1)
    ⟨klUnitRatio_one.symm ▸ hy, ha₀_ge⟩
  exact ⟨a, ⟨lt_of_lt_of_le (inv_pos.mpr hu0) ha.1, ha.2⟩, heq⟩

private lemma exists_klUpperBound {y : ℝ} (hy : 0 ≤ y) :
    ∃ b ∈ Set.Ici (1 : ℝ), klUnitRatio b = y := by
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc (Real.one_le_exp (by linarith : 0 ≤ y + 1))
    (continuousOn_klUnitRatio fun _ hx ↦ zero_lt_one.trans_le hx.1)
    ⟨klUnitRatio_one.symm ▸ hy, by
      rw [klUnitRatio_def, Real.log_exp]; linarith [inv_pos.mpr (Real.exp_pos (y + 1))]⟩
  exact ⟨b, hb_mem.1, hb_eq⟩

/-- Lower level-set root $\bar{a} \in (0, 1]$ (`\eqref{barab}`) of $f(x) = 2\varepsilon^2$. -/
noncomputable def klLowerBound (ε : ℝ) : ℝ :=
  (exists_klLowerBound (y := 2 * ε ^ 2) (by positivity)).choose

/-- Upper level-set root $\bar{b} \in [1, \infty)$ (`\eqref{barab}`) of $f(x) = 2\varepsilon^2$. -/
noncomputable def klUpperBound (ε : ℝ) : ℝ :=
  (exists_klUpperBound (y := 2 * ε ^ 2) (by positivity)).choose

/-- Positivity of `klLowerBound ε`. -/
theorem klLowerBound_pos (ε : ℝ) : 0 < klLowerBound ε :=
  (exists_klLowerBound (y := 2 * ε ^ 2) (by positivity)).choose_spec.1.1

/-- `klLowerBound ε ≤ 1`. -/
theorem klLowerBound_le_one (ε : ℝ) : klLowerBound ε ≤ 1 :=
  (exists_klLowerBound (y := 2 * ε ^ 2) (by positivity)).choose_spec.1.2

/-- `1 ≤ klUpperBound ε`. -/
theorem one_le_klUpperBound (ε : ℝ) : 1 ≤ klUpperBound ε :=
  (exists_klUpperBound (y := 2 * ε ^ 2) (by positivity)).choose_spec.1

/-- `klUnitRatio (klLowerBound ε) = 2 * ε ^ 2`. -/
theorem klUnitRatio_klLowerBound (ε : ℝ) : klUnitRatio (klLowerBound ε) = 2 * ε ^ 2 :=
  (exists_klLowerBound (y := 2 * ε ^ 2) (by positivity)).choose_spec.2

/-- `klUnitRatio (klUpperBound ε) = 2 * ε ^ 2`. -/
theorem klUnitRatio_klUpperBound (ε : ℝ) : klUnitRatio (klUpperBound ε) = 2 * ε ^ 2 :=
  (exists_klUpperBound (y := 2 * ε ^ 2) (by positivity)).choose_spec.2

/-- `klLowerBound 0 = 1`. -/
@[simp]
theorem klLowerBound_zero : klLowerBound 0 = 1 :=
  (klUnitRatio_eq_zero_iff (klLowerBound_pos 0)).mp (by simpa using klUnitRatio_klLowerBound 0)

/-- `klUpperBound 0 = 1`. -/
@[simp]
theorem klUpperBound_zero : klUpperBound 0 = 1 :=
  (klUnitRatio_eq_zero_iff (zero_lt_one.trans_le (one_le_klUpperBound 0))).mp
    (by simpa using klUnitRatio_klUpperBound 0)

/-- Strict root separation `klLowerBound ε < 1 ∧ 1 < klUpperBound ε` whenever `0 < ε`. -/
theorem klLowerBound_lt_one_and_one_lt_klUpperBound {ε : ℝ} (hε : 0 < ε) :
    klLowerBound ε < 1 ∧ 1 < klUpperBound ε := by
  refine ⟨lt_of_le_of_ne (klLowerBound_le_one ε) fun h ↦ ?_,
    lt_of_le_of_ne (one_le_klUpperBound ε) fun h ↦ ?_⟩
  · have := klUnitRatio_klLowerBound ε; rw [h, klUnitRatio_one] at this; nlinarith
  · have := klUnitRatio_klUpperBound ε; rw [← h, klUnitRatio_one] at this; nlinarith

/-- Level-set interval equivalence (`\eqref{barab}`, `(38)`): for `0 < x`,
`klUnitRatio x ≤ 2 * ε ^ 2 ↔ klLowerBound ε ≤ x ∧ x ≤ klUpperBound ε`. -/
theorem klUnitRatio_le_iff {ε x : ℝ} (hx : 0 < x) :
    klUnitRatio x ≤ 2 * ε ^ 2 ↔ klLowerBound ε ≤ x ∧ x ≤ klUpperBound ε := by
  have ha : klLowerBound ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨klLowerBound_pos ε, klLowerBound_le_one ε⟩
  have hb : klUpperBound ε ∈ Set.Ici (1 : ℝ) := one_le_klUpperBound ε
  rcases le_total x 1 with hx1 | hx1 <;> constructor
  · intro hle; refine ⟨?_, hx1.trans hb⟩; by_contra hlt; linarith
      [klUnitRatio_strictAntiOn ⟨hx, hx1⟩ ha (lt_of_not_ge hlt), klUnitRatio_klLowerBound ε]
  · rintro ⟨h1, _⟩; rw [← klUnitRatio_klLowerBound ε]
    exact klUnitRatio_strictAntiOn.antitoneOn ha ⟨hx, hx1⟩ h1
  · intro hle; refine ⟨(klLowerBound_le_one ε).trans hx1, ?_⟩; by_contra hlt; linarith
      [klUnitRatio_strictMonoOn hb hx1 (lt_of_not_ge hlt), klUnitRatio_klUpperBound ε]
  · rintro ⟨_, h2⟩; rw [← klUnitRatio_klUpperBound ε]
    exact klUnitRatio_strictMonoOn.monotoneOn hx1 hb h2

/-- Covertness equivalence (`\eqref{barab}`, `\eqref{C_39}`):
$D(p_0 \| p_1) \le 2\varepsilon^2 \iff \bar{a} \le \lambda_1 / \lambda_0 \le \bar{b}$. -/
theorem klNullAlt_le_iff_bounds {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ) :
    (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal ≤ 2 * ε ^ 2 ↔
      klLowerBound ε ≤ willieVarAlt net q w_b / willieVarNull net ∧
        willieVarAlt net q w_b / willieVarNull net ≤ klUpperBound ε := by
  rw [toReal_klDiv_willieLawNull_willieLawAlt net hσ q w_b,
    ← inv_div (willieVarAlt net q w_b) (willieVarNull net), ← klUnitRatio_def]
  exact klUnitRatio_le_iff (div_pos (willieVarAlt_pos net hσ q w_b) (willieVarNull_pos net hσ))

/-- Gain-level reformulation of `\eqref{C_39}`:
$\sigma_{\mathrm{w}}^2 (\bar{a}-1) \le |t_{\mathrm{W}}\mathbf{w}_{\mathrm{b}}|^2 \le
\sigma_{\mathrm{w}}^2 (\bar{b}-1)$. -/
theorem klNullAlt_le_iff_gain_bounds {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ) :
    (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal ≤ 2 * ε ^ 2 ↔
      net.σW_sq * (klLowerBound ε - 1) ≤ ‖effectiveWillieGain net q w_b‖ ^ 2 ∧
        ‖effectiveWillieGain net q w_b‖ ^ 2 ≤ net.σW_sq * (klUpperBound ε - 1) := by
  rw [klNullAlt_le_iff_bounds net hσ q w_b ε, willieVarNull_def, willieVarAlt_def,
    le_div_iff₀ hσ, div_le_iff₀ hσ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Reverse-KL covertness equivalence (`(38)`):
$D(p_1 \| p_0) \le 2\varepsilon^2 \iff \bar{a} \le \lambda_0 / \lambda_1 \le \bar{b}$. -/
theorem klAltNull_le_iff_bounds {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ) :
    (klDiv (willieLawAlt net q w_b) (willieLawNull net)).toReal ≤ 2 * ε ^ 2 ↔
      klLowerBound ε ≤ willieVarNull net / willieVarAlt net q w_b ∧
        willieVarNull net / willieVarAlt net q w_b ≤ klUpperBound ε := by
  rw [toReal_klDiv_willieLawAlt_willieLawNull net hσ q w_b,
    ← inv_div (willieVarNull net) (willieVarAlt net q w_b), ← klUnitRatio_def]
  exact klUnitRatio_le_iff (div_pos (willieVarNull_pos net hσ) (willieVarAlt_pos net hσ q w_b))

/-- Strict inequality `klUnitRatio r < klUnitRatio r⁻¹` for all `1 < r`. -/
theorem klUnitRatio_lt_klUnitRatio_inv {r : ℝ} (hr : 1 < r) :
    klUnitRatio r < klUnitRatio r⁻¹ := by
  let h : ℝ → ℝ := fun t ↦ klUnitRatio t⁻¹ - klUnitRatio t
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc 1 r) :=
    continuousOn_id.inv₀ fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hcont : ContinuousOn h (Set.Icc 1 r) :=
    ((continuousOn_klUnitRatio (s := Set.Ioi 0) fun _ hx ↦ hx).comp hinv
      fun _ ht ↦ inv_pos.mpr (zero_lt_one.trans_le ht.1)).sub
      (continuousOn_klUnitRatio fun _ ht ↦ zero_lt_one.trans_le ht.1)
  have hderiv : ∀ c ∈ Set.Ioo 1 r, HasDerivAt h ((1 - c⁻¹) ^ 2) c := fun c hc ↦ by
    have hc0 : 0 < c := zero_lt_one.trans hc.1
    have h_eq : ∀ᶠ t in 𝓝 c, h t = t - t⁻¹ - 2 * Real.log t := by
      filter_upwards [eventually_gt_nhds hc0] with t _
      dsimp only [h]; rw [klUnitRatio_def, klUnitRatio_def, inv_inv, Real.log_inv]; ring
    exact (((hasDerivAt_id' c).sub (hasDerivAt_inv hc0.ne')).sub
      ((hasDerivAt_log hc0.ne').const_mul 2) |>.congr_deriv
      (by field_simp [hc0.ne']; ring)).congr_of_eventuallyEq h_eq
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun c ↦ (1 - c⁻¹) ^ 2) hr hcont hderiv
  have hpos : 0 < (1 - c⁻¹) ^ 2 := sq_pos_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hc.1))
  rw [show h 1 = 0 by simp [h], sub_zero] at hslope
  have hhr : 0 < h r := by simpa [hslope, lt_div_iff₀ (sub_pos.mpr hr)] using hpos
  dsimp only [h] at hhr; linarith

/-- Non-strict inequality `klUnitRatio r ≤ klUnitRatio r⁻¹` for all `1 ≤ r`. -/
theorem klUnitRatio_le_klUnitRatio_inv {r : ℝ} (hr : 1 ≤ r) :
    klUnitRatio r ≤ klUnitRatio r⁻¹ :=
  (eq_or_lt_of_le hr).elim (fun h ↦ by subst h; simp) fun h ↦ (klUnitRatio_lt_klUnitRatio_inv h).le

/-- Ordering $D(p_0 \| p_1) \le D(p_1 \| p_0)$ (`L1310–1313`) when `0 < net.σW_sq`. -/
theorem klDiv_null_alt_le_alt_null {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal ≤
      (klDiv (willieLawAlt net q w_b) (willieLawNull net)).toReal := by
  rw [toReal_klDiv_willieLawNull_willieLawAlt net hσ q w_b,
    toReal_klDiv_willieLawAlt_willieLawNull net hσ q w_b]
  simpa [klUnitRatio_def, inv_div] using klUnitRatio_le_klUnitRatio_inv
    ((one_le_div (willieVarNull_pos net hσ)).mpr (willieVarNull_le_willieVarAlt net q w_b))

/-- Strict ordering $D(p_0 \| p_1) < D(p_1 \| p_0)$ when `effectiveWillieGain net q w_b ≠ 0`. -/
theorem klDiv_null_alt_lt_alt_null {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N))
    (hgain : effectiveWillieGain net q w_b ≠ 0) :
    (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal <
      (klDiv (willieLawAlt net q w_b) (willieLawNull net)).toReal := by
  rw [toReal_klDiv_willieLawNull_willieLawAlt net hσ q w_b,
    toReal_klDiv_willieLawAlt_willieLawNull net hσ q w_b]
  simpa [klUnitRatio_def, inv_div] using klUnitRatio_lt_klUnitRatio_inv
    ((one_lt_div (willieVarNull_pos net hσ)).mpr (by
      rw [willieVarNull_def, willieVarAlt_def]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hgain)]))

/-- Strict level-set separation (`L1310–1313`): for all `0 < ε`, $\bar{a}^{-1} < \bar{b}$. -/
theorem inv_klLowerBound_lt_klUpperBound {ε : ℝ} (hε : 0 < ε) :
    (klLowerBound ε)⁻¹ < klUpperBound ε := by
  have hainv : 1 < (klLowerBound ε)⁻¹ :=
    one_lt_inv_iff₀.mpr ⟨klLowerBound_pos ε, (klLowerBound_lt_one_and_one_lt_klUpperBound hε).1⟩
  have hlt : klUnitRatio (klLowerBound ε)⁻¹ < klUnitRatio (klUpperBound ε) := by
    have h1 := klUnitRatio_lt_klUnitRatio_inv hainv
    rwa [inv_inv, klUnitRatio_klLowerBound, ← klUnitRatio_klUpperBound ε] at h1
  by_contra hle; linarith
    [klUnitRatio_strictMonoOn.monotoneOn (one_le_klUpperBound ε) hainv.le (not_lt.mp hle)]

/-- $D(p_1 \| p_0) \le 2\varepsilon^2 \implies D(p_0 \| p_1) \le 2\varepsilon^2$. -/
theorem klNullAlt_le_of_klAltNull_le {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) {ε : ℝ}
    (hkl : (klDiv (willieLawAlt net q w_b) (willieLawNull net)).toReal ≤ 2 * ε ^ 2) :
    (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal ≤ 2 * ε ^ 2 :=
  (klDiv_null_alt_le_alt_null net hσ q w_b).trans hkl

/-- Strict gap (`L1310–1313`): `klUpperBound ε > 1` satisfies $f(r)\le 2\varepsilon^2$
while $f(r^{-1}) > 2\varepsilon^2$. -/
theorem exists_ratio_klNullAlt_le_not_klAltNull_le {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 1 < r ∧ klUnitRatio r ≤ 2 * ε ^ 2 ∧ ¬ klUnitRatio r⁻¹ ≤ 2 * ε ^ 2 := by
  have hb := (klLowerBound_lt_one_and_one_lt_klUpperBound hε).2
  refine ⟨klUpperBound ε, hb, (klUnitRatio_klUpperBound ε).le, ?_⟩
  linarith [klUnitRatio_lt_klUnitRatio_inv hb, klUnitRatio_klUpperBound ε]

/-- Monotonicity of level-set bounds with respect to `0 ≤ ε₁ < ε₂` (`L1283`). -/
theorem klBounds_strictMono_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h12 : ε₁ < ε₂) :
    klLowerBound ε₂ < klLowerBound ε₁ ∧ klUpperBound ε₁ < klUpperBound ε₂ := by
  have hsq : 2 * ε₁ ^ 2 < 2 * ε₂ ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra hle; linarith [klUnitRatio_strictAntiOn.antitoneOn
      ⟨klLowerBound_pos ε₁, klLowerBound_le_one ε₁⟩
      ⟨klLowerBound_pos ε₂, klLowerBound_le_one ε₂⟩ (not_lt.mp hle),
      klUnitRatio_klLowerBound ε₁, klUnitRatio_klLowerBound ε₂]
  · by_contra hle; linarith [klUnitRatio_strictMonoOn.monotoneOn
      (one_le_klUpperBound ε₂) (one_le_klUpperBound ε₁) (not_lt.mp hle),
      klUnitRatio_klUpperBound ε₁, klUnitRatio_klUpperBound ε₂]

end KLLevelSets

end Papers.arxiv_2109_00324
