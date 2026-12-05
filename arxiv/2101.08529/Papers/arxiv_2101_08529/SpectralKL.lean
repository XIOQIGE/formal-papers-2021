module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08529.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Spectral Kullback-Leibler Information and Minimum-KL Exponential Tilting

Formalization of the spectral Kullback-Leibler information, basic spectral entropy properties,
moment-equation equivalence, and the minimum-KL exponential tilting theorem from Riccardo Gatto,
*Information theoretic results for stationary time series and the Gaussian-generalized von Mises
time series*:

- Properties of spectral Kullback-Leibler information and Shannon's spectral entropy (scale
  invariance, Gibbs' inequality, nonpositivity, and exact relation to classical circular entropy,
  together with a counterexample and repair for the printed circular-entropy identity).
- Equivalence between the rotation-matrix and complex-exponential moment equations for
  exponentially tilted spectral densities.
- Repaired minimum-KL theorem (using the shifted reference density in the normalizing constant
  and moment equations), together with the shift-invariant special case.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory Real Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

/-! ### Private measure-theoretic and integral helpers -/

private lemma le_pi_neg_pi : (-π : ℝ) ≤ π := by
  linarith [pi_pos]

private lemma isFiniteMeasure_restrict_Ioc :
    IsFiniteMeasure (volume.restrict (Ioc (-π) π)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma spectralMeasure_eq_iff_ae_eq {σ : ℝ} {f g : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hg : IsSpectralDensity σ g) :
    spectralMeasure f = spectralMeasure g ↔ f =ᵐ[volume.restrict (Ioc (-π) π)] g := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (-π) π)) := isFiniteMeasure_restrict_Ioc
  constructor
  · intro h
    have hrf := Measure.rnDeriv_withDensity (volume.restrict (Ioc (-π) π))
      hf.measurable.ennreal_ofReal
    have hrg := Measure.rnDeriv_withDensity (volume.restrict (Ioc (-π) π))
      hg.measurable.ennreal_ofReal
    rw [spectralMeasure_def, spectralMeasure_def] at h
    rw [h] at hrf
    filter_upwards [hrf, hrg] with θ hθf hθg
    have heq : ENNReal.ofReal (f θ) = ENNReal.ofReal (g θ) := hθf.symm.trans hθg
    exact (ENNReal.ofReal_eq_ofReal_iff (hf.nonneg θ) (hg.nonneg θ)).1 heq
  · intro h
    rw [spectralMeasure_def, spectralMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [h] with θ hθ
    rw [hθ]

private lemma spectralMeasure_eq_withDensity_div {σ : ℝ} {f g : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hg : IsSpectralDensity σ g)
    (hac : spectralMeasure f ≪ spectralMeasure g) :
    spectralMeasure f =
      (spectralMeasure g).withDensity (fun θ => ENNReal.ofReal (f θ / g θ)) := by
  set μ : Measure ℝ := volume.restrict (Ioc (-π) π)
  have hzero_g : spectralMeasure g {θ | g θ = 0} = 0 := by
    have hs : MeasurableSet {θ | g θ = 0} := hg.measurable (measurableSet_singleton 0)
    rw [spectralMeasure_def, withDensity_apply _ hs]
    refine (setLIntegral_eq_zero_iff hs (hg.measurable.ennreal_ofReal)).2 ?_
    filter_upwards with θ hθ
    simp [Set.mem_ofPred_eq.mp hθ]
  have hzero_f : spectralMeasure f {θ | g θ = 0} = 0 := hac hzero_g
  have hae_zero : ∀ᵐ θ ∂μ, g θ = 0 → f θ = 0 := by
    have hs : MeasurableSet {θ | g θ = 0} := hg.measurable (measurableSet_singleton 0)
    rw [spectralMeasure_def, withDensity_apply _ hs] at hzero_f
    have h := (setLIntegral_eq_zero_iff hs (hf.measurable.ennreal_ofReal)).1 hzero_f
    filter_upwards [h] with θ hθ hgz
    have h0 : ENNReal.ofReal (f θ) = 0 := hθ hgz
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0) (hf.nonneg θ)
  have hdiv_meas : Measurable fun θ => ENNReal.ofReal (f θ / g θ) :=
    (hf.measurable.div hg.measurable).ennreal_ofReal
  ext s hs
  rw [withDensity_apply _ hs, spectralMeasure_def, spectralMeasure_def, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul (volume.restrict (Ioc (-π) π))
      hg.measurable.ennreal_ofReal hdiv_meas hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hae_zero] with θ hθ _
  simp only [Pi.mul_apply]
  by_cases hgz : g θ = 0
  · simp [hgz, hθ hgz]
  · rw [← ENNReal.ofReal_mul (hg.nonneg θ), mul_div_cancel₀ _ hgz]

private lemma llr_spectralMeasure_ae_eq {σ : ℝ} {f g : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hg : IsSpectralDensity σ g)
    (hac : spectralMeasure f ≪ spectralMeasure g) :
    MeasureTheory.llr (spectralMeasure f) (spectralMeasure g) =ᵐ[spectralMeasure f]
      fun θ => Real.log (f θ / g θ) := by
  have : IsFiniteMeasure (spectralMeasure g) := isFiniteMeasure_spectralMeasure hg
  have hwd := spectralMeasure_eq_withDensity_div hf hg hac
  have hrn : (spectralMeasure f).rnDeriv (spectralMeasure g) =ᵐ[spectralMeasure g]
      fun θ => ENNReal.ofReal (f θ / g θ) := by
    conv_lhs => rw [hwd]
    exact Measure.rnDeriv_withDensity (spectralMeasure g)
      (hf.measurable.div hg.measurable).ennreal_ofReal
  filter_upwards [hac.ae_le hrn] with θ hθ
  rw [MeasureTheory.llr_def]
  dsimp only
  rw [hθ, ENNReal.toReal_ofReal (div_nonneg (hf.nonneg θ) (hg.nonneg θ))]

private lemma integrable_spectralMeasure_iff {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) {φ : ℝ → ℝ} :
    Integrable φ (spectralMeasure f) ↔
      IntegrableOn (fun θ => φ θ * f θ) (Ioc (-π) π) volume := by
  rw [spectralMeasure_def, IntegrableOn,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hf.measurable.aemeasurable
      (Filter.Eventually.of_forall hf.nonneg)]
  simp only [smul_eq_mul, mul_comm]

private lemma integral_spectralMeasure_eq {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (φ : ℝ → ℝ) :
    ∫ θ, φ θ ∂(spectralMeasure f) = ∫ θ in -π..π, φ θ * f θ := by
  rw [spectralMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hf.measurable.aemeasurable
      (Filter.Eventually.of_forall hf.nonneg),
    intervalIntegral.integral_of_le le_pi_neg_pi]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp [smul_eq_mul, mul_comm]

/-! ### Part A: Spectral Kullback-Leibler Information and Entropy -/

/-- Scale invariance of spectral Kullback-Leibler information:
`I(σ² f₁ | σ² g₁) = σ² I(f₁ | g₁)`. -/
theorem spectralKL_scale {σ : ℝ} (hσ : 0 < σ) {f₁ g₁ : ℝ → ℝ}
    (hf : IsCircularDensity f₁) (hg : IsCircularDensity g₁) :
    spectralKL (fun θ => σ ^ 2 * f₁ θ) (fun θ => σ ^ 2 * g₁ θ) =
      ENNReal.ofReal (σ ^ 2) * spectralKL f₁ g₁ := by
  have : IsFiniteMeasure (spectralMeasure f₁) := isFiniteMeasure_spectralMeasure hf
  have : IsFiniteMeasure (spectralMeasure g₁) := isFiniteMeasure_spectralMeasure hg
  let c : ℝ≥0 := ⟨σ ^ 2, pow_nonneg hσ.le 2⟩
  have hc : ENNReal.ofReal (σ ^ 2) = (c : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hσ.le 2)]
    rfl
  rw [spectralKL_def, spectralKL_def, spectralMeasure_smul (pow_nonneg hσ.le 2),
    spectralMeasure_smul (pow_nonneg hσ.le 2), hc, Measure.coe_nnreal_smul,
    Measure.coe_nnreal_smul, InformationTheory.klDiv_smul_same c]

/-- Gibbs' inequality characterization: the spectral Kullback-Leibler information between two
spectral densities of equal mass `σ ^ 2` vanishes if and only if they agree a.e. on `(-π, π]`. -/
theorem spectralKL_eq_zero_iff {σ : ℝ} {f g : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hg : IsSpectralDensity σ g) :
    spectralKL f g = 0 ↔ f =ᵐ[volume.restrict (Ioc (-π) π)] g := by
  have : IsFiniteMeasure (spectralMeasure f) := isFiniteMeasure_spectralMeasure hf
  have : IsFiniteMeasure (spectralMeasure g) := isFiniteMeasure_spectralMeasure hg
  rw [spectralKL_def, InformationTheory.klDiv_eq_zero_iff, spectralMeasure_eq_iff_ae_eq hf hg]

/-- When the spectral Kullback-Leibler information is finite, its real value equals the classical
interval integral `∫_{-π}^{π} log(f(θ) / g(θ)) f(θ) dθ`. -/
theorem toReal_spectralKL_eq_integral {σ : ℝ} {f g : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hg : IsSpectralDensity σ g)
    (hfin : spectralKL f g ≠ ⊤) :
    (spectralKL f g).toReal = ∫ θ in -π..π, Real.log (f θ / g θ) * f θ := by
  have : IsFiniteMeasure (spectralMeasure f) := isFiniteMeasure_spectralMeasure hf
  have : IsFiniteMeasure (spectralMeasure g) := isFiniteMeasure_spectralMeasure hg
  rw [spectralKL_def] at hfin ⊢
  obtain ⟨hac, _⟩ := InformationTheory.klDiv_ne_top_iff.1 hfin
  have hmass : spectralMeasure f univ = spectralMeasure g univ := by
    rw [spectralMeasure_univ hf, spectralMeasure_univ hg]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac hmass,
    integral_congr_ae (llr_spectralMeasure_ae_eq hf hg hac),
    integral_spectralMeasure_eq hf]

private lemma intervalIntegrable_log_div_mul_of_ne_top {σ : ℝ} {f g : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hg : IsSpectralDensity σ g)
    (hfin : spectralKL f g ≠ ⊤) :
    IntervalIntegrable (fun θ => Real.log (f θ / g θ) * f θ) volume (-π) π := by
  rw [spectralKL_def] at hfin
  obtain ⟨hac, hint⟩ := InformationTheory.klDiv_ne_top_iff.1 hfin
  have hint' : Integrable (fun θ => Real.log (f θ / g θ)) (spectralMeasure f) :=
    hint.congr (llr_spectralMeasure_ae_eq hf hg hac)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le le_pi_neg_pi).2
    ((integrable_spectralMeasure_iff hf).1 hint')

/-- Shannon's spectral entropy equals the negated spectral Kullback-Leibler information with
respect to the uniform spectral density `u_σ`. -/
theorem spectralEntropy_eq_neg_toReal_spectralKL {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hfin : spectralKL f (uniformSpectralDensity σ) ≠ ⊤) :
    spectralEntropy σ f = -(spectralKL f (uniformSpectralDensity σ)).toReal := by
  rw [spectralEntropy_def,
    toReal_spectralKL_eq_integral hf (isSpectralDensity_uniform hf.sigma_pos) hfin]
  simp only [uniformSpectralDensity_apply]

/-- Scaling identity for Shannon's spectral entropy in terms of the normalized circular density
`f₁ = σ⁻² f`. -/
theorem spectralEntropy_eq_neg_sq_mul_toReal_spectralKL {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hfin : spectralKL f (uniformSpectralDensity σ) ≠ ⊤) :
    spectralEntropy σ f =
      -(σ ^ 2) *
        (spectralKL (fun θ => (σ ^ 2)⁻¹ * f θ) (uniformSpectralDensity 1)).toReal := by
  rw [spectralEntropy_eq_neg_toReal_spectralKL hf hfin]
  have hf_eq : f = fun θ => σ ^ 2 * ((σ ^ 2)⁻¹ * f θ) := funext fun θ => by
    rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (ne_of_gt hf.sigma_pos))]
  have hu_eq : uniformSpectralDensity σ = fun θ => σ ^ 2 * uniformSpectralDensity 1 θ :=
    funext fun θ => uniformSpectralDensity_scale σ θ
  have hscale := spectralKL_scale hf.sigma_pos hf.normalize (isSpectralDensity_uniform zero_lt_one)
  rw [← hf_eq, ← hu_eq] at hscale
  rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg σ)]
  ring

/-- Nonpositivity of Shannon's spectral entropy (`S(f_σ) ≤ 0`). -/
theorem spectralEntropy_nonpos {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hfin : spectralKL f (uniformSpectralDensity σ) ≠ ⊤) :
    spectralEntropy σ f ≤ 0 := by
  rw [spectralEntropy_eq_neg_toReal_spectralKL hf hfin]
  exact neg_nonpos.2 ENNReal.toReal_nonneg

/-- Shannon's spectral entropy vanishes if and only if the spectral density agrees a.e. with the
uniform spectral density `u_σ` on `(-π, π]`. -/
theorem spectralEntropy_eq_zero_iff {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hfin : spectralKL f (uniformSpectralDensity σ) ≠ ⊤) :
    spectralEntropy σ f = 0 ↔ f =ᵐ[volume.restrict (Ioc (-π) π)] uniformSpectralDensity σ := by
  rw [spectralEntropy_eq_neg_toReal_spectralKL hf hfin, neg_eq_zero,
    ENNReal.toReal_eq_zero_iff]
  simp only [hfin, or_false]
  exact spectralKL_eq_zero_iff hf (isSpectralDensity_uniform hf.sigma_pos)

/-- Counterexample refuting the printed identity
`-∫_{-π}^{π} log(f₁(θ)) f₁(θ) dθ = -(2π)⁻¹ - I(f₁ | u₁)` at the uniform circular density
`f₁ = u₁`: the left-hand side equals `log(2π) > 0` whereas the right-hand side equals
`-(2π)⁻¹ < 0`. -/
theorem classicalCircularEntropy_paper_formula_counterexample :
    let f₁ := uniformSpectralDensity 1;
    (-∫ θ in -π..π, Real.log (f₁ θ) * f₁ θ) ≠
      -(2 * π)⁻¹ - (spectralKL f₁ (uniformSpectralDensity 1)).toReal := by
  dsimp only
  have hu : IsCircularDensity (uniformSpectralDensity 1) := isSpectralDensity_uniform zero_lt_one
  have hkl : spectralKL (uniformSpectralDensity 1) (uniformSpectralDensity 1) = 0 :=
    (spectralKL_eq_zero_iff hu hu).2 Filter.EventuallyEq.rfl
  rw [hkl, ENNReal.toReal_zero, sub_zero]
  have hlhs :
      -∫ θ in -π..π, Real.log (uniformSpectralDensity 1 θ) * uniformSpectralDensity 1 θ =
        Real.log (2 * π) := by
    simp only [uniformSpectralDensity_apply, one_pow, one_div]
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.log_inv]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hlen : π - -π = 2 * π := by ring
    rw [hlen]
    field_simp [hpi]
  rw [hlhs]
  have hpos : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hneg : -(2 * π)⁻¹ < 0 := neg_lt_zero.2 (by positivity)
  linarith

/-- Corrected identity for classical circular Shannon entropy:
`-∫_{-π}^{π} log(f₁(θ)) f₁(θ) dθ = log(2π) - I(f₁ | u₁)`. -/
theorem classicalCircularEntropy_eq_log_two_pi_sub_kl {f₁ : ℝ → ℝ}
    (hf : IsCircularDensity f₁) (hfin : spectralKL f₁ (uniformSpectralDensity 1) ≠ ⊤) :
    -∫ θ in -π..π, Real.log (f₁ θ) * f₁ θ =
      Real.log (2 * π) - (spectralKL f₁ (uniformSpectralDensity 1)).toReal := by
  have hu : IsCircularDensity (uniformSpectralDensity 1) := isSpectralDensity_uniform zero_lt_one
  have hkl := toReal_spectralKL_eq_integral hf hu hfin
  have hint_kl := intervalIntegrable_log_div_mul_of_ne_top hf hu hfin
  have hint_const : IntervalIntegrable (fun θ => Real.log (2 * π) * f₁ θ) volume (-π) π :=
    hf.intervalIntegrable.const_mul (Real.log (2 * π))
  have hpt : ∀ θ : ℝ,
      Real.log (f₁ θ) * f₁ θ =
        Real.log (f₁ θ / uniformSpectralDensity 1 θ) * f₁ θ - Real.log (2 * π) * f₁ θ := by
    intro θ
    by_cases h0 : f₁ θ = 0
    · simp [h0]
    · have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      simp only [uniformSpectralDensity_apply, one_pow, div_div_eq_mul_div, div_one]
      rw [Real.log_mul h0 hpi]
      ring
  have hint_eq :
      (∫ θ in -π..π, Real.log (f₁ θ) * f₁ θ) =
        (∫ θ in -π..π, Real.log (f₁ θ / uniformSpectralDensity 1 θ) * f₁ θ) -
          ∫ θ in -π..π, Real.log (2 * π) * f₁ θ := by
    rw [← intervalIntegral.integral_sub hint_kl hint_const]
    exact intervalIntegral.integral_congr fun θ _ => hpt θ
  have hconst_val : ∫ θ in -π..π, Real.log (2 * π) * f₁ θ = Real.log (2 * π) := by
    rw [intervalIntegral.integral_const_mul, hf.integral_eq, one_pow, mul_one]
  rw [hint_eq, ← hkl, hconst_val]
  ring

/-! ### Part B: Moment Equation Equivalence for Exponentially Tilted Densities -/

/-- Exact autocovariance function of the repaired exponential tilt `expTiltDensity` at any
nonnegative lag `r : ℕ`, expressed in complex-exponential form. -/
theorem acvfOfSpectral_expTiltDensity {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) (r : ℕ) :
    acvfOfSpectral (expTiltDensity σ hk μ κ h₁) r =
      (σ ^ 2 : ℂ) * Complex.exp ((r : ℂ) * (μ ⟨0, by omega⟩ : ℂ) * Complex.I) *
        ((gvmA r (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)) : ℂ) +
         (gvmB r (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)) : ℂ) * Complex.I) := by
  set μ₀ : ℝ := μ ⟨0, by omega⟩
  set h₁' : ℝ → ℝ := fun u => h₁ (u + μ₀)
  set G₀ : ℝ := gvmG 0 (gvmDelta μ) κ h₁'
  have hp := isSpectralDensity_expTiltDensity hσ hk μ κ hh
  have hh' : IsCircularDensity h₁' := isCircularDensity_shift hh μ₀
  have hG₀ : 0 < G₀ := gvmG_zero_pos _ _ hh'
  rw [acvfOfSpectral_def]
  have hper : Function.Periodic
      (fun θ : ℝ => Complex.exp (((r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
        (expTiltDensity σ hk μ κ h₁ θ : ℂ))
      (2 * π) := fun θ => by
    dsimp only
    have hexp : Complex.exp (((r : ℤ) : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [show ((r : ℤ) : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
          ((r : ℤ) : ℂ) * (θ : ℂ) * Complex.I + (r : ℕ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [hexp, hp.periodic θ]
  have hshift := hper.intervalIntegral_add_eq (-π) μ₀
  have h1 : -π + 2 * π = π := by ring
  rw [h1] at hshift
  rw [hshift]
  have hsub :
      (∫ θ in μ₀..(μ₀ + 2 * π),
          Complex.exp (((r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
            (expTiltDensity σ hk μ κ h₁ θ : ℂ)) =
        ∫ u in (0 : ℝ)..(2 * π),
          Complex.exp (((r : ℤ) : ℂ) * ((u + μ₀ : ℝ) : ℂ) * Complex.I) *
            (expTiltDensity σ hk μ κ h₁ (u + μ₀) : ℂ) := by
    have := intervalIntegral.integral_comp_add_right
      (f := fun θ : ℝ => Complex.exp (((r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
        (expTiltDensity σ hk μ κ h₁ θ : ℂ))
      (a := 0) (b := 2 * π) (d := μ₀)
    simpa [zero_add, add_comm] using this.symm
  rw [hsub]
  have hrew :
      (∫ u in (0 : ℝ)..(2 * π),
          Complex.exp (((r : ℤ) : ℂ) * ((u + μ₀ : ℝ) : ℂ) * Complex.I) *
            (expTiltDensity σ hk μ κ h₁ (u + μ₀) : ℂ)) =
        ((σ ^ 2 : ℂ) * ((G₀⁻¹ : ℝ) : ℂ) * Complex.exp ((r : ℂ) * (μ₀ : ℂ) * Complex.I)) *
          ∫ u in (0 : ℝ)..(2 * π),
            Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I) *
              ((Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁' u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [expTiltDensity_def, ← gvmExponent_gvmDelta_sub hk μ κ, add_sub_cancel_right]
    have hexp :
        Complex.exp (((r : ℤ) : ℂ) * ((u + μ₀ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((r : ℂ) * (μ₀ : ℂ) * Complex.I) *
            Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    dsimp only [h₁', G₀]
    push_cast
    ring
  rw [hrew]
  have hint_cos : IntervalIntegrable
      (fun u : ℝ => Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁' u)
      volume 0 (2 * π) := by
    have hcont : Continuous fun u : ℝ =>
        Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_gvmExponent (gvmDelta μ) κ))
    exact hh'.intervalIntegrable_zero_two_pi.continuousOn_mul hcont.continuousOn
  have hint_sin : IntervalIntegrable
      (fun u : ℝ => Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁' u)
      volume 0 (2 * π) := by
    have hcont : Continuous fun u : ℝ =>
        Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_gvmExponent (gvmDelta μ) κ))
    exact hh'.intervalIntegrable_zero_two_pi.continuousOn_mul hcont.continuousOn
  have hint_cos_c : IntervalIntegrable
      (fun u : ℝ => ((Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) *
        h₁' u : ℝ) : ℂ)) volume 0 (2 * π) :=
    ⟨Complex.ofRealCLM.integrable_comp hint_cos.1, Complex.ofRealCLM.integrable_comp hint_cos.2⟩
  have hint_sin_c : IntervalIntegrable
      (fun u : ℝ => ((Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) *
        h₁' u : ℝ) : ℂ)) volume 0 (2 * π) :=
    ⟨Complex.ofRealCLM.integrable_comp hint_sin.1, Complex.ofRealCLM.integrable_comp hint_sin.2⟩
  have hsplit :
      (∫ u in (0 : ℝ)..2 * π,
          Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I) *
            ((Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁' u : ℝ) : ℂ)) =
        (gvmG r (gvmDelta μ) κ h₁' : ℂ) + (gvmH r (gvmDelta μ) κ h₁' : ℂ) * Complex.I := by
    have hpt : ∀ u : ℝ,
        Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I) *
          ((Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁' u : ℝ) : ℂ) =
        ((Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁' u : ℝ) : ℂ) +
        ((Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁' u : ℝ) : ℂ) *
          Complex.I := fun u => by
      have harg : (r : ℂ) * (u : ℂ) * Complex.I = (((r : ℝ) * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    rw [intervalIntegral.integral_congr fun u _ => hpt u,
      intervalIntegral.integral_add hint_cos_c (hint_sin_c.mul_const Complex.I),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, gvmG_def, gvmH_def]
  rw [hsplit, gvmA_def, gvmB_def]
  have hG₀' : (gvmG 0 (gvmDelta μ) κ h₁' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hG₀)
  dsimp only [G₀]
  push_cast
  field_simp [hG₀']

/-- Equivalence between the rotation-matrix moment equation and the complex-exponential moment
equation. -/
theorem rotMatrix_eq_iff_complex_exp (σ r μ₁ A B : ℝ) (ψ_r : ℂ) :
    ![ψ_r.re, ψ_r.im] = σ ^ 2 • (rotMatrix (r * μ₁)).mulVec ![A, B] ↔
      ψ_r = (σ ^ 2 : ℂ) * Complex.exp ((r : ℂ) * (μ₁ : ℂ) * Complex.I) *
        ((A : ℂ) + (B : ℂ) * Complex.I) := by
  have harg : (r : ℂ) * (μ₁ : ℂ) * Complex.I = ((r * μ₁ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hre :
      ((σ ^ 2 : ℂ) * Complex.exp ((r : ℂ) * (μ₁ : ℂ) * Complex.I) *
          ((A : ℂ) + (B : ℂ) * Complex.I)).re =
        σ ^ 2 * (Real.cos (r * μ₁) * A - Real.sin (r * μ₁) * B) := by
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him :
      ((σ ^ 2 : ℂ) * Complex.exp ((r : ℂ) * (μ₁ : ℂ) * Complex.I) *
          ((A : ℂ) + (B : ℂ) * Complex.I)).im =
        σ ^ 2 * (Real.sin (r * μ₁) * A + Real.cos (r * μ₁) * B) := by
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  constructor
  · intro h
    apply Complex.ext
    · have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, rotMatrix_mulVec_0] at h0
      rw [h0, hre]
    · have h1 := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        rotMatrix_mulVec_1] at h1
      rw [h1, him]
  · intro h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        rotMatrix_mulVec_0]
      rw [h, hre]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
        smul_eq_mul, rotMatrix_mulVec_1]
      rw [h, him]

/-- The repaired exponential tilt `expTiltDensity` satisfies the `r`-th autocovariance constraint
`C_r` if and only if the parameters `(μ, κ)` satisfy the repaired rotation-matrix equation. -/
theorem satisfiesConstraint_expTiltDensity_iff {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) (r : ℕ) (ψ_r : ℂ) :
    SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) r ψ_r ↔
      ![ψ_r.re, ψ_r.im] =
        σ ^ 2 • (rotMatrix ((r : ℝ) * μ ⟨0, by omega⟩)).mulVec
          ![gvmA r (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)),
            gvmB r (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩))] := by
  rw [satisfiesConstraint_def, acvfOfSpectral_expTiltDensity hσ hk μ κ hh r, eq_comm,
    rotMatrix_eq_iff_complex_exp]
  simp

/-! ### Part C: Repaired Minimum-KL Theorem -/

private lemma expTilt_weight_pos {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ)
    {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) (θ : ℝ) :
    0 < (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
      Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) := by
  have hG : 0 < gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)) :=
    gvmG_zero_pos _ _ (isCircularDensity_shift hh _)
  positivity

private lemma spectralMeasure_expTiltDensity_eq_withDensity {σ : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) :
    spectralMeasure (expTiltDensity σ hk μ κ h₁) =
      (spectralMeasure (fun θ => σ ^ 2 * h₁ θ)).withDensity
        (fun θ => ENNReal.ofReal
          ((gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
            Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))))) := by
  have hw_cont : Continuous fun θ : ℝ =>
      (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
        Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) := by
    fun_prop
  ext s hs
  rw [withDensity_apply _ hs, spectralMeasure_def, spectralMeasure_def, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul (volume.restrict (Ioc (-π) π))
      (hh.measurable.const_mul (σ ^ 2)).ennreal_ofReal hw_cont.measurable.ennreal_ofReal hs]
  refine setLIntegral_congr_fun hs fun θ _ => ?_
  simp only [Pi.mul_apply]
  rw [expTiltDensity_def, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg σ) (hh.nonneg θ))]
  congr 1
  ring

private lemma spectralMeasure_ref_eq_withDensity_expTilt {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) :
    spectralMeasure (fun θ => σ ^ 2 * h₁ θ) =
      (spectralMeasure (expTiltDensity σ hk μ κ h₁)).withDensity
        (fun θ => ENNReal.ofReal
          (((gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
            Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))))⁻¹)) := by
  have hw_cont : Continuous fun θ : ℝ =>
      ((gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
        Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))))⁻¹ := by
    have hc : Continuous fun θ : ℝ =>
        (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
          Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) := by
      fun_prop
    exact hc.inv₀ fun θ => ne_of_gt (expTilt_weight_pos hk μ κ hh θ)
  have hp := isSpectralDensity_expTiltDensity hσ hk μ κ hh
  ext s hs
  rw [withDensity_apply _ hs, spectralMeasure_def, spectralMeasure_def, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul (volume.restrict (Ioc (-π) π))
      hp.measurable.ennreal_ofReal hw_cont.measurable.ennreal_ofReal hs]
  refine setLIntegral_congr_fun hs fun θ _ => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hp.nonneg θ), expTiltDensity_def]
  congr 1
  have hG : gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)) ≠ 0 :=
    ne_of_gt (gvmG_zero_pos _ _ (isCircularDensity_shift hh _))
  have hne : (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
      Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) ≠ 0 :=
    ne_of_gt (expTilt_weight_pos hk μ κ hh θ)
  field_simp [hne, hG]

private lemma integral_log_expTiltWeight_mul {σ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ g : ℝ → ℝ} (hh : IsCircularDensity h₁) (hg : IsSpectralDensity σ g)
    (ψ : Fin k → ℂ) (hgC : ∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ r)) :
    ∫ θ in -π..π,
        Real.log ((gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
          Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))) * g θ =
      -σ ^ 2 * Real.log (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩))) +
        ∑ r : Fin k,
          κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
            (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r)) := by
  set G₀ : ℝ := gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩))
  have hG₀ : 0 < G₀ := gvmG_zero_pos _ _ (isCircularDensity_shift hh _)
  have hlog : ∀ θ : ℝ,
      Real.log (G₀⁻¹ * Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))) *
          g θ =
        (-Real.log G₀) * g θ +
          ∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)) * g θ := fun θ => by
    rw [Real.log_mul (inv_ne_zero (ne_of_gt hG₀)) (ne_of_gt (Real.exp_pos _)),
      Real.log_inv, Real.log_exp, add_mul, Finset.sum_mul]
  rw [intervalIntegral.integral_congr fun θ _ => hlog θ]
  have hint1 : IntervalIntegrable (fun θ => (-Real.log G₀) * g θ) volume (-π) π :=
    hg.intervalIntegrable.const_mul _
  have hint_term : ∀ j : Fin k,
      IntervalIntegrable (fun θ => κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)) * g θ)
        volume (-π) π := fun j => by
    have hcont : Continuous fun θ : ℝ => κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)) := by
      fun_prop
    exact hg.intervalIntegrable.continuousOn_mul hcont.continuousOn
  have hint2 : IntervalIntegrable
      (fun θ => ∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)) * g θ)
      volume (-π) π :=
    ⟨integrable_finsetSum Finset.univ fun j _ => (hint_term j).1,
      integrable_finsetSum Finset.univ fun j _ => (hint_term j).2⟩
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    hg.integral_eq, intervalIntegral.integral_finsetSum fun j _ => hint_term j]
  have hterm_eq : ∀ r : Fin k,
      (∫ θ in -π..π, κ r * Real.cos (((r.1 : ℝ) + 1) * (θ - μ r)) * g θ) =
        κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
          (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r)) := by
    intro r
    have hcos_int : IntervalIntegrable
        (fun θ => Real.cos (((r.1 : ℝ) + 1) * θ) * g θ) volume (-π) π := by
      have hcont : Continuous fun θ : ℝ => Real.cos (((r.1 : ℝ) + 1) * θ) := by fun_prop
      exact hg.intervalIntegrable.continuousOn_mul hcont.continuousOn
    have hsin_int : IntervalIntegrable
        (fun θ => Real.sin (((r.1 : ℝ) + 1) * θ) * g θ) volume (-π) π := by
      have hcont : Continuous fun θ : ℝ => Real.sin (((r.1 : ℝ) + 1) * θ) := by fun_prop
      exact hg.intervalIntegrable.continuousOn_mul hcont.continuousOn
    have hpt : ∀ θ : ℝ,
        κ r * Real.cos (((r.1 : ℝ) + 1) * (θ - μ r)) * g θ =
          κ r * (Real.cos (((r.1 : ℝ) + 1) * μ r) *
              (Real.cos (((r.1 : ℝ) + 1) * θ) * g θ) +
            Real.sin (((r.1 : ℝ) + 1) * μ r) *
              (Real.sin (((r.1 : ℝ) + 1) * θ) * g θ)) := fun θ => by
      rw [mul_sub, Real.cos_sub]
      ring
    rw [intervalIntegral.integral_congr fun θ _ => hpt θ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    obtain ⟨hre, him⟩ := (satisfiesConstraint_iff_re_im hg (r.1 + 1) (ψ r)).1 (hgC r)
    push_cast at hre him
    rw [hre, him]
    ring
  simp_rw [hterm_eq]
  ring

private lemma spectralKL_expTilt_decomp {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ g : ℝ → ℝ} (hh : IsCircularDensity h₁) (hg : IsSpectralDensity σ g) :
    (spectralKL g (fun θ => σ ^ 2 * h₁ θ) ≠ ⊤ ↔
      spectralKL g (expTiltDensity σ hk μ κ h₁) ≠ ⊤) ∧
    (spectralKL g (fun θ => σ ^ 2 * h₁ θ) ≠ ⊤ →
      (spectralKL g (fun θ => σ ^ 2 * h₁ θ)).toReal =
        (spectralKL g (expTiltDensity σ hk μ κ h₁)).toReal +
          ∫ θ in -π..π,
            Real.log ((gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
              Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))) * g θ) := by
  set h_σ : ℝ → ℝ := fun θ => σ ^ 2 * h₁ θ
  set p : ℝ → ℝ := expTiltDensity σ hk μ κ h₁
  set w : ℝ → ℝ := fun θ =>
    (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
      Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))
  have hh_σ : IsSpectralDensity σ h_σ := hh.scale hσ
  have hp : IsSpectralDensity σ p := isSpectralDensity_expTiltDensity hσ hk μ κ hh
  have hw_pos : ∀ θ, 0 < w θ := fun θ => expTilt_weight_pos hk μ κ hh θ
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  have hlogw_cont : Continuous fun θ => Real.log (w θ) :=
    hw_cont.log fun θ => ne_of_gt (hw_pos θ)
  have hlogw_int_g : Integrable (fun θ => Real.log (w θ)) (spectralMeasure g) := by
    rw [integrable_spectralMeasure_iff hg]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le le_pi_neg_pi).1
      (hg.intervalIntegrable.continuousOn_mul hlogw_cont.continuousOn)
  have hac_ph : spectralMeasure p ≪ spectralMeasure h_σ := by
    rw [spectralMeasure_expTiltDensity_eq_withDensity hk μ κ hh]
    exact withDensity_absolutelyContinuous _ _
  have hac_hp : spectralMeasure h_σ ≪ spectralMeasure p := by
    rw [spectralMeasure_ref_eq_withDensity_expTilt hσ hk μ κ hh]
    exact withDensity_absolutelyContinuous _ _
  have hae_rel : ∀ (hac : spectralMeasure g ≪ spectralMeasure h_σ),
      MeasureTheory.llr (spectralMeasure g) (spectralMeasure h_σ) =ᵐ[spectralMeasure g]
        fun θ => MeasureTheory.llr (spectralMeasure g) (spectralMeasure p) θ + Real.log (w θ) := by
    intro hac
    have hac_gp : spectralMeasure g ≪ spectralMeasure p := hac.trans hac_hp
    have hzero_g : spectralMeasure g {θ | g θ = 0} = 0 := by
      have hs : MeasurableSet {θ | g θ = 0} := hg.measurable (measurableSet_singleton 0)
      rw [spectralMeasure_def, withDensity_apply _ hs]
      refine (setLIntegral_eq_zero_iff hs hg.measurable.ennreal_ofReal).2 ?_
      filter_upwards with θ hθ
      simp [Set.mem_ofPred_eq.mp hθ]
    have hzero_h : spectralMeasure h_σ {θ | h_σ θ = 0} = 0 := by
      have hs : MeasurableSet {θ | h_σ θ = 0} := hh_σ.measurable (measurableSet_singleton 0)
      rw [spectralMeasure_def, withDensity_apply _ hs]
      refine (setLIntegral_eq_zero_iff hs hh_σ.measurable.ennreal_ofReal).2 ?_
      filter_upwards with θ hθ
      simp [Set.mem_ofPred_eq.mp hθ]
    have hpos_g : ∀ᵐ θ ∂(spectralMeasure g), g θ ≠ 0 := by
      rw [ae_iff]; simpa using hzero_g
    have hpos_h : ∀ᵐ θ ∂(spectralMeasure g), h_σ θ ≠ 0 := by
      rw [ae_iff]; simpa using hac hzero_h
    filter_upwards [llr_spectralMeasure_ae_eq hg hh_σ hac,
      llr_spectralMeasure_ae_eq hg hp hac_gp, hpos_g, hpos_h] with θ h1 h2 hg_ne hh_ne
    rw [h1, h2]
    have hp_eq : p θ = w θ * h_σ θ := by
      dsimp only [p, w, h_σ]
      rw [expTiltDensity_def]
    have hdiv : g θ / h_σ θ = (g θ / p θ) * w θ := by
      rw [hp_eq]
      have h1' : w θ ≠ 0 := ne_of_gt (hw_pos θ)
      field_simp [h1', hh_ne]
    have hgp_ne : g θ / p θ ≠ 0 :=
      div_ne_zero hg_ne (by rw [hp_eq]; exact mul_ne_zero (ne_of_gt (hw_pos θ)) hh_ne)
    rw [hdiv, Real.log_mul hgp_ne (ne_of_gt (hw_pos θ))]
  have hiff : spectralKL g h_σ ≠ ⊤ ↔ spectralKL g p ≠ ⊤ := by
    rw [spectralKL_def, spectralKL_def, InformationTheory.klDiv_ne_top_iff,
      InformationTheory.klDiv_ne_top_iff]
    constructor
    · rintro ⟨hac, hint⟩
      refine ⟨hac.trans hac_hp, ?_⟩
      have hsub : MeasureTheory.llr (spectralMeasure g) (spectralMeasure p) =ᵐ[spectralMeasure g]
          fun θ => MeasureTheory.llr (spectralMeasure g) (spectralMeasure h_σ) θ -
            Real.log (w θ) := by
        filter_upwards [hae_rel hac] with θ hθ
        linarith
      exact (hint.sub hlogw_int_g).congr hsub.symm
    · rintro ⟨hac, hint⟩
      have hac' : spectralMeasure g ≪ spectralMeasure h_σ := hac.trans hac_ph
      refine ⟨hac', ?_⟩
      exact (hint.add hlogw_int_g).congr (hae_rel hac').symm
  refine ⟨hiff, fun hfin => ?_⟩
  have hfin_p : spectralKL g p ≠ ⊤ := hiff.1 hfin
  have : IsFiniteMeasure (spectralMeasure g) := isFiniteMeasure_spectralMeasure hg
  have : IsFiniteMeasure (spectralMeasure h_σ) := isFiniteMeasure_spectralMeasure hh_σ
  have : IsFiniteMeasure (spectralMeasure p) := isFiniteMeasure_spectralMeasure hp
  simp only [spectralKL_def] at hfin hfin_p ⊢
  obtain ⟨hac, _⟩ := InformationTheory.klDiv_ne_top_iff.1 hfin
  obtain ⟨hac_p, hint_p⟩ := InformationTheory.klDiv_ne_top_iff.1 hfin_p
  have hm1 : spectralMeasure g univ = spectralMeasure h_σ univ := by
    rw [spectralMeasure_univ hg, spectralMeasure_univ hh_σ]
  have hm2 : spectralMeasure g univ = spectralMeasure p univ := by
    rw [spectralMeasure_univ hg, spectralMeasure_univ hp]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac hm1,
    InformationTheory.toReal_klDiv_of_measure_eq hac_p hm2,
    integral_congr_ae (hae_rel hac), integral_add hint_p hlogw_int_g,
    integral_spectralMeasure_eq hg (fun θ => Real.log (w θ))]

/-- The spectral Kullback-Leibler information of an exponential tilt with respect to its reference
density `σ ^ 2 * h₁` is always finite. -/
theorem spectralKL_expTiltDensity_ne_top {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) :
    spectralKL (expTiltDensity σ hk μ κ h₁) (fun θ => σ ^ 2 * h₁ θ) ≠ ⊤ := by
  have hp := isSpectralDensity_expTiltDensity hσ hk μ κ hh
  rw [(spectralKL_expTilt_decomp hσ hk μ κ hh hp).1,
    (spectralKL_eq_zero_iff hp hp).2 Filter.EventuallyEq.rfl]
  exact ENNReal.zero_ne_top

/-- Exact real value of the spectral Kullback-Leibler information of the repaired exponential tilt
with respect to `σ ^ 2 * h₁` when its first `k` autocovariances equal `ψ`. -/
theorem toReal_spectralKL_expTiltDensity {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁)
    (ψ : Fin k → ℂ)
    (hpC : ∀ r : Fin k, SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) (r.1 + 1) (ψ r)) :
    (spectralKL (expTiltDensity σ hk μ κ h₁) (fun θ => σ ^ 2 * h₁ θ)).toReal =
      -σ ^ 2 * Real.log (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩))) +
        ∑ r : Fin k,
          κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
            (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r)) := by
  have hp := isSpectralDensity_expTiltDensity hσ hk μ κ hh
  have hfin := spectralKL_expTiltDensity_ne_top hσ hk μ κ hh
  rw [(spectralKL_expTilt_decomp hσ hk μ κ hh hp).2 hfin,
    (spectralKL_eq_zero_iff hp hp).2 Filter.EventuallyEq.rfl, ENNReal.toReal_zero, zero_add]
  exact integral_log_expTiltWeight_mul hk μ κ hh hp ψ hpC

/-- Exact `ℝ≥0∞`-valued spectral Kullback-Leibler information of the repaired exponential tilt with
respect to `σ ^ 2 * h₁`. -/
theorem spectralKL_expTiltDensity_eq {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁)
    (ψ : Fin k → ℂ)
    (hpC : ∀ r : Fin k, SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) (r.1 + 1) (ψ r)) :
    spectralKL (expTiltDensity σ hk μ κ h₁) (fun θ => σ ^ 2 * h₁ θ) =
      ENNReal.ofReal
        (-σ ^ 2 * Real.log (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩))) +
          ∑ r : Fin k,
            κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
              (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r))) := by
  rw [← toReal_spectralKL_expTiltDensity hσ hk μ κ hh ψ hpC,
    ENNReal.ofReal_toReal (spectralKL_expTiltDensity_ne_top hσ hk μ κ hh)]

/-- Repaired minimum-KL lower bound (Part 2, `ℝ≥0∞` form): any spectral density `g` satisfying the
autocovariance constraints `C_r` (`r = 1, ..., k`) has spectral KL information at least the
exponential-tilt bound, with equality if and only if `g` agrees a.e. with `expTiltDensity`. -/
theorem theorem_c100_part2 {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ g : ℝ → ℝ} (hh : IsCircularDensity h₁) (hg : IsSpectralDensity σ g)
    (ψ : Fin k → ℂ)
    (hgC : ∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ r))
    (hpC : ∀ r : Fin k, SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) (r.1 + 1) (ψ r)) :
    let L : ℝ :=
      -σ ^ 2 * Real.log (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩))) +
        ∑ r : Fin k,
          κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
            (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r))
    ENNReal.ofReal L ≤ spectralKL g (fun θ => σ ^ 2 * h₁ θ) ∧
      (spectralKL g (fun θ => σ ^ 2 * h₁ θ) = ENNReal.ofReal L ↔
        g =ᵐ[volume.restrict (Ioc (-π) π)] expTiltDensity σ hk μ κ h₁) := by
  intro L
  set p : ℝ → ℝ := expTiltDensity σ hk μ κ h₁
  have hp : IsSpectralDensity σ p := isSpectralDensity_expTiltDensity hσ hk μ κ hh
  have hL_nonneg : 0 ≤ L := by
    dsimp only [L]
    rw [← toReal_spectralKL_expTiltDensity hσ hk μ κ hh ψ hpC]
    exact ENNReal.toReal_nonneg
  by_cases hfin : spectralKL g (fun θ => σ ^ 2 * h₁ θ) = ⊤
  · refine ⟨by rw [hfin]; exact le_top, ?_⟩
    constructor
    · intro heq
      rw [hfin] at heq
      exact absurd heq.symm ENNReal.ofReal_ne_top
    · intro hae
      have hmeas : spectralMeasure g = spectralMeasure p :=
        (spectralMeasure_eq_iff_ae_eq hg hp).2 hae
      have hkl_eq : spectralKL g (fun θ => σ ^ 2 * h₁ θ) =
          spectralKL p (fun θ => σ ^ 2 * h₁ θ) := by
        rw [spectralKL_def, spectralKL_def, hmeas]
      exact absurd (hkl_eq.symm.trans hfin) (spectralKL_expTiltDensity_ne_top hσ hk μ κ hh)
  · have hdecomp := (spectralKL_expTilt_decomp hσ hk μ κ hh hg).2 hfin
    have hfin_p : spectralKL g p ≠ ⊤ := (spectralKL_expTilt_decomp hσ hk μ κ hh hg).1.1 hfin
    rw [integral_log_expTiltWeight_mul hk μ κ hh hg ψ hgC] at hdecomp
    have hle_real : L ≤ (spectralKL g (fun θ => σ ^ 2 * h₁ θ)).toReal := by
      have : 0 ≤ (spectralKL g p).toReal := ENNReal.toReal_nonneg
      linarith
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hle_real
    · constructor
      · intro heq
        have hto : (spectralKL g (fun θ => σ ^ 2 * h₁ θ)).toReal = L := by
          rw [heq, ENNReal.toReal_ofReal hL_nonneg]
        have hzero_real : (spectralKL g p).toReal = 0 := by linarith
        have hzero : spectralKL g p = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).1 hzero_real with h0 | htop
          · exact h0
          · exact absurd htop hfin_p
        exact (spectralKL_eq_zero_iff hg hp).1 hzero
      · intro hae
        have hzero : spectralKL g p = 0 := (spectralKL_eq_zero_iff hg hp).2 hae
        have hto : (spectralKL g (fun θ => σ ^ 2 * h₁ θ)).toReal = L := by
          rw [hdecomp, hzero, ENNReal.toReal_zero, zero_add]
        rw [← ENNReal.ofReal_toReal hfin, hto]

/-- Real-valued version of the repaired minimum-KL lower bound (Part 2) when the spectral KL
information is finite. -/
theorem theorem_c100_part2_real {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ g : ℝ → ℝ} (hh : IsCircularDensity h₁) (hg : IsSpectralDensity σ g)
    (hfin : spectralKL g (fun θ => σ ^ 2 * h₁ θ) ≠ ⊤)
    (ψ : Fin k → ℂ)
    (hgC : ∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ r))
    (hpC : ∀ r : Fin k, SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) (r.1 + 1) (ψ r)) :
    let L : ℝ :=
      -σ ^ 2 * Real.log (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩))) +
        ∑ r : Fin k,
          κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
            (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r))
    L ≤ (spectralKL g (fun θ => σ ^ 2 * h₁ θ)).toReal ∧
      ((spectralKL g (fun θ => σ ^ 2 * h₁ θ)).toReal = L ↔
        g =ᵐ[volume.restrict (Ioc (-π) π)] expTiltDensity σ hk μ κ h₁) := by
  intro L
  obtain ⟨hle, hiff⟩ := theorem_c100_part2 hσ hk μ κ hh hg ψ hgC hpC
  have hL_nonneg : 0 ≤ L := by
    dsimp only [L]
    rw [← toReal_spectralKL_expTiltDensity hσ hk μ κ hh ψ hpC]
    exact ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_ofReal hL_nonneg] at this
  · rw [← hiff]
    constructor
    · intro h
      rw [← ENNReal.ofReal_toReal hfin, h]
    · intro h
      rw [h, ENNReal.toReal_ofReal hL_nonneg]

/-- Repaired minimum-KL optimality theorem (Part 1): the repaired exponential tilt is a spectral
density of total mass `σ ^ 2` satisfying the constraints `C_r` (`r = 1, ..., k`) that minimizes
`spectralKL g (σ² h₁)` uniquely up to a.e. equality on `(-π, π]`. -/
theorem theorem_c100_part1 {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁)
    (ψ : Fin k → ℂ)
    (hpC : ∀ r : Fin k, SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) (r.1 + 1) (ψ r)) :
    IsSpectralDensity σ (expTiltDensity σ hk μ κ h₁) ∧
      (∀ r : Fin k, SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) (r.1 + 1) (ψ r)) ∧
      (∀ g : ℝ → ℝ, IsSpectralDensity σ g →
        (∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ r)) →
        spectralKL (expTiltDensity σ hk μ κ h₁) (fun θ => σ ^ 2 * h₁ θ) ≤
          spectralKL g (fun θ => σ ^ 2 * h₁ θ) ∧
        (spectralKL g (fun θ => σ ^ 2 * h₁ θ) =
            spectralKL (expTiltDensity σ hk μ κ h₁) (fun θ => σ ^ 2 * h₁ θ) ↔
          g =ᵐ[volume.restrict (Ioc (-π) π)] expTiltDensity σ hk μ κ h₁)) := by
  refine ⟨isSpectralDensity_expTiltDensity hσ hk μ κ hh, hpC, fun g hg hgC => ?_⟩
  rw [spectralKL_expTiltDensity_eq hσ hk μ κ hh ψ hpC]
  exact theorem_c100_part2 hσ hk μ κ hh hg ψ hgC hpC

/-- Special case of the minimum-KL theorem when the reference density `h₁` is invariant under
translation by `μ₁` (for instance `h₁ = u₁` or `μ₁ = 0`), in which case the unshifted normalizing
constant `gvmG 0 (gvmDelta μ) κ h₁` and `expTiltDensityUnshifted` agree with the repaired ones. -/
theorem theorem_c100_of_shift_invariant {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ g : ℝ → ℝ} (hh : IsCircularDensity h₁) (hg : IsSpectralDensity σ g)
    (hshift : ∀ u, h₁ (u + μ ⟨0, by omega⟩) = h₁ u)
    (ψ : Fin k → ℂ)
    (hgC : ∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ r))
    (hpC : ∀ r : Fin k, SatisfiesConstraint (expTiltDensityUnshifted σ μ κ h₁) (r.1 + 1) (ψ r)) :
    let L : ℝ :=
      -σ ^ 2 * Real.log (gvmG 0 (gvmDelta μ) κ h₁) +
        ∑ r : Fin k,
          κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
            (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r))
    ENNReal.ofReal L ≤ spectralKL g (fun θ => σ ^ 2 * h₁ θ) ∧
      (spectralKL g (fun θ => σ ^ 2 * h₁ θ) = ENNReal.ofReal L ↔
        g =ᵐ[volume.restrict (Ioc (-π) π)] expTiltDensityUnshifted σ μ κ h₁) := by
  have hfun : (fun u => h₁ (u + μ ⟨0, by omega⟩)) = h₁ := funext hshift
  have heq : expTiltDensity σ hk μ κ h₁ = expTiltDensityUnshifted σ μ κ h₁ := by
    ext θ
    rw [expTiltDensity_def, expTiltDensityUnshifted_def, hfun]
  have hpC' : ∀ r : Fin k, SatisfiesConstraint (expTiltDensity σ hk μ κ h₁) (r.1 + 1) (ψ r) := by
    simpa [heq] using hpC
  simpa [hfun, heq] using theorem_c100_part2 hσ hk μ κ hh hg ψ hgC hpC'

end Papers.arxiv_2101_08529
