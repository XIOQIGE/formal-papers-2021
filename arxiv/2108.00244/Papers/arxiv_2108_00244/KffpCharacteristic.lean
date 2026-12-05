module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Rozanova, Ilnar Manapov, "Mean field
   game equations with underlying jump-diffusion process", arXiv:2108.00244 (v1),
   https://arxiv.org/abs/2108.00244, DOI: https://doi.org/10.1063/5.0100745. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2108_00244.ExpectationODE
public import Papers.arxiv_2108_00244.HjbRiccati
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Kolmogorov–Feller–Fokker–Planck Characteristic Function and Jump-Diffusion Expectation

This module formalizes under standard Lean axioms the characteristic-function analysis of the
Kolmogorov–Feller–Fokker–Planck (KFFP) equation and the expectation formula for linear-feedback
jump-diffusion processes from Section 2.1 of Olga Rozanova and Ilnar Manapov, *"Mean field game
equations with underlying jump-diffusion process"*, `arXiv:2108.00244v1`.

## Main declarations

* `Papers.arxiv_2108_00244.characteristicTransform`,
  `Papers.arxiv_2108_00244.characteristicTransform_zero`,
  `Papers.arxiv_2108_00244.hasDerivAt_characteristicTransform`,
  `Papers.arxiv_2108_00244.hasDerivAt_characteristicTransform_zero`: characteristic transform
  `ω ↦ ∫ x, exp (i ω x) f(x) dx` and its differentiation under the integral sign.
* `Papers.arxiv_2108_00244.fundamentalCharExponent`,
  `Papers.arxiv_2108_00244.fundamentalCharFun`,
  `Papers.arxiv_2108_00244.hasDerivAt_fundamentalCharFun_zero`,
  `Papers.arxiv_2108_00244.neg_I_mul_deriv_fundamentalCharFun_zero`,
  `Papers.arxiv_2108_00244.fundamentalCharFun_pde`: fundamental characteristic function
  `Ghat(t, ω)` of the KFFP equation, its first-moment derivative at `ω = 0`, and its
  characteristic PDE.
* `Papers.arxiv_2108_00244.kffpCharSolution`,
  `Papers.arxiv_2108_00244.characteristic_flow_expectation`,
  `Papers.arxiv_2108_00244.naiveCharSolution_expectation_discrepancy`: characteristic-flow
  solution `mhat(t, ω) = Ghat(t, ω) * mhat₀(ω * exp (2 * ∫ τ in 0..t, A τ))`, showing unit
  normalization, the expectation trajectory `expectationTrajectory A B lam (jumpMoment1 p) E(0) t`,
  and the KFFP characteristic PDE.
* `Papers.arxiv_2108_00244.integral_compoundPoissonMeasure_id`: first moment and integrability of
  the identity on `TauCeti.Probability.compoundPoissonMeasure r μ`.
* `Papers.arxiv_2108_00244.IsJumpDiffusionDriver`,
  `Papers.arxiv_2108_00244.SolvesAffineJumpDiffusionSDE`,
  `Papers.arxiv_2108_00244.SolvesAffineJumpDiffusionSDE.continuousOn_expectation`,
  `Papers.arxiv_2108_00244.theorem1_jumpDiffusion_expectation`: filtered jump-diffusion driver,
  affine jump-diffusion SDE solution predicate, and expectation formula via Fubini's theorem and
  integrating-factor uniqueness.

## Source correspondence

* Section 2.1, Eqs. `(11)`–`(14)` (`\label{m1}`, `\label{FS}`, `\label{meq}`, `\label{mhat}`):
  `characteristicTransform`, `fundamentalCharExponent`, `fundamentalCharFun`,
  `fundamentalCharFun_pde`, `hasDerivAt_fundamentalCharFun_zero`. The formalization uses the
  probabilistic characteristic sign `exp (i ω x)` (so `-i ∂_ω mhat(t, 0)` gives the expectation),
  matching `TauCeti.Probability.charFun_compoundPoissonMeasure`; spatial KFFP PDEs `(4)` and `(11)`
  are formalized in `Papers.arxiv_2108_00244.HjbRiccati` (`SatisfiesKffpPde`,
  `SatisfiesLinearizedKffpPde`, `satisfiesKffpPde_quadratic_iff`).
* Section 2.1, Theorem 1 (`\label{T1E}`, Eq. `(15)`): `kffpCharSolution`,
  `characteristic_flow_expectation`, `IsJumpDiffusionDriver`, `SolvesAffineJumpDiffusionSDE`,
  `theorem1_jumpDiffusion_expectation`.

## Formalization notes (`arXiv:2108.00244v1`)

1. Eqs. `(13)`–`(14)` (`\label{meq}`, `\label{mhat}`) print `+ (\hat{p}(\omega) - 1) \lambda` and
   `+ (\hat{p}(\mathcal{R}) - 1) \lambda` instead of `- (\hat{p} - 1) \lambda` (giving `-1 ≠ +1`
   for the first moment of unit-rate exponential jumps at `A = B = δ = 0, λ = 1, t = 1`);
   `fundamentalCharExponent` and `fundamentalCharFun_pde` use the repaired `- (lam : ℂ) *
   (characteristicTransform p ... - 1)` sign.
2. Theorem 1's convolution step prints `mhat(t, ω) = Ghat(t, ω) mhat₀(ω)` without transporting `ω`
   along `ω * exp (2 * ∫ τ in 0..t, A τ)` and Eq. `(15)` (`\label{T1E}`) omits
   `exp (2 * ∫ τ in 0..t, A τ)` multiplying `E(0)`; `kffpCharSolution`,
   `characteristic_flow_expectation`, and `theorem1_jumpDiffusion_expectation` establish the exact
   transported formula (see `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2108_00244

/-! ### 1. Characteristic Transform and First-Moment Differentiation -/

/-- Characteristic transform `ω ↦ ∫ x, exp (i ω x) f(x) dx` of `f : ℝ → ℝ`. -/
noncomputable def characteristicTransform (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (ω * x)) * (f x : ℂ)

/-- Explicit defining formula for `characteristicTransform`. -/
theorem characteristicTransform_def (f : ℝ → ℝ) (ω : ℝ) :
    characteristicTransform f ω =
      ∫ x : ℝ, Complex.exp (Complex.I * (ω * x)) * (f x : ℂ) :=
  rfl

/-- At `ω = 0`, `characteristicTransform f 0` equals the coerced real integral `∫ x, f x`. -/
@[simp, grind =]
theorem characteristicTransform_zero (f : ℝ → ℝ) :
    characteristicTransform f 0 = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
  rw [characteristicTransform_def]
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul]
  exact integral_ofReal

/-- Every jump density `p` satisfies `characteristicTransform p 0 = 1`. -/
@[grind =]
theorem IsJumpDensity.characteristicTransform_zero {p : ℝ → ℝ} (hp : IsJumpDensity p) :
    characteristicTransform p 0 = 1 := by
  rw [Papers.arxiv_2108_00244.characteristicTransform_zero, (isJumpDensity_iff.mp hp).2.2.1,
    Complex.ofReal_one]

private theorem norm_exp_I_mul_real (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I u

/-- For any nonnegative integrable `f : ℝ → ℝ`, `‖characteristicTransform f ω‖ ≤ ∫ x, f x`. -/
theorem norm_characteristicTransform_le {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (ω : ℝ) :
    ‖characteristicTransform f ω‖ ≤ ∫ x : ℝ, f x := by
  rw [characteristicTransform_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hmul : Complex.I * ((ω : ℂ) * (x : ℂ)) = Complex.I * ((ω * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [norm_mul, hmul, norm_exp_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hf_nonneg x)]

/-- Every jump density `p` satisfies `‖characteristicTransform p ω‖ ≤ 1` for all `ω : ℝ`. -/
theorem IsJumpDensity.norm_characteristicTransform_le {p : ℝ → ℝ} (hp : IsJumpDensity p)
    (ω : ℝ) : ‖characteristicTransform p ω‖ ≤ 1 := by
  have h := Papers.arxiv_2108_00244.norm_characteristicTransform_le
    (isJumpDensity_iff.mp hp).2.1 ω
  rwa [(isJumpDensity_iff.mp hp).2.2.1] at h

/-- Continuity of `characteristicTransform f` for any integrable `f : ℝ → ℝ`. -/
theorem continuous_characteristicTransform {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous (characteristicTransform f) := by
  rw [show characteristicTransform f =
      fun ω : ℝ ↦ ∫ x : ℝ, Complex.exp (Complex.I * (ω * x)) * (f x : ℂ) from rfl]
  refine continuous_of_dominated (bound := fun x : ℝ ↦ ‖f x‖) ?_ ?_ hf.norm ?_
  · intro ω
    have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ (f x : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
    exact (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((ω : ℂ) * (x : ℂ)))).aestronglyMeasurable.mul hf_meas
  · intro ω
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hmul : Complex.I * ((ω : ℂ) * (x : ℂ)) = Complex.I * ((ω * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, hmul, norm_exp_I_mul_real, one_mul, Complex.norm_real]
  · exact Filter.Eventually.of_forall fun x ↦ by fun_prop

private noncomputable def characteristicTransformDeriv (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.I * (x : ℂ) * Complex.exp (Complex.I * (ω * x)) * (f x : ℂ)

private theorem norm_characteristicTransformDeriv_integrand (f : ℝ → ℝ) (ω x : ℝ) :
    ‖Complex.I * (x : ℂ) * Complex.exp (Complex.I * (ω * x)) * (f x : ℂ)‖ = |x * f x| := by
  have hmul : Complex.I * ((ω : ℂ) * (x : ℂ)) = Complex.I * ((ω * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, hmul,
    norm_exp_I_mul_real, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

private theorem aesm_characteristicTransformDeriv_integrand {f : ℝ → ℝ}
    (hxf : Integrable (fun x : ℝ ↦ x * f x)) (ω : ℝ) :
    AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.I * (x : ℂ) * Complex.exp (Complex.I * (ω * x)) * (f x : ℂ))
      volume := by
  have h1 : AEStronglyMeasurable (fun x : ℝ ↦ ((x * f x : ℝ) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hxf.aestronglyMeasurable
  have h2 : Continuous (fun x : ℝ ↦ Complex.I * Complex.exp (Complex.I * ((ω : ℂ) * (x : ℂ)))) :=
    by fun_prop
  refine (h2.aestronglyMeasurable.mul h1).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  push_cast
  ring

private theorem norm_characteristicTransformDeriv_le {f : ℝ → ℝ} (ω : ℝ) :
    ‖characteristicTransformDeriv f ω‖ ≤ ∫ x : ℝ, |x * f x| := by
  rw [characteristicTransformDeriv]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Filter.Eventually.of_forall
    (norm_characteristicTransformDeriv_integrand f ω))

private theorem continuous_characteristicTransformDeriv {f : ℝ → ℝ}
    (hxf : Integrable (fun x : ℝ ↦ x * f x)) :
    Continuous (characteristicTransformDeriv f) := by
  rw [show characteristicTransformDeriv f =
      fun ω : ℝ ↦
        ∫ x : ℝ, Complex.I * (x : ℂ) * Complex.exp (Complex.I * (ω * x)) * (f x : ℂ) from rfl]
  refine continuous_of_dominated (bound := fun x : ℝ ↦ |x * f x|)
    (aesm_characteristicTransformDeriv_integrand hxf) ?_ hxf.abs ?_
  · intro ω
    exact Filter.Eventually.of_forall fun x ↦
      (norm_characteristicTransformDeriv_integrand f ω x).le
  · exact Filter.Eventually.of_forall fun x ↦ by fun_prop

/-- Differentiation under the integral sign for `characteristicTransform f` at any `ω : ℝ`. -/
theorem hasDerivAt_characteristicTransform {f : ℝ → ℝ} (hf : Integrable f)
    (hxf : Integrable (fun x : ℝ ↦ x * f x)) (ω : ℝ) :
    HasDerivAt (characteristicTransform f)
      (∫ x : ℝ, Complex.I * (x : ℂ) * Complex.exp (Complex.I * (ω * x)) * (f x : ℂ)) ω := by
  let F : ℝ → ℝ → ℂ := fun ω' x ↦ Complex.exp (Complex.I * (ω' * x)) * (f x : ℂ)
  let F' : ℝ → ℝ → ℂ :=
    fun ω' x ↦ Complex.I * (x : ℂ) * Complex.exp (Complex.I * (ω' * x)) * (f x : ℂ)
  have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ (f x : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hF_meas : ∀ ω' : ℝ, AEStronglyMeasurable (F ω') volume := fun ω' ↦
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((ω' : ℂ) * (x : ℂ)))).aestronglyMeasurable.mul hf_meas
  have hF_int : Integrable (F ω) volume := by
    refine hf.norm.mono' (hF_meas ω) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmul : Complex.I * ((ω : ℂ) * (x : ℂ)) = Complex.I * ((ω * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, hmul, norm_exp_I_mul_real, one_mul, Complex.norm_real]
  have h_bound : ∀ᵐ x ∂volume, ∀ ω' ∈ Set.univ, ‖F' ω' x‖ ≤ |x * f x| :=
    Filter.Eventually.of_forall fun x ω' _ ↦
      (norm_characteristicTransformDeriv_integrand f ω' x).le
  have h_diff : ∀ᵐ x ∂volume, ∀ ω' ∈ Set.univ, HasDerivAt (fun u ↦ F u x) (F' ω' x) ω' := by
    refine Filter.Eventually.of_forall fun x ω' _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * ((u : ℂ) * (x : ℂ)))
        (Complex.I * (x : ℂ)) ω' := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := ω')).mul_const (x : ℂ)).const_mul Complex.I
    exact (hlin.cexp.mul_const (f x : ℂ)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int
    (aesm_characteristicTransformDeriv_integrand hxf ω) h_bound hxf.abs h_diff).2

/-- Derivative of `characteristicTransform f` at `ω = 0` equals `i * ∫ x, x * f x`. -/
theorem hasDerivAt_characteristicTransform_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hxf : Integrable (fun x : ℝ ↦ x * f x)) :
    HasDerivAt (characteristicTransform f) (Complex.I * ((∫ x : ℝ, x * f x : ℝ) : ℂ)) 0 := by
  refine (hasDerivAt_characteristicTransform hf hxf 0).congr_deriv ?_
  have heq : (fun x : ℝ ↦ Complex.I * (x : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) * x)) *
      (f x : ℂ)) = fun x : ℝ ↦ Complex.I * ((x * f x : ℝ) : ℂ) := by
    ext x
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_mul]
    ring
  rw [heq, integral_const_mul]
  exact congrArg (Complex.I * ·) (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x * f x))

/-! ### 2. Fundamental Solution and Characteristic Flow of the KFFP Equation -/

/-- Characteristic exponent of the KFFP fundamental solution at time `t` and frequency `ω`. -/
noncomputable def fundamentalCharExponent (δ lam : ℝ) (p A B : ℝ → ℝ) (t ω : ℝ) : ℂ :=
  -∫ η in 0..t,
    ((δ ^ 2 / 2 : ℂ) * ((ω : ℂ) * Complex.exp (2 * ∫ τ in η..t, A τ)) ^ 2 -
      Complex.I * (B η : ℂ) * ((ω : ℂ) * Complex.exp (2 * ∫ τ in η..t, A τ)) -
      (lam : ℂ) * (characteristicTransform p (ω * Real.exp (2 * ∫ τ in η..t, A τ)) - 1))

/-- Explicit defining formula for `fundamentalCharExponent`. -/
theorem fundamentalCharExponent_def (δ lam : ℝ) (p A B : ℝ → ℝ) (t ω : ℝ) :
    fundamentalCharExponent δ lam p A B t ω =
      -∫ η in 0..t,
        ((δ ^ 2 / 2 : ℂ) * ((ω : ℂ) * Complex.exp (2 * ∫ τ in η..t, A τ)) ^ 2 -
          Complex.I * (B η : ℂ) * ((ω : ℂ) * Complex.exp (2 * ∫ τ in η..t, A τ)) -
          (lam : ℂ) *
            (characteristicTransform p (ω * Real.exp (2 * ∫ τ in η..t, A τ)) - 1)) :=
  rfl

/-- Fundamental characteristic function `Ghat(t, ω) = exp (fundamentalCharExponent δ lam p A B t ω)`
of the KFFP equation. -/
noncomputable def fundamentalCharFun (δ lam : ℝ) (p A B : ℝ → ℝ) (t ω : ℝ) : ℂ :=
  Complex.exp (fundamentalCharExponent δ lam p A B t ω)

/-- Explicit defining formula for `fundamentalCharFun`. -/
theorem fundamentalCharFun_def (δ lam : ℝ) (p A B : ℝ → ℝ) (t ω : ℝ) :
    fundamentalCharFun δ lam p A B t ω =
      Complex.exp (fundamentalCharExponent δ lam p A B t ω) :=
  rfl

/-- At `t = 0`, `fundamentalCharExponent` vanishes. -/
@[simp, grind =]
theorem fundamentalCharExponent_zero_time (δ lam : ℝ) (p A B : ℝ → ℝ) (ω : ℝ) :
    fundamentalCharExponent δ lam p A B 0 ω = 0 := by
  rw [fundamentalCharExponent_def, intervalIntegral.integral_same, neg_zero]

/-- At `t = 0`, `fundamentalCharFun` equals `1`. -/
@[simp, grind =]
theorem fundamentalCharFun_zero_time (δ lam : ℝ) (p A B : ℝ → ℝ) (ω : ℝ) :
    fundamentalCharFun δ lam p A B 0 ω = 1 := by
  rw [fundamentalCharFun_def, fundamentalCharExponent_zero_time, Complex.exp_zero]

/-- At `ω = 0`, `fundamentalCharExponent` vanishes for any jump density `p`. -/
@[simp, grind =]
theorem fundamentalCharExponent_zero_freq (δ lam : ℝ) {p : ℝ → ℝ} (hp : IsJumpDensity p)
    (A B : ℝ → ℝ) (t : ℝ) :
    fundamentalCharExponent δ lam p A B t 0 = 0 := by
  rw [fundamentalCharExponent_def]
  simp only [Complex.ofReal_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, hp.characteristicTransform_zero, sub_self, intervalIntegral.integral_zero,
    neg_zero]

/-- At `ω = 0`, `fundamentalCharFun` equals `1` for any jump density `p`. -/
@[simp, grind =]
theorem fundamentalCharFun_zero_freq (δ lam : ℝ) {p : ℝ → ℝ} (hp : IsJumpDensity p)
    (A B : ℝ → ℝ) (t : ℝ) :
    fundamentalCharFun δ lam p A B t 0 = 1 := by
  rw [fundamentalCharFun_def, fundamentalCharExponent_zero_freq δ lam hp A B t, Complex.exp_zero]

private theorem continuous_projIcc_comp' {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    Continuous (fun u : ℝ ↦ f (Set.projIcc a b hab u)) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _

private noncomputable def charIntegrand (δ lam : ℝ) (p BExt IExt : ℝ → ℝ) (η ξ : ℝ) : ℂ :=
  let r : ℝ := ξ * Real.exp (-2 * IExt η)
  (δ ^ 2 / 2 : ℂ) * (r : ℂ) ^ 2 - Complex.I * (BExt η : ℂ) * (r : ℂ) -
    (lam : ℂ) * (characteristicTransform p r - 1)

private noncomputable def charExponentExt (δ lam : ℝ) (p BExt IExt : ℝ → ℝ) (t ξ : ℝ) : ℂ :=
  -∫ η in 0..t, charIntegrand δ lam p BExt IExt η ξ

private noncomputable def charIntegrandDeriv (δ lam : ℝ) (p BExt IExt : ℝ → ℝ) (η ξ : ℝ) : ℂ :=
  let e : ℝ := Real.exp (-2 * IExt η)
  let r : ℝ := ξ * e
  ((δ ^ 2 : ℂ) * (r : ℂ) - Complex.I * (BExt η : ℂ) -
    (lam : ℂ) * characteristicTransformDeriv p r) * (e : ℂ)

private theorem continuous_charIntegrand (δ lam : ℝ) {p BExt IExt : ℝ → ℝ}
    (hp : Integrable p) (hB : Continuous BExt) (hI : Continuous IExt) :
    Continuous (Function.uncurry (charIntegrand δ lam p BExt IExt)) := by
  have hp_cont := continuous_characteristicTransform hp
  have hr : Continuous (fun q : ℝ × ℝ ↦ q.2 * Real.exp (-2 * IExt q.1)) := by fun_prop
  simp only [Function.uncurry_def, charIntegrand]
  fun_prop

private theorem continuous_charIntegrandDeriv (δ lam : ℝ) {p BExt IExt : ℝ → ℝ}
    (hxp : Integrable (fun x : ℝ ↦ x * p x)) (hB : Continuous BExt) (hI : Continuous IExt) :
    Continuous (Function.uncurry (charIntegrandDeriv δ lam p BExt IExt)) := by
  have hp'_cont := continuous_characteristicTransformDeriv hxp
  have hr : Continuous (fun q : ℝ × ℝ ↦ q.2 * Real.exp (-2 * IExt q.1)) := by fun_prop
  simp only [Function.uncurry_def, charIntegrandDeriv]
  fun_prop

private theorem hasDerivAt_charExponentExt_snd (δ lam : ℝ) {p BExt IExt : ℝ → ℝ}
    (hp : Integrable p) (hxp : Integrable (fun x : ℝ ↦ x * p x))
    (hB : Continuous BExt) (hI : Continuous IExt) (t ξ₀ : ℝ) :
    HasDerivAt (fun ξ ↦ charExponentExt δ lam p BExt IExt t ξ)
      (-∫ η in 0..t, charIntegrandDeriv δ lam p BExt IExt η ξ₀) ξ₀ := by
  let M : ℝ := ∫ x : ℝ, |x * p x|
  let bound : ℝ → ℝ := fun η ↦
    (|δ| ^ 2 * ((|ξ₀| + 1) * Real.exp (-2 * IExt η)) + |BExt η| + |lam| * M) *
      Real.exp (-2 * IExt η)
  have hbound_cont : Continuous bound := by fun_prop
  have hF_meas : ∀ ξ : ℝ, AEStronglyMeasurable
      (fun η ↦ charIntegrand δ lam p BExt IExt η ξ) (volume.restrict (Set.uIoc 0 t)) :=
    fun ξ ↦ ((continuous_charIntegrand δ lam hp hB hI).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun η ↦ charIntegrand δ lam p BExt IExt η ξ₀) volume 0 t :=
    ((continuous_charIntegrand δ lam hp hB hI).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t
  have hF'_meas : AEStronglyMeasurable
      (fun η ↦ charIntegrandDeriv δ lam p BExt IExt η ξ₀) (volume.restrict (Set.uIoc 0 t)) :=
    ((continuous_charIntegrandDeriv δ lam hxp hB hI).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ η ∂volume, η ∈ Set.uIoc 0 t →
      ∀ ξ ∈ Metric.ball ξ₀ 1, ‖charIntegrandDeriv δ lam p BExt IExt η ξ‖ ≤ bound η := by
    refine Filter.Eventually.of_forall fun η _ ξ hξ ↦ ?_
    have hξ_abs : |ξ| ≤ |ξ₀| + 1 := by
      have hdist : |ξ - ξ₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hξ
      linarith [abs_sub_abs_le_abs_sub ξ ξ₀]
    set e : ℝ := Real.exp (-2 * IExt η)
    have he_pos : 0 ≤ e := (Real.exp_pos _).le
    have hp'_le : ‖characteristicTransformDeriv p (ξ * e)‖ ≤ M :=
      norm_characteristicTransformDeriv_le (ξ * e)
    dsimp only [charIntegrandDeriv, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he_pos]
    refine mul_le_mul_of_nonneg_right ?_ he_pos
    have h1 : ‖(δ ^ 2 : ℂ) * ((ξ * e : ℝ) : ℂ)‖ ≤
        |δ| ^ 2 * ((|ξ₀| + 1) * e) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg he_pos]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ_abs he_pos) (sq_nonneg _)
    have h2 : ‖Complex.I * (BExt η : ℂ)‖ = |BExt η| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖(lam : ℂ) * characteristicTransformDeriv p (ξ * e)‖ ≤ |lam| * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hp'_le (abs_nonneg _)
    have hsub1 : ‖(δ ^ 2 : ℂ) * ((ξ * e : ℝ) : ℂ) - Complex.I * (BExt η : ℂ) -
        (lam : ℂ) * characteristicTransformDeriv p (ξ * e)‖ ≤
        ‖(δ ^ 2 : ℂ) * ((ξ * e : ℝ) : ℂ) - Complex.I * (BExt η : ℂ)‖ +
          ‖(lam : ℂ) * characteristicTransformDeriv p (ξ * e)‖ := norm_sub_le _ _
    have hsub2 : ‖(δ ^ 2 : ℂ) * ((ξ * e : ℝ) : ℂ) - Complex.I * (BExt η : ℂ)‖ ≤
        ‖(δ ^ 2 : ℂ) * ((ξ * e : ℝ) : ℂ)‖ + ‖Complex.I * (BExt η : ℂ)‖ := norm_sub_le _ _
    linarith
  have h_diff : ∀ᵐ η ∂volume, η ∈ Set.uIoc 0 t →
      ∀ ξ ∈ Metric.ball ξ₀ 1,
        HasDerivAt (fun u ↦ charIntegrand δ lam p BExt IExt η u)
          (charIntegrandDeriv δ lam p BExt IExt η ξ) ξ := by
    refine Filter.Eventually.of_forall fun η _ ξ _ ↦ ?_
    set e : ℝ := Real.exp (-2 * IExt η)
    have hr : HasDerivAt (fun u : ℝ ↦ u * e) e ξ := by simpa using (hasDerivAt_id ξ).mul_const e
    have hrC : HasDerivAt (fun u : ℝ ↦ ((u * e : ℝ) : ℂ)) (e : ℂ) ξ :=
      (Complex.ofRealCLM.hasDerivAt.scomp ξ hr).congr_deriv (by simp)
    have ht1 : HasDerivAt (fun u : ℝ ↦ (δ ^ 2 / 2 : ℂ) * ((u * e : ℝ) : ℂ) ^ 2)
        ((δ ^ 2 : ℂ) * ((ξ * e : ℝ) : ℂ) * (e : ℂ)) ξ := by
      have hsq := (hrC.pow 2).const_mul (δ ^ 2 / 2 : ℂ)
      refine hsq.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have ht2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (BExt η : ℂ) * ((u * e : ℝ) : ℂ))
        (Complex.I * (BExt η : ℂ) * (e : ℂ)) ξ :=
      hrC.const_mul (Complex.I * (BExt η : ℂ))
    have hp_d : HasDerivAt (fun u : ℝ ↦ characteristicTransform p (u * e))
        (characteristicTransformDeriv p (ξ * e) * (e : ℂ)) ξ := by
      have hcomp := (hasDerivAt_characteristicTransform hp hxp (ξ * e)).scomp ξ hr
      refine hcomp.congr_deriv ?_
      rw [characteristicTransformDeriv, Complex.real_smul, mul_comm]
    have ht3 : HasDerivAt (fun u : ℝ ↦ (lam : ℂ) * (characteristicTransform p (u * e) - 1))
        ((lam : ℂ) * (characteristicTransformDeriv p (ξ * e) * (e : ℂ))) ξ :=
      (hp_d.sub_const 1).const_mul (lam : ℂ)
    exact ((ht1.sub ht2).sub ht3).congr_deriv (by dsimp only [charIntegrandDeriv]; ring)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ξ₀ one_pos) (Filter.Eventually.of_forall hF_meas) hF_int
    hF'_meas h_bound (hbound_cont.intervalIntegrable 0 t) h_diff).2
  simpa [charExponentExt, Pi.neg_def] using hmain.neg

private theorem hasFDerivAt_charExponentExt (δ lam : ℝ) {p BExt IExt : ℝ → ℝ}
    (hp : Integrable p) (hxp : Integrable (fun x : ℝ ↦ x * p x))
    (hB : Continuous BExt) (hI : Continuous IExt) (t₀ ξ₀ : ℝ) :
    let dt : ℂ := -charIntegrand δ lam p BExt IExt t₀ ξ₀
    let dξ : ℂ := -∫ η in 0..t₀, charIntegrandDeriv δ lam p BExt IExt η ξ₀
    HasFDerivAt (Function.uncurry (charExponentExt δ lam p BExt IExt))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dt +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight dξ) (t₀, ξ₀) := by
  intro dt dξ
  set L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dt +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight dξ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hd_ξ : (fun hξ : ℝ ↦ charExponentExt δ lam p BExt IExt t₀ (ξ₀ + hξ) -
      charExponentExt δ lam p BExt IExt t₀ ξ₀ - dξ * (hξ : ℂ)) =o[𝓝 0] id := by
    have hdrv := hasDerivAt_charExponentExt_snd δ lam hp hxp hB hI t₀ ξ₀
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdrv
    refine hdrv.congr_left fun hξ ↦ ?_
    simp only [dξ, Complex.real_smul, mul_comm]
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := Metric.mem_nhds_iff.mp (hd_ξ.bound (half_pos hc))
  have hcont_H : ContinuousAt (Function.uncurry (charIntegrand δ lam p BExt IExt)) (t₀, ξ₀) :=
    (continuous_charIntegrand δ lam hp hB hI).continuousAt
  obtain ⟨δ₂, hδ₂, hbound₂⟩ := Metric.continuousAt_iff.mp hcont_H (c / 2) (half_pos hc)
  refine Metric.mem_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh ↦ ?_⟩
  have hnorm_lt : ‖h‖ < min δ₁ δ₂ := by simpa [Real.dist_eq] using hh
  have hfst : |h.1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have hsnd : |h.2| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le h
  have h1_lt : |h.1| < δ₂ := hfst.trans_lt (hnorm_lt.trans_le (min_le_right _ _))
  have h2_lt1 : |h.2| < δ₁ := hsnd.trans_lt (hnorm_lt.trans_le (min_le_left _ _))
  have h2_lt2 : |h.2| < δ₂ := hsnd.trans_lt (hnorm_lt.trans_le (min_le_right _ _))
  have hint_fn : ∀ ξ : ℝ, IntervalIntegrable
      (fun η ↦ charIntegrand δ lam p BExt IExt η ξ) volume 0 t₀ := fun ξ ↦
    ((continuous_charIntegrand δ lam hp hB hI).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t₀
  have hint_fn2 : ∀ ξ : ℝ, IntervalIntegrable
      (fun η ↦ charIntegrand δ lam p BExt IExt η ξ) volume t₀ (t₀ + h.1) := fun ξ ↦
    ((continuous_charIntegrand δ lam hp hB hI).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable t₀ (t₀ + h.1)
  have hsplit : charExponentExt δ lam p BExt IExt (t₀ + h.1) (ξ₀ + h.2) -
      charExponentExt δ lam p BExt IExt t₀ (ξ₀ + h.2) =
      -∫ η in t₀..(t₀ + h.1), charIntegrand δ lam p BExt IExt η (ξ₀ + h.2) := by
    dsimp only [charExponentExt]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn (ξ₀ + h.2))
      (hint_fn2 (ξ₀ + h.2))]
    ring
  have hL : L h = dt * (h.1 : ℂ) + dξ * (h.2 : ℂ) := by
    simp [L, Complex.real_smul, mul_comm]
  have hdiff_eq : charExponentExt δ lam p BExt IExt (t₀ + h.1) (ξ₀ + h.2) -
      charExponentExt δ lam p BExt IExt t₀ ξ₀ - L h =
      (charExponentExt δ lam p BExt IExt t₀ (ξ₀ + h.2) -
        charExponentExt δ lam p BExt IExt t₀ ξ₀ - dξ * (h.2 : ℂ)) -
      ∫ η in t₀..(t₀ + h.1),
        (charIntegrand δ lam p BExt IExt η (ξ₀ + h.2) -
          charIntegrand δ lam p BExt IExt t₀ ξ₀) := by
    rw [hL, intervalIntegral.integral_sub (hint_fn2 (ξ₀ + h.2)) intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul, show t₀ + h.1 - t₀ = h.1 by ring]
    linear_combination hsplit
  have hterm1 : ‖charExponentExt δ lam p BExt IExt t₀ (ξ₀ + h.2) -
      charExponentExt δ lam p BExt IExt t₀ ξ₀ - dξ * (h.2 : ℂ)‖ ≤ (c / 2) * ‖h‖ := by
    have hmem : h.2 ∈ Metric.ball (0 : ℝ) δ₁ := by simpa [Real.dist_eq] using h2_lt1
    have hb := hbound₁ hmem
    simp only [Real.norm_eq_abs, id_eq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hsnd (half_pos hc).le)
  have hterm2 : ‖∫ η in t₀..(t₀ + h.1),
      (charIntegrand δ lam p BExt IExt η (ξ₀ + h.2) -
        charIntegrand δ lam p BExt IExt t₀ ξ₀)‖ ≤ (c / 2) * ‖h‖ := by
    have hconst : ∀ η ∈ Set.uIcc t₀ (t₀ + h.1),
        ‖charIntegrand δ lam p BExt IExt η (ξ₀ + h.2) -
          charIntegrand δ lam p BExt IExt t₀ ξ₀‖ ≤ c / 2 := by
      intro η hη
      have hη_dist : |η - t₀| < δ₂ := by
        rcases le_total t₀ (t₀ + h.1) with hle | hle
        · rw [Set.uIcc_of_le hle, Set.mem_Icc] at hη
          have hnn : 0 ≤ η - t₀ := sub_nonneg.mpr hη.1
          rw [abs_of_nonneg hnn]
          linarith [le_abs_self h.1]
        · rw [Set.uIcc_of_ge hle, Set.mem_Icc] at hη
          have hnp : η - t₀ ≤ 0 := sub_nonpos.mpr hη.2
          rw [abs_of_nonpos hnp]
          linarith [neg_le_abs h.1]
      have hmem : dist (η, ξ₀ + h.2) (t₀, ξ₀) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hη_dist, by simpa [Real.dist_eq] using h2_lt2⟩
      simpa [Complex.dist_eq] using (hbound₂ hmem).le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      fun η hη ↦ hconst η (Set.uIoc_subset_uIcc hη)).trans ?_
    rw [show t₀ + h.1 - t₀ = h.1 by ring]
    exact mul_le_mul_of_nonneg_left hfst (half_pos hc).le
  dsimp only [Set.mem_ofPred_eq, Function.uncurry_def, Prod.fst_add, Prod.snd_add]
  rw [hdiff_eq]
  calc
    ‖(charExponentExt δ lam p BExt IExt t₀ (ξ₀ + h.2) -
        charExponentExt δ lam p BExt IExt t₀ ξ₀ - dξ * (h.2 : ℂ)) -
      ∫ η in t₀..(t₀ + h.1),
        (charIntegrand δ lam p BExt IExt η (ξ₀ + h.2) -
          charIntegrand δ lam p BExt IExt t₀ ξ₀)‖
        ≤ ‖charExponentExt δ lam p BExt IExt t₀ (ξ₀ + h.2) -
            charExponentExt δ lam p BExt IExt t₀ ξ₀ - dξ * (h.2 : ℂ)‖ +
          ‖∫ η in t₀..(t₀ + h.1),
            (charIntegrand δ lam p BExt IExt η (ξ₀ + h.2) -
              charIntegrand δ lam p BExt IExt t₀ ξ₀)‖ := norm_sub_le _ _
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add hterm1 hterm2
    _ = c * ‖h‖ := by ring

private theorem intervalIntegral_projIcc_eq {A : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Set.Icc 0 T)) {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
    let IExt : ℝ → ℝ := fun u ↦ ∫ τ in 0..u, AExt τ
    (∫ τ in a..b, A τ) = IExt b - IExt a := by
  intro AExt IExt
  have hcont : Continuous AExt := continuous_projIcc_comp' hT hA
  have hsub : Set.uIcc a b ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset ha hb
  have hc : (∫ τ in a..b, A τ) = ∫ τ in a..b, AExt τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by simp only [AExt, Set.projIcc_of_mem hT (hsub hτ)]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  rw [hc]
  exact eq_sub_iff_add_eq'.mpr hadj

private theorem fundamentalCharExponent_eq_charExponentExt (δ lam : ℝ) (p : ℝ → ℝ)
    {A B : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (ω : ℝ) :
    let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
    let BExt : ℝ → ℝ := fun u ↦ B (Set.projIcc 0 T hT u)
    let IExt : ℝ → ℝ := fun u ↦ ∫ τ in 0..u, AExt τ
    fundamentalCharExponent δ lam p A B t ω =
      charExponentExt δ lam p BExt IExt t (ω * Real.exp (2 * IExt t)) := by
  intro AExt BExt IExt
  rw [fundamentalCharExponent_def, charExponentExt]
  congr 1
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset ⟨le_rfl, hT⟩ ht
  have hηm : η ∈ Set.Icc 0 T := hsub hη
  have hA_eq : (∫ τ in η..t, A τ) = IExt t - IExt η :=
    intervalIntegral_projIcc_eq hT hA hηm ht
  have hray : ω * Real.exp (2 * ∫ τ in η..t, A τ) =
      (ω * Real.exp (2 * IExt t)) * Real.exp (-2 * IExt η) := by
    rw [hA_eq, show 2 * (IExt t - IExt η) = 2 * IExt t + -2 * IExt η by ring, Real.exp_add]
    ring
  have hrayC : (ω : ℂ) * Complex.exp (2 * ↑(∫ τ in η..t, A τ)) =
      (((ω * Real.exp (2 * IExt t)) * Real.exp (-2 * IExt η) : ℝ) : ℂ) := by
    rw [← hray, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hBη : BExt η = B η := by
    dsimp only [BExt]
    rw [Set.projIcc_of_mem hT hηm]
  dsimp only [charIntegrand]
  rw [hBη, hrayC, hray]

private theorem hasDerivAt_fundamentalCharExponent_aux (δ lam : ℝ) {p A B : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hp : IsJumpDensity p)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (ω : ℝ) :
    let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
    let BExt : ℝ → ℝ := fun u ↦ B (Set.projIcc 0 T hT u)
    let IExt : ℝ → ℝ := fun u ↦ ∫ τ in 0..u, AExt τ
    let dω : ℂ := (-∫ η in 0..t,
      charIntegrandDeriv δ lam p BExt IExt η (ω * Real.exp (2 * IExt t))) *
      (Real.exp (2 * IExt t) : ℂ)
    HasDerivAt (fun ω' ↦ fundamentalCharExponent δ lam p A B t ω') dω ω ∧
    HasDerivWithinAt (fun s ↦ fundamentalCharExponent δ lam p A B s ω)
      (2 * (A t : ℂ) * (ω : ℂ) * dω -
        ((δ ^ 2 / 2 : ℂ) * (ω : ℂ) ^ 2 - Complex.I * (B t : ℂ) * (ω : ℂ) -
          (lam : ℂ) * (characteristicTransform p ω - 1)))
      (Set.Icc 0 T) t := by
  intro AExt BExt IExt dω
  have hAExt : Continuous AExt := continuous_projIcc_comp' hT hA
  have hBExt : Continuous BExt := continuous_projIcc_comp' hT hB
  have hIExt_deriv : ∀ u : ℝ, HasDerivAt IExt (AExt u) u :=
    fun u ↦ (hAExt.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hIExt : Continuous IExt :=
    continuous_iff_continuousAt.mpr fun u ↦ (hIExt_deriv u).continuousAt
  set eT : ℝ := Real.exp (2 * IExt t)
  have hω_deriv : HasDerivAt (fun ω' ↦ fundamentalCharExponent δ lam p A B t ω') dω ω := by
    have h1 := hasDerivAt_charExponentExt_snd δ lam hp.integrable hp.integrable_mul_id
      hBExt hIExt t (ω * eT)
    have h2 : HasDerivAt (fun ω' : ℝ ↦ ω' * eT) eT ω := by
      simpa using (hasDerivAt_id ω).mul_const eT
    have hcomp : HasDerivAt (fun ω' ↦ charExponentExt δ lam p BExt IExt t (ω' * eT)) dω ω := by
      refine (h1.scomp ω h2).congr_deriv ?_
      dsimp only [dω]
      rw [Complex.real_smul, mul_comm]
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω' ↦ ?_)
    simpa only [AExt, BExt, IExt, eT] using
      fundamentalCharExponent_eq_charExponentExt δ lam p (B := B) hT hA ht ω'
  refine ⟨hω_deriv, ?_⟩
  set ξ₀ : ℝ := ω * eT
  set dξ : ℂ := -∫ η in 0..t, charIntegrandDeriv δ lam p BExt IExt η ξ₀
  set dt : ℂ := -charIntegrand δ lam p BExt IExt t ξ₀
  have hF : HasFDerivAt (Function.uncurry (charExponentExt δ lam p BExt IExt))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dt +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight dξ) (t, ξ₀) :=
    hasFDerivAt_charExponentExt δ lam hp.integrable hp.integrable_mul_id hBExt hIExt t ξ₀
  have hγ : HasDerivAt (fun s : ℝ ↦ (s, ω * Real.exp (2 * IExt s)))
      (1, 2 * A t * ξ₀) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ ω * Real.exp (2 * IExt s)) (2 * A t * ξ₀) t := by
      have h2I : HasDerivAt (fun s : ℝ ↦ 2 * IExt s) (2 * AExt t) t :=
        (hIExt_deriv t).const_mul 2
      have hmul := h2I.exp.const_mul ω
      refine hmul.congr_deriv ?_
      simp only [AExt, Set.projIcc_of_mem hT ht, ξ₀, eT]
      ring
    exact (hasDerivAt_id t).prodMk hexp
  have hcomp_s := (HasFDerivAt.comp_hasDerivAt t hF hγ).hasDerivWithinAt (s := Set.Icc 0 T)
  have hderiv_val :
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dt +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight dξ) (1, 2 * A t * ξ₀) =
      2 * (A t : ℂ) * (ω : ℂ) * dω -
        ((δ ^ 2 / 2 : ℂ) * (ω : ℂ) ^ 2 - Complex.I * (B t : ℂ) * (ω : ℂ) -
          (lam : ℂ) * (characteristicTransform p ω - 1)) := by
    change (1 : ℝ) • dt + (2 * A t * ξ₀ : ℝ) • dξ = _
    simp only [one_smul, Complex.real_smul]
    have hdt : dt = -((δ ^ 2 / 2 : ℂ) * (ω : ℂ) ^ 2 - Complex.I * (B t : ℂ) * (ω : ℂ) -
        (lam : ℂ) * (characteristicTransform p ω - 1)) := by
      have hray_t : ξ₀ * Real.exp (-2 * IExt t) = ω := by
        dsimp only [ξ₀, eT]
        rw [mul_assoc, ← Real.exp_add, show 2 * IExt t + -2 * IExt t = 0 by ring,
          Real.exp_zero, mul_one]
      have hBt : BExt t = B t := by
        dsimp only [BExt]
        rw [Set.projIcc_of_mem hT ht]
      dsimp only [dt, charIntegrand]
      rw [hray_t, hBt]
    have hdξ_eq : ((2 * A t * ξ₀ : ℝ) : ℂ) * dξ = 2 * (A t : ℂ) * (ω : ℂ) * dω := by
      dsimp only [dω, dξ, ξ₀, eT]
      push_cast
      ring
    rw [hdt, hdξ_eq]
    ring
  refine (HasDerivWithinAt.congr
      (f := fun s ↦ charExponentExt δ lam p BExt IExt s (ω * Real.exp (2 * IExt s)))
      hcomp_s (fun s hs ↦ ?_) ?_).congr_deriv hderiv_val
  · simpa only [AExt, BExt, IExt] using
      fundamentalCharExponent_eq_charExponentExt δ lam p (B := B) hT hA hs ω
  · simpa only [AExt, BExt, IExt] using
      fundamentalCharExponent_eq_charExponentExt δ lam p (B := B) hT hA ht ω

/-- Derivative of `ω ↦ fundamentalCharFun δ lam p A B t ω` at `ω = 0` equals
`i * ∫ η in 0..t, exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p)`. -/
theorem hasDerivAt_fundamentalCharFun_zero (δ lam : ℝ) {p A B : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hp : IsJumpDensity p)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun ω ↦ fundamentalCharFun δ lam p A B t ω)
      (Complex.I * ((∫ η in 0..t,
        Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ)) 0 := by
  have haux := (hasDerivAt_fundamentalCharExponent_aux δ lam hT hp hA hB ht 0).1
  set AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  set BExt : ℝ → ℝ := fun u ↦ B (Set.projIcc 0 T hT u)
  set IExt : ℝ → ℝ := fun u ↦ ∫ τ in 0..u, AExt τ
  have hderiv_eq :
      (-∫ η in 0..t, charIntegrandDeriv δ lam p BExt IExt η (0 * Real.exp (2 * IExt t))) *
        (Real.exp (2 * IExt t) : ℂ) =
      Complex.I * ((∫ η in 0..t,
        Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) := by
    have hp0 : characteristicTransformDeriv p 0 = Complex.I * ((jumpMoment1 p : ℝ) : ℂ) := by
      have h1 := (hasDerivAt_characteristicTransform hp.integrable hp.integrable_mul_id 0).deriv
      have h2 := (hasDerivAt_characteristicTransform_zero hp.integrable hp.integrable_mul_id).deriv
      rw [characteristicTransformDeriv, jumpMoment1_def, ← h1]
      exact h2
    have hcongr : (∫ η in 0..t,
        charIntegrandDeriv δ lam p BExt IExt η (0 * Real.exp (2 * IExt t))) =
        ∫ η in 0..t, -Complex.I *
          ((Real.exp (-2 * IExt η) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      have hηm : η ∈ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset ⟨le_rfl, hT⟩ ht hη
      have h0e : (0 : ℝ) * Real.exp (2 * IExt t) * Real.exp (-2 * IExt η) = 0 := by ring
      have hBη : BExt η = B η := by
        dsimp only [BExt]
        rw [Set.projIcc_of_mem hT hηm]
      dsimp only [charIntegrandDeriv]
      rw [h0e, hp0, hBη]
      push_cast
      ring
    have hcongr2 : (∫ η in 0..t,
        ((Real.exp (-2 * IExt η) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) *
          (Real.exp (2 * IExt t) : ℂ)) =
        ((∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) *
          (B η + lam * jumpMoment1 p) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      have hηm : η ∈ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset ⟨le_rfl, hT⟩ ht hη
      have hA_eq : (∫ τ in η..t, A τ) = IExt t - IExt η :=
        intervalIntegral_projIcc_eq hT hA hηm ht
      rw [hA_eq, show 2 * (IExt t - IExt η) = -2 * IExt η + 2 * IExt t by ring, Real.exp_add]
      push_cast
      ring
    have hmul_c : (-∫ η in 0..t,
        charIntegrandDeriv δ lam p BExt IExt η (0 * Real.exp (2 * IExt t))) *
        (Real.exp (2 * IExt t) : ℂ) =
        Complex.I * (∫ η in 0..t,
          ((Real.exp (-2 * IExt η) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) *
            (Real.exp (2 * IExt t) : ℂ)) := by
      have h1 : (-∫ η in 0..t, -Complex.I *
          ((Real.exp (-2 * IExt η) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ)) *
          (Real.exp (2 * IExt t) : ℂ) =
          Complex.I * ((∫ η in 0..t,
            ((Real.exp (-2 * IExt η) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ)) *
            (Real.exp (2 * IExt t) : ℂ)) := by
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [hcongr, h1, ← intervalIntegral.integral_mul_const]
    rw [hmul_c, hcongr2]
  have hexp := haux.cexp
  rw [fundamentalCharExponent_zero_freq δ lam hp A B t, Complex.exp_zero, one_mul, hderiv_eq]
    at hexp
  exact hexp

/-- Multiplying the `ω`-derivative of `fundamentalCharFun` at `ω = 0` by `-i` recovers
`expectationTrajectory A B lam (jumpMoment1 p) 0 t`. -/
theorem neg_I_mul_deriv_fundamentalCharFun_zero (δ lam : ℝ) {p A B : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hp : IsJumpDensity p)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    -Complex.I * deriv (fun ω ↦ fundamentalCharFun δ lam p A B t ω) 0 =
      ((expectationTrajectory A B lam (jumpMoment1 p) 0 t : ℝ) : ℂ) := by
  rw [(hasDerivAt_fundamentalCharFun_zero δ lam hT hp hA hB ht).deriv, expectationTrajectory_def]
  simp only [mul_zero, zero_add]
  calc
    -Complex.I * (Complex.I * ((∫ η in 0..t,
        Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ))
        = (-(Complex.I * Complex.I)) * ((∫ η in 0..t,
            Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) := by ring
    _ = ((∫ η in 0..t,
          Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) := by
          simp

/-- Fundamental characteristic function `fundamentalCharFun` solves the KFFP characteristic PDE
on `[0, T] × ℝ`. -/
theorem fundamentalCharFun_pde (δ lam : ℝ) {p A B : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hp : IsJumpDensity p)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (ω : ℝ) :
    HasDerivAt (fun ξ ↦ fundamentalCharFun δ lam p A B t ξ)
      (deriv (fun ξ ↦ fundamentalCharFun δ lam p A B t ξ) ω) ω ∧
    HasDerivWithinAt (fun s ↦ fundamentalCharFun δ lam p A B s ω)
      (2 * (A t : ℂ) * (ω : ℂ) * deriv (fun ξ ↦ fundamentalCharFun δ lam p A B t ξ) ω -
        ((δ ^ 2 / 2 : ℂ) * (ω : ℂ) ^ 2 - Complex.I * (B t : ℂ) * (ω : ℂ) -
          (lam : ℂ) * (characteristicTransform p ω - 1)) *
          fundamentalCharFun δ lam p A B t ω)
      (Set.Icc 0 T) t := by
  obtain ⟨hEω, hEt⟩ := hasDerivAt_fundamentalCharExponent_aux δ lam hT hp hA hB ht ω
  have hGω : HasDerivAt (fun ξ ↦ fundamentalCharFun δ lam p A B t ξ) _ ω := hEω.cexp
  have hGt : HasDerivWithinAt (fun s ↦ fundamentalCharFun δ lam p A B s ω) _ (Set.Icc 0 T) t :=
    hEt.cexp
  refine ⟨hGω.deriv ▸ hGω, ?_⟩
  refine hGt.congr_deriv ?_
  rw [hGω.deriv, ← fundamentalCharFun_def]
  ring

/-- Characteristic-flow solution `mhat(t, ω) = Ghat(t, ω) * mhat₀(ω * exp (2 * ∫ τ in 0..t, A τ))`
to the KFFP characteristic PDE with initial density `m₀`. -/
noncomputable def kffpCharSolution (δ lam : ℝ) (p A B m₀ : ℝ → ℝ) (t ω : ℝ) : ℂ :=
  fundamentalCharFun δ lam p A B t ω *
    characteristicTransform m₀ (ω * Real.exp (2 * ∫ τ in 0..t, A τ))

/-- Explicit defining formula for `kffpCharSolution`. -/
theorem kffpCharSolution_def (δ lam : ℝ) (p A B m₀ : ℝ → ℝ) (t ω : ℝ) :
    kffpCharSolution δ lam p A B m₀ t ω =
      fundamentalCharFun δ lam p A B t ω *
        characteristicTransform m₀ (ω * Real.exp (2 * ∫ τ in 0..t, A τ)) :=
  rfl

/-- At `t = 0`, `kffpCharSolution` reduces to `characteristicTransform m₀`. -/
@[simp, grind =]
theorem kffpCharSolution_zero_time (δ lam : ℝ) (p A B m₀ : ℝ → ℝ) (ω : ℝ) :
    kffpCharSolution δ lam p A B m₀ 0 ω = characteristicTransform m₀ ω := by
  rw [kffpCharSolution_def, fundamentalCharFun_zero_time, one_mul,
    intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]

/-- At `ω = 0`, `kffpCharSolution` equals `1` whenever `p` is a jump density and `∫ x, m₀ x = 1`. -/
@[simp, grind =]
theorem kffpCharSolution_zero_freq (δ lam : ℝ) {p : ℝ → ℝ} (hp : IsJumpDensity p)
    (A B : ℝ → ℝ) {m₀ : ℝ → ℝ} (hm₀ : ∫ x : ℝ, m₀ x = 1) (t : ℝ) :
    kffpCharSolution δ lam p A B m₀ t 0 = 1 := by
  rw [kffpCharSolution_def, fundamentalCharFun_zero_freq δ lam hp A B t, one_mul, zero_mul,
    characteristicTransform_zero, hm₀, Complex.ofReal_one]

private theorem integrable_of_integral_eq_one {m₀ : ℝ → ℝ} (hm₀ : ∫ x : ℝ, m₀ x = 1) :
    Integrable m₀ := by
  by_contra hnot
  rw [integral_undef hnot] at hm₀
  exact zero_ne_one hm₀

/-- Characteristic-flow expectation and KFFP PDE theorem: `mhat(t, ω)` satisfies the initial
condition, unit normalization `mhat(t, 0) = 1`, the first-moment identity
`-i ∂_ω mhat(t, 0) = expectationTrajectory A B lam (jumpMoment1 p) (∫ x, x * m₀ x) t`,
and the KFFP characteristic PDE on `[0, T] × ℝ`. -/
theorem characteristic_flow_expectation {δ lam T : ℝ} {p A B m₀ : ℝ → ℝ}
    (hT : 0 ≤ T) (hp : IsJumpDensity p)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hm₀_meas : Measurable m₀) (hm₀_int1 : ∫ x : ℝ, m₀ x = 1)
    (hxm₀ : Integrable (fun x : ℝ ↦ x * m₀ x)) :
    let mhat := kffpCharSolution δ lam p A B m₀
    (∀ ω : ℝ, mhat 0 ω = characteristicTransform m₀ ω) ∧
    (∀ t ∈ Set.Icc 0 T, mhat t 0 = 1) ∧
    (∀ t ∈ Set.Icc 0 T, -Complex.I * deriv (mhat t) 0 =
      ((expectationTrajectory A B lam (jumpMoment1 p) (∫ x : ℝ, x * m₀ x) t : ℝ) : ℂ)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ ω : ℝ,
      HasDerivAt (mhat t) (deriv (mhat t) ω) ω ∧
      HasDerivWithinAt (fun s ↦ mhat s ω)
        (2 * (A t : ℂ) * (ω : ℂ) * deriv (mhat t) ω -
          ((δ ^ 2 / 2 : ℂ) * (ω : ℂ) ^ 2 - Complex.I * (B t : ℂ) * (ω : ℂ) -
            (lam : ℂ) * (characteristicTransform p ω - 1)) * mhat t ω)
        (Set.Icc 0 T) t) := by
  intro mhat
  have hm₀_int : Integrable m₀ := integrable_of_integral_eq_one hm₀_int1
  have hm₀_int' : Integrable m₀ := ⟨hm₀_meas.aestronglyMeasurable, hm₀_int.2⟩
  refine ⟨kffpCharSolution_zero_time δ lam p A B m₀,
    fun t _ ↦ kffpCharSolution_zero_freq δ lam hp A B hm₀_int1 t, ?_, ?_⟩
  · intro t ht
    set E0 : ℝ := ∫ x : ℝ, x * m₀ x
    set eT : ℝ := Real.exp (2 * ∫ τ in 0..t, A τ)
    have hG : HasDerivAt (fun ω ↦ fundamentalCharFun δ lam p A B t ω)
        (Complex.I * ((∫ η in 0..t,
          Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ)) 0 :=
      hasDerivAt_fundamentalCharFun_zero δ lam hT hp hA hB ht
    have hlin : HasDerivAt (fun ω : ℝ ↦ ω * eT) eT 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const eT
    have hM0 : HasDerivAt (fun ω ↦ characteristicTransform m₀ (ω * eT))
        ((Complex.I * (E0 : ℂ)) * (eT : ℂ)) 0 := by
      have hbase0 : HasDerivAt (characteristicTransform m₀) (Complex.I * (E0 : ℂ)) (0 * eT) := by
        rw [zero_mul]
        exact hasDerivAt_characteristicTransform_zero hm₀_int' hxm₀
      refine (hbase0.scomp (0 : ℝ) hlin).congr_deriv ?_
      rw [Complex.real_smul, mul_comm]
    have hm_deriv : HasDerivAt (mhat t)
        (Complex.I * ((∫ η in 0..t,
          Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) *
          characteristicTransform m₀ (0 * eT) +
          fundamentalCharFun δ lam p A B t 0 * ((Complex.I * (E0 : ℂ)) * (eT : ℂ))) 0 :=
      hG.mul hM0
    have hG0 : fundamentalCharFun δ lam p A B t 0 = 1 :=
      fundamentalCharFun_zero_freq δ lam hp A B t
    have hM0_0 : characteristicTransform m₀ (0 * eT) = 1 := by
      rw [zero_mul, characteristicTransform_zero, hm₀_int1, Complex.ofReal_one]
    rw [hm_deriv.deriv, hG0, hM0_0, mul_one, one_mul, expectationTrajectory_def]
    push_cast
    calc
      -Complex.I * (Complex.I * ↑(∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) *
          (B η + lam * jumpMoment1 p)) + Complex.I * ↑E0 * ↑eT)
          = (-(Complex.I * Complex.I)) * (↑(∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) *
              (B η + lam * jumpMoment1 p)) + ↑E0 * ↑eT) := by ring
      _ = Complex.exp (2 * ↑(∫ τ in 0..t, A τ)) * ↑E0 +
            ↑(∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) *
              (B η + lam * jumpMoment1 p)) := by
            simp [eT]
            ring
  · intro t ht ω
    set AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
    set IExt : ℝ → ℝ := fun u ↦ ∫ τ in 0..u, AExt τ
    have hAExt : Continuous AExt := continuous_projIcc_comp' hT hA
    have hIExt_deriv : ∀ u : ℝ, HasDerivAt IExt (AExt u) u :=
      fun u ↦ (hAExt.integral_hasStrictDerivAt 0 u).hasDerivAt
    obtain ⟨hGω, hGt⟩ := fundamentalCharFun_pde δ lam hT hp hA hB ht ω
    have hexp_eq : ∀ u ∈ Set.Icc 0 T,
        Real.exp (2 * ∫ τ in 0..u, A τ) = Real.exp (2 * IExt u) := by
      intro u hu
      have hi := intervalIntegral_projIcc_eq hT hA ⟨le_rfl, hT⟩ hu
      dsimp only at hi
      have hi0 : (∫ τ in (0 : ℝ)..0, AExt τ) = 0 := intervalIntegral.integral_same
      rw [hi, hi0, sub_zero]
    set eT : ℝ := Real.exp (2 * IExt t)
    have heT_eq : Real.exp (2 * ∫ τ in 0..t, A τ) = eT := hexp_eq t ht
    have hM0_base_ω := hasDerivAt_characteristicTransform hm₀_int' hxm₀ (ω * eT)
    have hM0_ω : HasDerivAt (fun ξ ↦ characteristicTransform m₀ (ξ * eT))
        ((∫ x : ℝ, Complex.I * (x : ℂ) *
          Complex.exp (Complex.I * (↑(ω * eT) * (x : ℂ))) * (m₀ x : ℂ)) * (eT : ℂ)) ω := by
      have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ * eT) eT ω := by
        simpa using (hasDerivAt_id ω).mul_const eT
      refine (hM0_base_ω.scomp ω hlin).congr_deriv ?_
      rw [Complex.real_smul, mul_comm]
    have hm_ω : HasDerivAt (mhat t)
        (deriv (fun ξ ↦ fundamentalCharFun δ lam p A B t ξ) ω *
          characteristicTransform m₀ (ω * eT) +
          fundamentalCharFun δ lam p A B t ω *
            ((∫ x : ℝ, Complex.I * (x : ℂ) *
              Complex.exp (Complex.I * (↑(ω * eT) * (x : ℂ))) * (m₀ x : ℂ)) * (eT : ℂ))) ω := by
      have hmul := hGω.mul hM0_ω
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [mhat, kffpCharSolution_def]
      rw [heT_eq]
      rfl
    have hM0_t := by
      have h2I : HasDerivAt (fun s : ℝ ↦ 2 * IExt s) (2 * AExt t) t :=
        (hIExt_deriv t).const_mul 2
      have hray : HasDerivAt (fun s : ℝ ↦ ω * Real.exp (2 * IExt s)) (2 * A t * ω * eT) t := by
        refine (h2I.exp.const_mul ω).congr_deriv ?_
        simp only [AExt, Set.projIcc_of_mem hT ht, eT]
        ring
      exact ((hM0_base_ω.scomp t hray).hasDerivWithinAt (s := Set.Icc 0 T)).congr_deriv
        (by rw [Complex.real_smul, mul_comm])
    have hm_t_ext := hGt.mul hM0_t
    have hm_t : HasDerivWithinAt (fun s ↦ mhat s ω)
        (2 * (A t : ℂ) * (ω : ℂ) * deriv (mhat t) ω -
          ((δ ^ 2 / 2 : ℂ) * (ω : ℂ) ^ 2 - Complex.I * (B t : ℂ) * (ω : ℂ) -
            (lam : ℂ) * (characteristicTransform p ω - 1)) * mhat t ω)
        (Set.Icc 0 T) t := by
      refine (hm_t_ext.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
      · dsimp only [mhat, kffpCharSolution_def, Pi.mul_apply, Function.comp_apply]
        rw [hexp_eq s hs]
      · dsimp only [mhat, kffpCharSolution_def, Pi.mul_apply, Function.comp_apply, eT]
        rw [heT_eq]
      · rw [hm_ω.deriv]
        dsimp only [mhat, kffpCharSolution_def, Pi.mul_apply, Function.comp_apply, eT]
        rw [heT_eq]
        push_cast
        ring
    exact ⟨hm_ω.deriv ▸ hm_ω, hm_t⟩

/-- Quantifies the expectation discrepancy when `characteristicTransform m₀ ω` is multiplied by
`fundamentalCharFun δ lam p A B t ω` without transporting `ω` along
`ω * exp (2 * ∫ τ in 0..t, A τ)`. -/
theorem naiveCharSolution_expectation_discrepancy {δ lam T : ℝ} {p A B m₀ : ℝ → ℝ}
    (hT : 0 ≤ T) (hp : IsJumpDensity p)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hm₀_int1 : ∫ x : ℝ, m₀ x = 1) (hxm₀ : Integrable (fun x : ℝ ↦ x * m₀ x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let mhat_naive := fun s ω ↦ fundamentalCharFun δ lam p A B s ω * characteristicTransform m₀ ω;
    -Complex.I * deriv (mhat_naive t) 0 =
      Complex.ofReal
        (expectationTrajectory A B lam (jumpMoment1 p) (∫ x : ℝ, x * m₀ x) t -
          (Real.exp (2 * (∫ τ in 0..t, A τ)) - 1) * (∫ x : ℝ, x * m₀ x)) := by
  intro mhat_naive
  have hm₀_int := integrable_of_integral_eq_one hm₀_int1
  have hG : HasDerivAt (fun ω ↦ fundamentalCharFun δ lam p A B t ω)
      (Complex.I * ((∫ η in 0..t,
        Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ)) 0 :=
    hasDerivAt_fundamentalCharFun_zero δ lam hT hp hA hB ht
  have hM0 := hasDerivAt_characteristicTransform_zero hm₀_int hxm₀
  have hmul : HasDerivAt (mhat_naive t)
      (Complex.I * ((∫ η in 0..t,
        Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p) : ℝ) : ℂ) *
        characteristicTransform m₀ 0 +
        fundamentalCharFun δ lam p A B t 0 *
          (Complex.I * ((∫ x : ℝ, x * m₀ x : ℝ) : ℂ))) 0 :=
    hG.mul hM0
  have hG0 : fundamentalCharFun δ lam p A B t 0 = 1 :=
    fundamentalCharFun_zero_freq δ lam hp A B t
  have hM0_0 : characteristicTransform m₀ 0 = 1 := by
    rw [characteristicTransform_zero, hm₀_int1, Complex.ofReal_one]
  rw [hmul.deriv, hG0, hM0_0, mul_one, one_mul, expectationTrajectory_def]
  push_cast
  calc
    -Complex.I * (Complex.I * ↑(∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) *
        (B η + lam * jumpMoment1 p)) + Complex.I * ↑(∫ x : ℝ, x * m₀ x))
        = (-(Complex.I * Complex.I)) * (↑(∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) *
            (B η + lam * jumpMoment1 p)) + ↑(∫ x : ℝ, x * m₀ x)) := by ring
    _ = Complex.exp (2 * ↑(∫ τ in 0..t, A τ)) * ↑(∫ x : ℝ, x * m₀ x) +
          ↑(∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * jumpMoment1 p)) -
          (Complex.exp (2 * ↑(∫ τ in 0..t, A τ)) - 1) * ↑(∫ x : ℝ, x * m₀ x) := by
          simp; ring

/-! ### 3. Compound Poisson Moments and Affine Jump-Diffusion Expectation Theorem -/

private theorem integrable_and_integral_conv_id {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z : ℝ ↦ z) μ) (hν : Integrable (fun z : ℝ ↦ z) ν) :
    Integrable (fun z : ℝ ↦ z) (μ ∗ ν) ∧
      (∫ z : ℝ, z ∂(μ ∗ ν) = ∫ z : ℝ, z ∂μ + ∫ z : ℝ, z ∂ν) ∧
      (∫ z : ℝ, ‖z‖ ∂(μ ∗ ν) ≤ ∫ z : ℝ, ‖z‖ ∂μ + ∫ z : ℝ, ‖z‖ ∂ν) := by
  have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_add
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) := hμ.comp_fst ν
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) := hν.comp_snd μ
  have hsum : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod ν) := h1.add h2
  have hint_conv : Integrable (fun z : ℝ ↦ z) (μ ∗ ν) :=
    (integrable_map_measure (by fun_prop) hadd_meas.aemeasurable).mpr hsum
  have hint_eq : ∫ z : ℝ, z ∂(μ ∗ ν) = ∫ z : ℝ, z ∂μ + ∫ z : ℝ, z ∂ν := by
    rw [Measure.conv, integral_map hadd_meas.aemeasurable (by fun_prop),
      integral_add h1 h2, integral_fun_fst (f := fun z : ℝ ↦ z),
      integral_fun_snd (f := fun z : ℝ ↦ z)]
    simp
  have hnorm_le : ∫ z : ℝ, ‖z‖ ∂(μ ∗ ν) ≤ ∫ z : ℝ, ‖z‖ ∂μ + ∫ z : ℝ, ‖z‖ ∂ν := by
    rw [Measure.conv, integral_map hadd_meas.aemeasurable (by fun_prop)]
    calc
      ∫ p : ℝ × ℝ, ‖p.1 + p.2‖ ∂(μ.prod ν)
          ≤ ∫ p : ℝ × ℝ, (‖p.1‖ + ‖p.2‖) ∂(μ.prod ν) :=
            integral_mono hsum.norm (h1.norm.add h2.norm) fun p ↦ norm_add_le p.1 p.2
      _ = ∫ p : ℝ × ℝ, ‖p.1‖ ∂(μ.prod ν) + ∫ p : ℝ × ℝ, ‖p.2‖ ∂(μ.prod ν) :=
            integral_add h1.norm h2.norm
      _ = ∫ z : ℝ, ‖z‖ ∂μ + ∫ z : ℝ, ‖z‖ ∂ν := by
            rw [integral_fun_fst (f := fun z : ℝ ↦ ‖z‖),
              integral_fun_snd (f := fun z : ℝ ↦ ‖z‖)]
            simp
  exact ⟨hint_conv, hint_eq, hnorm_le⟩

private theorem convolutionPower_id_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ ↦ z) μ) (n : ℕ) :
    Integrable (fun z : ℝ ↦ z) (μ.convolutionPower n) ∧
      (∫ z : ℝ, z ∂(μ.convolutionPower n) = (n : ℝ) * ∫ z : ℝ, z ∂μ) ∧
      (∫ z : ℝ, ‖z‖ ∂(μ.convolutionPower n) ≤ (n : ℝ) * ∫ z : ℝ, ‖z‖ ∂μ) := by
  induction n with
  | zero =>
      rw [Measure.convolutionPower_zero]
      refine ⟨integrable_dirac (by simp), ?_, ?_⟩
      · rw [integral_dirac]; simp
      · rw [integral_dirac]; simp
  | succ n ih =>
      rw [Measure.convolutionPower_succ]
      obtain ⟨hc, he, hn⟩ := integrable_and_integral_conv_id ih.1 hμ
      refine ⟨hc, ?_, ?_⟩
      · rw [he, ih.2.1]; push_cast; ring
      · have hle : ∫ z : ℝ, ‖z‖ ∂(μ.convolutionPower n) + ∫ z : ℝ, ‖z‖ ∂μ ≤
            ((n + 1 : ℕ) : ℝ) * ∫ z : ℝ, ‖z‖ ∂μ := by
          push_cast
          linarith [ih.2.2]
        exact hn.trans hle

/-- For any probability measure `μ` on `ℝ` with integrable identity and any `r : ℝ≥0`, the
identity is integrable under `TauCeti.Probability.compoundPoissonMeasure r μ` with expectation
`(r : ℝ) * ∫ z, z ∂μ`. -/
theorem integral_compoundPoissonMeasure_id (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ ↦ z) μ) (r : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z) (TauCeti.Probability.compoundPoissonMeasure r μ) ∧
      ∫ z : ℝ, z ∂(TauCeti.Probability.compoundPoissonMeasure r μ) =
        (r : ℝ) * ∫ z : ℝ, z ∂μ := by
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp only [w]; positivity
  let g : ℕ → ℝ := fun n ↦ w n * (n : ℝ)
  have hg_hasSum : HasSum g (r : ℝ) := by
    have h1 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
    simpa [g, w, Nat.descFactorial_one] using h1
  have hint_term : ∀ n : ℕ, Integrable (fun z : ℝ ↦ z)
      (ENNReal.ofReal (w n) • μ.convolutionPower n) :=
    fun n ↦ (convolutionPower_id_moment μ hμ n).1.smul_measure ENNReal.ofReal_ne_top
  have hnorm_sum : Summable (fun n : ℕ ↦
      ∫ z : ℝ, ‖z‖ ∂(ENNReal.ofReal (w n) • μ.convolutionPower n)) := by
    have hbound : Summable (fun n : ℕ ↦ g n * ∫ z : ℝ, ‖z‖ ∂μ) :=
      hg_hasSum.summable.mul_right (∫ z : ℝ, ‖z‖ ∂μ)
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hbound
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg n), smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (convolutionPower_id_moment μ hμ n).2.2 (hw_nonneg n)
  have hint_cp : Integrable (fun z : ℝ ↦ z)
      (TauCeti.Probability.compoundPoissonMeasure r μ) := by
    rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum]
    exact integrable_sum_measure hint_term hnorm_sum
  refine ⟨hint_cp, ?_⟩
  rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum, integral_sum_measure (by
    rw [← TauCeti.Probability.compoundPoissonMeasure_eq_sum]
    exact hint_cp)]
  have hterm_eq : (fun n : ℕ ↦ ∫ z : ℝ, z ∂(ENNReal.ofReal (w n) • μ.convolutionPower n)) =
      fun n : ℕ ↦ g n * ∫ z : ℝ, z ∂μ := by
    ext n
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg n), smul_eq_mul,
      (convolutionPower_id_moment μ hμ n).2.1, mul_assoc]
  rw [hterm_eq, tsum_mul_right, hg_hasSum.tsum_eq]

private theorem isProbabilityMeasure_jumpDensityMeasure {p : ℝ → ℝ} (hp : IsJumpDensity p) :
    IsProbabilityMeasure (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (p z))) := by
  rcases isJumpDensity_iff.mp hp with ⟨_, hp_nonneg, hp_int, _⟩
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable (Filter.Eventually.of_forall hp_nonneg),
    hp_int, ENNReal.ofReal_one]

private theorem integrable_and_integral_jumpDensityMeasure_id {p : ℝ → ℝ} (hp : IsJumpDensity p) :
    let μ := volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (p z))
    Integrable (fun z : ℝ ↦ z) μ ∧ ∫ z : ℝ, z ∂μ = jumpMoment1 p := by
  intro μ
  rcases isJumpDensity_iff.mp hp with ⟨hp_meas, hp_nonneg, _, _⟩
  have hp_ae : ∀ᵐ z ∂volume, ENNReal.ofReal (p z) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint : Integrable (fun z : ℝ ↦ z) μ := by
    rw [integrable_withDensity_iff hp_meas.ennreal_ofReal hp_ae]
    refine hp.integrable_mul_id.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [ENNReal.toReal_ofReal (hp_nonneg z)]
  have heq : ∫ z : ℝ, z ∂μ = jumpMoment1 p := by
    have hp_nn : Measurable (fun z : ℝ ↦ Real.toNNReal (p z)) := hp_meas.real_toNNReal
    have hwith : μ = volume.withDensity (fun z : ℝ ↦ ((Real.toNNReal (p z) : ℝ≥0) : ℝ≥0∞)) := by
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [ENNReal.ofReal_eq_coe_nnreal (hp_nonneg z)]
      congr 1
      exact Subtype.ext (Real.coe_toNNReal (p z) (hp_nonneg z)).symm
    rw [hwith, integral_withDensity_eq_integral_smul hp_nn, jumpMoment1_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hp_nonneg z), mul_comm]
  exact ⟨hint, heq⟩

/-- Filtered jump-diffusion driver `(W, J)` with jump intensity `lam` and jump density `p` on
`(Ω, ℱ, P)`: `W` is a filtered pre-Brownian motion relative to `ℱ`, `J` is `ℱ`-adapted and starts
at `0` almost surely, and increments `J t - J s` (`s ≤ t`) are independent of `ℱ s` with compound
Poisson law of rate `lam * (t - s)` and jump density `p`. -/
structure IsJumpDiffusionDriver {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W J : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (lam : ℝ) (p : ℝ → ℝ) : Prop where
  /-- `W` is a filtered pre-Brownian motion relative to `ℱ` under `P`. -/
  brownian : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P
  /-- `J` is adapted to `ℱ`. -/
  jump_adapted : Adapted ℱ J
  /-- `J 0 = 0` almost surely under `P`. -/
  jump_zero : J 0 =ᵐ[P] 0
  /-- Increments `J t - J s` (`s ≤ t`) are independent of `ℱ s`. -/
  jump_indep_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ J t ω - J s ω) inferInstance) (ℱ s) P
  /-- Increments `J t - J s` (`s ≤ t`) follow the compound Poisson law with rate `lam * (t - s)`
  and jump density `p`. -/
  jump_hasLaw_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    HasLaw (fun ω ↦ J t ω - J s ω)
      (TauCeti.Probability.compoundPoissonMeasure
        ((lam * ((t - s : ℝ≥0) : ℝ)).toNNReal)
        (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (p z)))) P

/-- Characterization of `IsJumpDiffusionDriver`. -/
@[grind =]
theorem isJumpDiffusionDriver_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {lam : ℝ} {p : ℝ → ℝ} :
    IsJumpDiffusionDriver ℱ W J P lam p ↔
      TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P ∧
      Adapted ℱ J ∧
      (J 0 =ᵐ[P] 0) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ J t ω - J s ω) inferInstance) (ℱ s) P) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        HasLaw (fun ω ↦ J t ω - J s ω)
          (TauCeti.Probability.compoundPoissonMeasure
            ((lam * ((t - s : ℝ≥0) : ℝ)).toNNReal)
            (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (p z)))) P) :=
  ⟨fun h ↦ ⟨h.brownian, h.jump_adapted, h.jump_zero, h.jump_indep_sub, h.jump_hasLaw_sub⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Solution predicate for the affine feedback jump-diffusion SDE
`dX_t = (2 A(t) X_t + B(t)) dt + δ dW_t + dJ_t` on `[0, T]` with initial condition `X₀`,
requiring integrability of `X₀` and `X t`, joint product integrability of `(s, ω) ↦ 2 A(s) X_s(ω)
+ B(s)` on `[0, T] × Ω` for Fubini's theorem, and the `P`-a.e. integral SDE identity on `[0, T]`. -/
structure SolvesAffineJumpDiffusionSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (W J : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) (A B : ℝ → ℝ) (δ : ℝ)
    (X₀ : Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Initial state `X₀` is `P`-integrable. -/
  integrable_init : Integrable X₀ P
  /-- State `X t` is `P`-integrable at every `t ∈ [0, T]`. -/
  integrable_eval : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Integrable (X t) P
  /-- Drift integrand `(s, ω) ↦ 2 A(s) X_s(ω) + B(s)` is jointly integrable on `[0, T] × Ω`. -/
  integrable_drift_prod :
    IntegrableOn
      (fun q : ℝ × Ω ↦ 2 * A q.1 * X q.1.toNNReal q.2 + B q.1)
      (Set.Icc (0 : ℝ) (T : ℝ) ×ˢ Set.univ)
      (volume.prod P)
  /-- Integral form of the affine jump-diffusion SDE holds `P`-almost surely at every
  `t ∈ [0, T]`. -/
  sde_ae : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ᵐ ω ∂P,
    X t ω = X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * X s.toNNReal ω + B s) +
      δ * W t ω + J t ω

/-- Characterization of `SolvesAffineJumpDiffusionSDE`. -/
@[grind =]
theorem solvesAffineJumpDiffusionSDE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} {A B : ℝ → ℝ} {δ : ℝ}
    {X₀ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} :
    SolvesAffineJumpDiffusionSDE W J P T A B δ X₀ X ↔
      Integrable X₀ P ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, Integrable (X t) P) ∧
      IntegrableOn
        (fun q : ℝ × Ω ↦ 2 * A q.1 * X q.1.toNNReal q.2 + B q.1)
        (Set.Icc (0 : ℝ) (T : ℝ) ×ˢ Set.univ)
        (volume.prod P) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ᵐ ω ∂P,
        X t ω = X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * X s.toNNReal ω + B s) +
          δ * W t ω + J t ω) :=
  ⟨fun h ↦ ⟨h.integrable_init, h.integrable_eval, h.integrable_drift_prod, h.sde_ae⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private theorem integrable_drift_on_uIoc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {A B : ℝ → ℝ} {δ : ℝ} {X₀ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : SolvesAffineJumpDiffusionSDE W J P T A B δ X₀ X)
    {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ 2 * A s * X s.toNNReal ω + B s)
      ((volume.restrict (Set.uIoc 0 u)).prod P) := by
  have hp0 := hX.integrable_drift_prod
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hp0
  have hsub : Set.uIoc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) (T : ℝ) := by
    rw [Set.uIoc_of_le hu0]
    exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right huT)
  exact hp0.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)

private theorem intervalIntegrable_drift_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {A B : ℝ → ℝ} {δ : ℝ} {X₀ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : SolvesAffineJumpDiffusionSDE W J P T A B δ X₀ X)
    {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    IntervalIntegrable (fun s ↦ 2 * A s * (∫ ω, X s.toNNReal ω ∂P) + B s) volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0]
  have hleft := (integrable_drift_on_uIoc hX hu0 huT).integral_prod_left
  rw [Set.uIoc_of_le hu0] at hleft
  refine hleft.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
  dsimp only [Function.uncurry_def]
  have hs_nn : s.toNNReal ∈ Set.Icc (0 : ℝ≥0) T :=
    ⟨(zero_le : (0 : ℝ≥0) ≤ _), Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans huT)⟩
  rw [integral_add ((hX.integrable_eval s.toNNReal hs_nn).const_mul _) (integrable_const _),
    integral_const_mul, integral_const]
  simp

private theorem sde_expectation_integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {lam δ : ℝ} {p A B : ℝ → ℝ} {X₀ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hlam : 0 ≤ lam) (hp : IsJumpDensity p)
    (hdriver : IsJumpDiffusionDriver ℱ W J P lam p)
    (hX : SolvesAffineJumpDiffusionSDE W J P T A B δ X₀ X)
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) :
    ∫ ω, X t ω ∂P =
      (∫ ω, X₀ ω ∂P) +
        ∫ s in (0 : ℝ)..(t : ℝ),
          2 * A s * (∫ ω, X s.toNNReal ω ∂P) + B s + lam * jumpMoment1 p := by
  let μ_p := volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (p z))
  let _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_jumpDensityMeasure hp
  obtain ⟨hμ_int, hμ_eq⟩ := integrable_and_integral_jumpDensityMeasure_id hp
  set r : ℝ≥0 := (lam * ((t - 0 : ℝ≥0) : ℝ)).toNNReal
  obtain ⟨hcp_int, hcp_eq⟩ := integral_compoundPoissonMeasure_id μ_p hμ_int r
  have hJ_law : HasLaw (J t) (TauCeti.Probability.compoundPoissonMeasure r μ_p) P := by
    have hsub := hdriver.jump_hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ t)
    refine hsub.congr ?_
    filter_upwards [hdriver.jump_zero] with ω hω
    simp [hω]
  have hJ_int : Integrable (J t) P := hJ_law.integrable hcp_int
  have hJ_exp : ∫ ω, J t ω ∂P = lam * (t : ℝ) * jumpMoment1 p := by
    rw [hJ_law.integral_eq, hcp_eq, hμ_eq]
    have hnn : 0 ≤ lam * (t : ℝ) := mul_nonneg hlam (NNReal.coe_nonneg _)
    simp only [r, tsub_zero, Real.coe_toNNReal _ hnn]
  have hW_int : Integrable (fun ω ↦ δ * W t ω) P :=
    (hdriver.brownian.toIsPreBrownianReal.integrable_eval t).const_mul δ
  have hW_exp : ∫ ω, δ * W t ω ∂P = 0 := by
    rw [integral_const_mul, hdriver.brownian.toIsPreBrownianReal.integral_eval t, mul_zero]
  have h_prod_t := integrable_drift_on_uIoc hX (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr ht.2)
  have hdrift_int : Integrable
      (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * X s.toNNReal ω + B s) P := by
    have heq : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * X s.toNNReal ω + B s) =
        fun x ↦ ∫ y in Set.uIoc 0 (t : ℝ),
          ((Function.uncurry fun s ω ↦ 2 * A s * X s.toNNReal ω + B s) ∘ Prod.swap) (x, y) := by
      ext ω
      simp only [Function.comp_apply, Function.uncurry_def, Prod.swap_prod_mk]
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
        Set.uIoc_of_le (NNReal.coe_nonneg t)]
    rw [heq]
    exact h_prod_t.swap.integral_prod_left
  have hdrift_exp :
      (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * X s.toNNReal ω + B s) ∂P) =
        ∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * (∫ ω, X s.toNNReal ω ∂P) + B s := by
    rw [← MeasureTheory.intervalIntegral_integral_swap h_prod_t]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t), Set.mem_Icc] at hs
    have hs_nn : s.toNNReal ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨(zero_le : (0 : ℝ≥0) ≤ _),
        Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))⟩
    have hXs_int : Integrable (fun ω ↦ 2 * A s * X s.toNNReal ω) P :=
      (hX.integrable_eval s.toNNReal hs_nn).const_mul (2 * A s)
    rw [integral_add hXs_int (integrable_const (B s)), integral_const_mul, integral_const]
    simp
  have h12 : Integrable
      (fun ω ↦ X₀ ω + ∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * X s.toNNReal ω + B s) P :=
    hX.integrable_init.add hdrift_int
  have h123 : Integrable
      (fun ω ↦ (X₀ ω + ∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * X s.toNNReal ω + B s) +
        δ * W t ω) P :=
    h12.add hW_int
  rw [integral_congr_ae (hX.sde_ae t ht), integral_add h123 hJ_int, integral_add h12 hW_int,
    integral_add hX.integrable_init hdrift_int, hdrift_exp, hW_exp, hJ_exp, add_zero]
  have hconst_int : (∫ s in (0 : ℝ)..(t : ℝ), lam * jumpMoment1 p) =
      lam * (t : ℝ) * jumpMoment1 p := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hint_s := intervalIntegrable_drift_expectation hX
    (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr ht.2)
  rw [← hconst_int, add_assoc, ← intervalIntegral.integral_add hint_s intervalIntegrable_const]

/-- Continuity of the expectation trajectory `t ↦ ∫ ω, X t ω ∂P` on `[0, T]` for any solution `X`
to the affine jump-diffusion SDE driven by `(W, J)`. -/
theorem SolvesAffineJumpDiffusionSDE.continuousOn_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {lam δ : ℝ} {p A B : ℝ → ℝ} {X₀ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hlam : 0 ≤ lam) (hp : IsJumpDensity p)
    (hdriver : IsJumpDiffusionDriver ℱ W J P lam p)
    (hX : SolvesAffineJumpDiffusionSDE W J P T A B δ X₀ X) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ ω, X t ω ∂P) (Set.Icc (0 : ℝ≥0) T) := by
  have hint_T : IntervalIntegrable
      (fun s ↦ 2 * A s * (∫ ω, X s.toNNReal ω ∂P) + B s + lam * jumpMoment1 p)
      volume 0 (T : ℝ) :=
    (intervalIntegrable_drift_expectation hX (NNReal.coe_nonneg T) le_rfl).add
      intervalIntegrable_const
  have hprim : ContinuousOn
      (fun u : ℝ ↦ (∫ ω, X₀ ω ∂P) +
        ∫ s in 0..u, 2 * A s * (∫ ω, X s.toNNReal ω ∂P) + B s + lam * jumpMoment1 p)
      (Set.Icc (0 : ℝ) (T : ℝ)) := by
    refine continuousOn_const.add ?_
    have hint_uIcc : IntegrableOn
        (fun s ↦ 2 * A s * (∫ ω, X s.toNNReal ω ∂P) + B s + lam * jumpMoment1 p)
        (Set.uIcc 0 (T : ℝ)) volume := by
      rw [Set.uIcc_of_le (NNReal.coe_nonneg T)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)).mp hint_T
    have hc := intervalIntegral.continuousOn_primitive_interval hint_uIcc
    rwa [Set.uIcc_of_le (NNReal.coe_nonneg T)] at hc
  have hcomp : ContinuousOn
      (fun t : ℝ≥0 ↦ (∫ ω, X₀ ω ∂P) +
        ∫ s in (0 : ℝ)..(t : ℝ), 2 * A s * (∫ ω, X s.toNNReal ω ∂P) + B s + lam * jumpMoment1 p)
      (Set.Icc (0 : ℝ≥0) T) :=
    hprim.comp NNReal.continuous_coe.continuousOn fun t ht ↦
      ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht.2⟩
  exact hcomp.congr fun t ht ↦ sde_expectation_integral_eq hlam hp hdriver hX ht

/-- Expectation trajectory of an affine jump-diffusion process on `[0, T]`: for every `t ∈ [0, T]`,
`∫ ω, X t ω ∂P = expectationTrajectory A B lam (jumpMoment1 p) (∫ ω, X₀ ω ∂P) (t : ℝ)`. -/
theorem theorem1_jumpDiffusion_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {lam δ : ℝ} {p A B : ℝ → ℝ} {X₀ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hlam : 0 ≤ lam) (hp : IsJumpDensity p)
    (hdriver : IsJumpDiffusionDriver ℱ W J P lam p)
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) (T : ℝ)))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) (T : ℝ)))
    (hX : SolvesAffineJumpDiffusionSDE W J P T A B δ X₀ X)
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) :
    ∫ ω, X t ω ∂P =
      expectationTrajectory A B lam (jumpMoment1 p) (∫ ω, X₀ ω ∂P) (t : ℝ) := by
  let E : ℝ → ℝ := fun u ↦ ∫ ω, X u.toNNReal ω ∂P
  let F : ℝ → ℝ := expectationTrajectory A B lam (jumpMoment1 p) (∫ ω, X₀ ω ∂P)
  have hE_cont_nn : ContinuousOn (fun s : ℝ≥0 ↦ ∫ ω, X s ω ∂P) (Set.Icc (0 : ℝ≥0) T) :=
    hX.continuousOn_expectation hlam hp hdriver
  have hE_cont : ContinuousOn E (Set.Icc (0 : ℝ) (T : ℝ)) :=
    hE_cont_nn.comp continuous_real_toNNReal.continuousOn fun u hu ↦
      ⟨(zero_le : (0 : ℝ≥0) ≤ _), Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
  have hg_cont : ContinuousOn
      (fun s : ℝ ↦ 2 * A s * E s + B s + lam * jumpMoment1 p) (Set.Icc (0 : ℝ) (T : ℝ)) :=
    (((continuousOn_const.mul hA).mul hE_cont).add hB).add continuousOn_const
  have hg_int : IntervalIntegrable
      (fun s : ℝ ↦ 2 * A s * E s + B s + lam * jumpMoment1 p) volume 0 (T : ℝ) :=
    hg_cont.intervalIntegrable_of_Icc (NNReal.coe_nonneg T)
  have hE_eq_int : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ),
      E u = (∫ ω, X₀ ω ∂P) +
        ∫ s in 0..u, 2 * A s * E s + B s + lam * jumpMoment1 p := by
    intro u hu
    have hu_nn : u.toNNReal ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨(zero_le : (0 : ℝ≥0) ≤ _), Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
    have heq := sde_expectation_integral_eq hlam hp hdriver hX hu_nn
    simpa [E, Real.coe_toNNReal u hu.1] using heq
  have hE0 : E 0 = ∫ ω, X₀ ω ∂P := by
    have h0 := hE_eq_int 0 ⟨le_rfl, NNReal.coe_nonneg T⟩
    simpa using h0
  have hE_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ),
      HasDerivWithinAt E (2 * A u * E u + B u + lam * jumpMoment1 p)
        (Set.Icc (0 : ℝ) (T : ℝ)) u := by
    intro u hu
    let _ : Fact (u ∈ Set.Icc (0 : ℝ) (T : ℝ)) := ⟨hu⟩
    have hsub : Set.uIcc 0 u ⊆ Set.uIcc 0 (T : ℝ) := by
      rw [Set.uIcc_of_le (NNReal.coe_nonneg T)]
      exact Set.ordConnected_Icc.uIcc_subset ⟨le_rfl, NNReal.coe_nonneg T⟩ hu
    have hftc := (intervalIntegral.integral_hasDerivWithinAt_right
      (s := Set.Icc (0 : ℝ) (T : ℝ)) (t := Set.Icc (0 : ℝ) (T : ℝ))
      (hg_int.mono_set hsub) (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
      (hg_cont u hu)).const_add (∫ ω, X₀ ω ∂P)
    exact hftc.congr (fun v hv ↦ hE_eq_int v hv) (hE_eq_int u hu)
  have hF_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ),
      HasDerivWithinAt F (2 * A u * F u + B u + lam * jumpMoment1 p)
        (Set.Icc (0 : ℝ) (T : ℝ)) u :=
    hasDerivWithinAt_expectationTrajectory (NNReal.coe_nonneg T) hA hB
  have hD_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ),
      HasDerivWithinAt (fun v ↦ E v - F v) ((2 * A u) • (E u - F u))
        (Set.Icc (0 : ℝ) (T : ℝ)) u := by
    intro u hu
    refine ((hE_deriv u hu).sub (hF_deriv u hu)).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hD_sol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul Set.ordConnected_Icc
    (continuousOn_const.mul hA) hD_deriv ⟨le_rfl, NNReal.coe_nonneg T⟩
    ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht.2⟩
  have hD0 : E 0 - F 0 = 0 := by
    rw [hE0]
    simp [F, expectationTrajectory_zero]
  rw [hD0, smul_zero, sub_eq_zero] at hD_sol
  simpa [E, F, Real.toNNReal_coe] using hD_sol

/-- Zero-rate pure-diffusion witness: any filtered pre-Brownian motion `(ℱ, W, P)` together with
the zero jump process yields an `IsJumpDiffusionDriver` at rate `lam = 0`. -/
theorem isJumpDiffusionDriver_of_zero_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (p : ℝ → ℝ) :
    IsJumpDiffusionDriver ℱ W (fun _ _ ↦ 0) P 0 p where
  brownian := hW
  jump_adapted := adapted_const ℱ 0
  jump_zero := Filter.EventuallyEq.rfl
  jump_indep_sub s t _ := by
    have hbot : MeasurableSpace.comap (fun _ : Ω ↦ (0 : ℝ) - 0) inferInstance = ⊥ :=
      MeasurableSpace.comap_const (0 - 0 : ℝ)
    rw [hbot]
    exact indep_bot_left (ℱ s)
  jump_hasLaw_sub s t _ := by
    simp only [zero_mul, Real.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero,
      sub_self]
    exact hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl

/-- Non-vacuity witness for `SolvesAffineJumpDiffusionSDE`: for any `IsJumpDiffusionDriver`
`(ℱ, W, J, P, lam, p)` with `0 ≤ lam`, jump density `p`, continuous drift `B`, and integrable `X₀`,
the explicit jump-diffusion process `X t ω = X₀ ω + ∫ s in 0..t, B s + δ * W t ω + J t ω`
solves the affine SDE with `A = 0`. -/
theorem solvesAffineJumpDiffusionSDE_of_zero_A {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W J : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {lam δ : ℝ} {p B : ℝ → ℝ} {X₀ : Ω → ℝ}
    (hp : IsJumpDensity p) (hdriver : IsJumpDiffusionDriver ℱ W J P lam p)
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) (T : ℝ))) (hX₀ : Integrable X₀ P) :
    SolvesAffineJumpDiffusionSDE W J P T (fun _ ↦ 0) B δ X₀
      (fun t ω ↦ X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), B s) + δ * W t ω + J t ω) := by
  let μ_p := volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (p z))
  let _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_jumpDensityMeasure hp
  obtain ⟨hμ_int, _⟩ := integrable_and_integral_jumpDensityMeasure_id hp
  refine ⟨hX₀, ?_, ?_, ?_⟩
  · intro t _
    have hJ_law : HasLaw (J t)
        (TauCeti.Probability.compoundPoissonMeasure
          ((lam * ((t - 0 : ℝ≥0) : ℝ)).toNNReal) μ_p) P := by
      refine (hdriver.jump_hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ t)).congr ?_
      filter_upwards [hdriver.jump_zero] with ω hω
      simp [hω]
    have hJ_int : Integrable (J t) P :=
      hJ_law.integrable (integral_compoundPoissonMeasure_id μ_p hμ_int _).1
    exact ((hX₀.add (integrable_const _)).add
      ((hdriver.brownian.toIsPreBrownianReal.integrable_eval t).const_mul δ)).add hJ_int
  · have hB_int : Integrable B (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) :=
      hB.integrableOn_Icc.integrable
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    have hcomp := hB_int.comp_fst P
    refine hcomp.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    simp
  · intro t _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp

end Papers.arxiv_2108_00244

end
