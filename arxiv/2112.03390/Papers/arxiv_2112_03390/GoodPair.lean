module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Seshadri, Stephen Becker, "On the
   computation of a non-parametric estimator by convex optimization", arXiv:2112.03390,
   https://arxiv.org/abs/2112.03390v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Akshay Seshadri and Stephen Becker, "On the computation of a non-parametric estimator
by convex optimization", arXiv:2112.03390 (v1, 2021-12-06), https://arxiv.org/abs/2112.03390v1.
Copyright © 2021 Akshay Seshadri and Stephen Becker; licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per Section 5
(Disclaimer of Warranties and Limitation of Liability). This Lean 4 file is an AI-generated
formalization adapted and modified from the source preprint; no endorsement by the original authors
is implied.
-/

public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Good Pairs, Hellinger Variational Duality, and $\epsilon$-Risk

This module formalizes the parametric estimation foundation for `arXiv:2112.03390v1`: probability
densities and their induced probability measures, the log-moment-generating functional
$F_\phi(\mu)$, Juditsky–Nemirovski good pairs $(\mathcal{D}, \mathcal{F})$, Hellinger affinity and
its log-moment-generating variational duality, and the $\epsilon$-risk, minimax risk, and affine
risk of real-valued estimators of linear functionals.

## Main declarations

* `Papers.arxiv_2112_03390.IsProbabilityDensity`, `Papers.arxiv_2112_03390.densityMeasure`,
  `Papers.arxiv_2112_03390.integral_pos_of_forall_pos`: real-valued probability densities with
  respect to a reference measure $\mathbb{P}$, induced probability measures, integration identities,
  and strict positivity of integrals of everywhere positive functions.
* `Papers.arxiv_2112_03390.logMgf`,
  `Papers.arxiv_2112_03390.logMgf_zero_of_isProbabilityDensity`,
  `Papers.arxiv_2112_03390.logMgf_congr_ae`, `Papers.arxiv_2112_03390.logMgf_add_const`:
  the log-moment-generating functional $F_\phi(\mu) = \ln \int \exp(\phi(\omega)) p_\mu(\omega)
  \, \mathbb{P}(d\omega)$ and its shift and almost-everywhere invariance properties.
* `Papers.arxiv_2112_03390.IsGoodPair`,
  `Papers.arxiv_2112_03390.IsGoodPair.integral_exp_mul_pos`,
  `Papers.arxiv_2112_03390.IsGoodPair.continuousOn_logMgf`,
  `Papers.arxiv_2112_03390.IsGoodPair.convexOn_logMgf_subspace`,
  `Papers.arxiv_2112_03390.IsGoodPair.continuous_logMgf_subspace`: good pairs of parametric
  density families and finite-dimensional estimator spaces, with concavity/continuity in the
  parameter and convexity/continuity on the estimator subspace.
* `Papers.arxiv_2112_03390.hellingerAffinity`,
  `Papers.arxiv_2112_03390.ofReal_hellingerAffinity_eq_ehellingerAffinity`,
  `Papers.arxiv_2112_03390.halfLogRatio`,
  `Papers.arxiv_2112_03390.two_mul_log_hellingerAffinity_le_add_logMgf`,
  `Papers.arxiv_2112_03390.isLeast_add_logMgf`,
  `Papers.arxiv_2112_03390.sInf_add_logMgf_eq_two_mul_log_hellingerAffinity`,
  `Papers.arxiv_2112_03390.IsGoodPair.concaveOn_log_hellingerAffinity`,
  `Papers.arxiv_2112_03390.IsGoodPair.continuousOn_log_hellingerAffinity`: Hellinger affinity,
  bridge to `InformationTheory.ehellingerAffinity`, variational minimization at the half-log
  likelihood ratio, and joint concavity and continuity of $\ln \mathrm{AffH}(\mu, \nu)$ on
  $\mathcal{M} \times \mathcal{M}$.
* `Papers.arxiv_2112_03390.worstCaseTailProb`, `Papers.arxiv_2112_03390.epsRiskSet`,
  `Papers.arxiv_2112_03390.epsRisk`, `Papers.arxiv_2112_03390.minimaxEpsRisk`,
  `Papers.arxiv_2112_03390.affineEpsRisk`, `Papers.arxiv_2112_03390.bddBelow_epsRiskSet`,
  `Papers.arxiv_2112_03390.nonempty_epsRiskSet_of_measurable`,
  `Papers.arxiv_2112_03390.epsRisk_nonneg`, `Papers.arxiv_2112_03390.minimaxEpsRisk_nonneg`,
  `Papers.arxiv_2112_03390.minimaxEpsRisk_le_affineEpsRisk`: worst-case tail probability,
  $\epsilon$-risk, minimax optimal risk, and affine risk, with boundedness below and nonemptiness
  via Hellinger–total variation covering of compact state sets.
* `Papers.arxiv_2112_03390.isGoodPair_bernoulli_Ioo`: concrete good-pair instance for discrete
  Bernoulli densities parameterized by $(0, 1)$.

## Source correspondence

* `arXiv:2112.03390v1`, Section 1:
  * Parametric density setup and Definition 1:
    `Papers.arxiv_2112_03390.IsProbabilityDensity`,
    `Papers.arxiv_2112_03390.densityMeasure`, `Papers.arxiv_2112_03390.logMgf`,
    `Papers.arxiv_2112_03390.IsGoodPair`.
  * Definition 2 ($\epsilon$-risk, minimax risk, affine risk):
    `Papers.arxiv_2112_03390.worstCaseTailProb`, `Papers.arxiv_2112_03390.epsRiskSet`,
    `Papers.arxiv_2112_03390.epsRisk`, `Papers.arxiv_2112_03390.minimaxEpsRisk`,
    `Papers.arxiv_2112_03390.affineEpsRisk`.
  * Example 1 (discrete distributions): `Papers.arxiv_2112_03390.isGoodPair_bernoulli_Ioo`.
* `arXiv:2112.03390v1`, Section 2:
  * Eq. `\label{eqn:affH}` and Proposition 1 (`\label{prop:Phi_r_saddle_point_xy_alpha}`, Hellinger
    variational identity, positivity, concavity, and continuity):
    `Papers.arxiv_2112_03390.hellingerAffinity`, `Papers.arxiv_2112_03390.halfLogRatio`,
    `Papers.arxiv_2112_03390.IsGoodPair.hellingerAffinity_pos`,
    `Papers.arxiv_2112_03390.sInf_add_logMgf_eq_two_mul_log_hellingerAffinity`,
    `Papers.arxiv_2112_03390.IsGoodPair.concaveOn_log_hellingerAffinity`,
    `Papers.arxiv_2112_03390.IsGoodPair.continuousOn_log_hellingerAffinity`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2112_03390

/-! ### Probability densities and induced measures -/

section ProbabilityDensity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued function `f` on a measurable space `Ω` is a probability density with respect to
a reference measure `P` if `f` is measurable, everywhere nonnegative, `P`-integrable, and has unit
Bochner integral. -/
structure IsProbabilityDensity (P : Measure Ω) (f : Ω → ℝ) : Prop where
  /-- Measurability of the density function. -/
  measurable : Measurable f
  /-- Pointwise nonnegativity of the density function. -/
  nonneg : ∀ ω, 0 ≤ f ω
  /-- Bochner integrability of the density function with respect to `P`. -/
  integrable : Integrable f P
  /-- Unit normalization of the density function with respect to `P`. -/
  integral_eq_one : ∫ ω, f ω ∂P = 1

/-- Equivalence unpacking `IsProbabilityDensity P f` into its four defining conditions. -/
theorem isProbabilityDensity_iff {P : Measure Ω} {f : Ω → ℝ} :
    IsProbabilityDensity P f ↔
      Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧ Integrable f P ∧ ∫ ω, f ω ∂P = 1 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The measure `P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))` induced by a real-valued density
function `f` with respect to `P`. -/
noncomputable def densityMeasure (P : Measure Ω) (f : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))

/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def (P : Measure Ω) (f : Ω → ℝ) :
    densityMeasure P f = P.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) := by
  rfl

@[simp, grind =]
theorem densityMeasure_zero_left (f : Ω → ℝ) : densityMeasure (0 : Measure Ω) f = 0 := by
  simp [densityMeasure_def]

@[simp, grind =]
theorem densityMeasure_zero_right (P : Measure Ω) : densityMeasure P 0 = 0 := by
  simp [densityMeasure_def]

/-- Evaluation of `densityMeasure P f` on a measurable set `S`. -/
theorem densityMeasure_apply {P : Measure Ω} {f : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S) :
    densityMeasure P f S = ∫⁻ ω in S, ENNReal.ofReal (f ω) ∂P :=
  withDensity_apply _ hS

/-- Absolute continuity of `densityMeasure P f` with respect to `P`. -/
theorem densityMeasure_absolutelyContinuous (P : Measure Ω) (f : Ω → ℝ) :
    densityMeasure P f ≪ P :=
  withDensity_absolutelyContinuous P _

/-- If `f` is a probability density with respect to `P`, then `densityMeasure P f` is a
probability measure on `Ω`. -/
theorem IsProbabilityDensity.isProbabilityMeasure {P : Measure Ω} {f : Ω → ℝ}
    (hf : IsProbabilityDensity P f) : IsProbabilityMeasure (densityMeasure P f) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (Filter.Eventually.of_forall hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

/-- Existence of a probability density with respect to `P` forces `P ≠ 0`. -/
theorem IsProbabilityDensity.measure_ne_zero {P : Measure Ω} {f : Ω → ℝ}
    (hf : IsProbabilityDensity P f) : P ≠ 0 := by
  rintro rfl
  have h := hf.integral_eq_one
  simp at h

/-- Existence of a probability density on `Ω` forces `Ω` to be nonempty. -/
theorem IsProbabilityDensity.nonempty {P : Measure Ω} {f : Ω → ℝ}
    (hf : IsProbabilityDensity P f) : Nonempty Ω := by
  by_contra! h
  exact hf.measure_ne_zero (Measure.eq_zero_of_isEmpty P)

/-- For a probability density `f` and measurable event `S`, the real-valued probability of `S`
under `densityMeasure P f` equals the set integral `∫ ω in S, f ω ∂P`. -/
theorem IsProbabilityDensity.real_densityMeasure_apply {P : Measure Ω} {f : Ω → ℝ}
    (hf : IsProbabilityDensity P f) {S : Set Ω} (hS : MeasurableSet S) :
    (densityMeasure P f).real S = ∫ ω in S, f ω ∂P := by
  rw [Measure.real, densityMeasure_apply hS,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (Filter.Eventually.of_forall hf.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun ω _ ↦ hf.nonneg ω)]

/-- Bochner integration against `densityMeasure P f` for a probability density `f` rewrites as
integration of `g ω * f ω` against `P`. -/
theorem IsProbabilityDensity.integral_densityMeasure_eq {P : Measure Ω} {f : Ω → ℝ}
    (hf : IsProbabilityDensity P f) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(densityMeasure P f) = ∫ ω, g ω * f ω ∂P := by
  rw [densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp
  rw [ENNReal.toReal_ofReal (hf.nonneg ω), mul_comm]

/-- Bochner integrability with respect to `densityMeasure P f` for a probability density `f` is
equivalent to integrability of `fun ω ↦ g ω * f ω` with respect to `P`. -/
theorem IsProbabilityDensity.integrable_densityMeasure_iff {P : Measure Ω} {f : Ω → ℝ}
    (hf : IsProbabilityDensity P f) {g : Ω → ℝ} :
    Integrable g (densityMeasure P f) ↔ Integrable (fun ω ↦ g ω * f ω) P := by
  let fNN : Ω → ℝ≥0 := fun ω ↦ Real.toNNReal (f ω)
  have hfNN : Measurable fNN := hf.measurable.real_toNNReal
  have hwd : densityMeasure P f = P.withDensity fun ω ↦ (fNN ω : ℝ≥0∞) := by
    rw [densityMeasure_def]
    rfl
  rw [hwd, integrable_withDensity_iff_integrable_smul' hfNN.coe_nnreal_ennreal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  change (Real.toNNReal (f ω) : ℝ) * g ω = g ω * f ω
  rw [Real.coe_toNNReal _ (hf.nonneg ω), mul_comm]

/-- If `P ≠ 0` and an integrable real-valued function `h` is strictly positive everywhere on `Ω`,
then its Bochner integral against `P` is strictly positive. -/
theorem integral_pos_of_forall_pos {P : Measure Ω} (hP : P ≠ 0) {h : Ω → ℝ}
    (hint : Integrable h P) (hpos : ∀ ω, 0 < h ω) :
    0 < ∫ ω, h ω ∂P := by
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le) hint]
  have hsupp : Function.support h = Set.univ := by
    ext ω
    simp [(hpos ω).ne']
  rw [hsupp, pos_iff_ne_zero]
  exact Measure.measure_univ_eq_zero.not.mpr hP

end ProbabilityDensity

/-! ### Log-moment-generating functional -/

section LogMgf

variable {Ω M : Type*} [MeasurableSpace Ω]

/-- The log-moment-generating functional
$F_\phi(\mu) = \ln \left(\int_\Omega \exp(\phi(\omega)) p_\mu(\omega) \, \mathbb{P}(d\omega)\right)$
associated with a reference measure `P`, parametric family `p`, function `φ`, and parameter `μ`. -/
noncomputable def logMgf (P : Measure Ω) (p : M → Ω → ℝ) (φ : Ω → ℝ) (μ : M) : ℝ :=
  Real.log (∫ ω, Real.exp (φ ω) * p μ ω ∂P)

/-- Definitional unfolding of `logMgf`. -/
theorem logMgf_def (P : Measure Ω) (p : M → Ω → ℝ) (φ : Ω → ℝ) (μ : M) :
    logMgf P p φ μ = Real.log (∫ ω, Real.exp (φ ω) * p μ ω ∂P) := by
  rfl

@[simp, grind =]
theorem logMgf_zero_left (p : M → Ω → ℝ) (φ : Ω → ℝ) (μ : M) :
    logMgf (0 : Measure Ω) p φ μ = 0 := by
  simp [logMgf_def]

/-- At the zero function `φ = 0`, the log-moment-generating functional vanishes whenever `p μ` is a
probability density with respect to `P`. -/
@[simp, grind =]
theorem logMgf_zero_of_isProbabilityDensity {P : Measure Ω} {p : M → Ω → ℝ} {μ : M}
    (hp : IsProbabilityDensity P (p μ)) :
    logMgf P p 0 μ = 0 := by
  simp [logMgf_def, hp.integral_eq_one]

/-- Almost-everywhere invariance of `logMgf` when `φ₁ =ᵐ[P] φ₂`. -/
theorem logMgf_congr_ae {P : Measure Ω} {p : M → Ω → ℝ} {φ₁ φ₂ : Ω → ℝ} (μ : M)
    (hφ : φ₁ =ᵐ[P] φ₂) :
    logMgf P p φ₁ μ = logMgf P p φ₂ μ := by
  rw [logMgf_def, logMgf_def]
  congr 1
  exact integral_congr_ae (hφ.mono fun ω hω ↦ by dsimp; rw [hω])

/-- Translation equivariance of `logMgf` under adding a constant `c` to `φ`, provided the
moment-generating integral is strictly positive. -/
theorem logMgf_add_const {P : Measure Ω} {p : M → Ω → ℝ} {φ : Ω → ℝ} {μ : M} (c : ℝ)
    (hpos : 0 < ∫ ω, Real.exp (φ ω) * p μ ω ∂P) :
    logMgf P p (fun ω ↦ φ ω + c) μ = logMgf P p φ μ + c := by
  have hrew : (fun ω ↦ Real.exp (φ ω + c) * p μ ω) =
      fun ω ↦ Real.exp c * (Real.exp (φ ω) * p μ ω) := by
    ext ω
    rw [Real.exp_add]
    ring
  rw [logMgf_def, logMgf_def, hrew, integral_const_mul,
    Real.log_mul (Real.exp_ne_zero c) hpos.ne', Real.log_exp, add_comm]

end LogMgf

/-! ### Good pairs and convexity/concavity regularity -/

section GoodPair

private lemma integral_rpow_mul_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : Ω → ℝ} (hf₁_nn : ∀ ω, 0 ≤ f₁ ω) (hf₂_nn : ∀ ω, 0 ≤ f₂ ω)
    (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hprod : Integrable (fun ω ↦ f₁ ω ^ a * f₂ ω ^ b) P) :
    ∫ ω, f₁ ω ^ a * f₂ ω ^ b ∂P ≤ (∫ ω, f₁ ω ∂P) ^ a * (∫ ω, f₂ ω ∂P) ^ b := by
  have hI₁ : 0 ≤ ∫ ω, f₁ ω ∂P := integral_nonneg hf₁_nn
  have hI₂ : 0 ≤ ∫ ω, f₂ ω ∂P := integral_nonneg hf₂_nn
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hI₁ a)
    (Real.rpow_nonneg hI₂ b))).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hprod
      (Filter.Eventually.of_forall fun ω ↦
        mul_nonneg (Real.rpow_nonneg (hf₁_nn ω) a) (Real.rpow_nonneg (hf₂_nn ω) b)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hI₁ a),
    ← ENNReal.ofReal_rpow_of_nonneg hI₁ ha,
    ← ENNReal.ofReal_rpow_of_nonneg hI₂ hb,
    ofReal_integral_eq_lintegral_ofReal hf₁ (Filter.Eventually.of_forall hf₁_nn),
    ofReal_integral_eq_lintegral_ofReal hf₂ (Filter.Eventually.of_forall hf₂_nn)]
  have hcongr : (fun ω ↦ ENNReal.ofReal (f₁ ω ^ a * f₂ ω ^ b)) =
      fun ω ↦ ENNReal.ofReal (f₁ ω) ^ a * ENNReal.ofReal (f₂ ω) ^ b := by
    ext ω
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf₁_nn ω) a),
      ENNReal.ofReal_rpow_of_nonneg (hf₁_nn ω) ha,
      ENNReal.ofReal_rpow_of_nonneg (hf₂_nn ω) hb]
  rw [hcongr]
  exact ENNReal.lintegral_mul_norm_pow_le
    hf₁.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hf₂.aestronglyMeasurable.aemeasurable.ennreal_ofReal ha hb hab

/-- A **good pair** `(p, ℱ)` on a parameter set `ℳ ⊆ M` and finite-dimensional space `ℱ` of
real-valued measurable functions on `(Ω, P)`: `ℳ` is convex and relatively open in its affine span,
each `p μ` (`μ ∈ ℳ`) is an everywhere strictly positive probability density with respect to `P`,
`ℱ` consists of measurable functions containing all constants and all log-likelihood ratios
`ln (p μ / p ν)`, and for every `φ ∈ ℱ` the moment-generating integrand is `P`-integrable and
`logMgf P p φ` is concave on `ℳ`. -/
structure IsGoodPair {Ω M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] (P : Measure Ω) [SigmaFinite P] (ℳ : Set M) (p : M → Ω → ℝ)
    (ℱ : Submodule ℝ (Ω → ℝ)) [FiniteDimensional ℝ ℱ] : Prop where
  /-- Convexity of the parameter domain `ℳ`. -/
  convex_param : Convex ℝ ℳ
  /-- Relative openness of `ℳ` inside its affine span (`intrinsicInterior ℝ ℳ = ℳ`). -/
  relOpen_param : intrinsicInterior ℝ ℳ = ℳ
  /-- Every `μ ∈ ℳ` defines a probability density `p μ` with respect to `P`. -/
  isProbabilityDensity : ∀ μ ∈ ℳ, IsProbabilityDensity P (p μ)
  /-- Strict pointwise positivity `0 < p μ ω` for all `μ ∈ ℳ` and `ω : Ω`. -/
  density_pos : ∀ μ ∈ ℳ, ∀ ω, 0 < p μ ω
  /-- Measurability of every estimator function `φ ∈ ℱ`. -/
  measurable_mem : ∀ φ ∈ ℱ, Measurable φ
  /-- Inclusion of all constant functions `Function.const Ω c` in `ℱ`. -/
  const_mem : ∀ c : ℝ, Function.const Ω c ∈ ℱ
  /-- Closure of `ℱ` under log-density ratios `ω ↦ ln (p μ ω / p ν ω)` for `μ, ν ∈ ℳ`. -/
  log_div_mem : ∀ μ ∈ ℳ, ∀ ν ∈ ℳ, (fun ω ↦ Real.log (p μ ω / p ν ω)) ∈ ℱ
  /-- Integrability of `ω ↦ exp (φ ω) * p μ ω` against `P` for all `φ ∈ ℱ` and `μ ∈ ℳ`. -/
  integrable_exp_mul : ∀ φ ∈ ℱ, ∀ μ ∈ ℳ, Integrable (fun ω ↦ Real.exp (φ ω) * p μ ω) P
  /-- Concavity of the log-moment-generating functional `μ ↦ logMgf P p φ μ` on `ℳ` for `φ ∈ ℱ`. -/
  concaveOn_logMgf : ∀ φ ∈ ℱ, ConcaveOn ℝ ℳ (logMgf P p φ)

section GoodPairProps

variable {Ω M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M] {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]

/-- For a good pair, the moment-generating integral `∫ ω, exp (φ ω) * p μ ω ∂P` is strictly
positive for every `φ ∈ ℱ` and `μ ∈ ℳ`. -/
theorem IsGoodPair.integral_exp_mul_pos (hgood : IsGoodPair P ℳ p ℱ)
    {φ : Ω → ℝ} (hφ : φ ∈ ℱ) {μ : M} (hμ : μ ∈ ℳ) :
    0 < ∫ ω, Real.exp (φ ω) * p μ ω ∂P :=
  integral_pos_of_forall_pos (hgood.isProbabilityDensity μ hμ).measure_ne_zero
    (hgood.integrable_exp_mul φ hφ μ hμ)
    (fun ω ↦ mul_pos (Real.exp_pos (φ ω)) (hgood.density_pos μ hμ ω))

/-- For a good pair, `logMgf P p (fun ω ↦ φ ω + c) μ = logMgf P p φ μ + c` for all `φ ∈ ℱ`,
`μ ∈ ℳ`, and `c : ℝ`. -/
theorem IsGoodPair.logMgf_add_const (hgood : IsGoodPair P ℳ p ℱ)
    {φ : Ω → ℝ} (hφ : φ ∈ ℱ) {μ : M} (hμ : μ ∈ ℳ) (c : ℝ) :
    logMgf P p (fun ω ↦ φ ω + c) μ = logMgf P p φ μ + c :=
  arxiv_2112_03390.logMgf_add_const c (hgood.integral_exp_mul_pos hφ hμ)

/-- For a good pair and any `φ ∈ ℱ`, `logMgf P p φ` is continuous on the relatively open convex
parameter set `ℳ`. -/
theorem IsGoodPair.continuousOn_logMgf (hgood : IsGoodPair P ℳ p ℱ)
    {φ : Ω → ℝ} (hφ : φ ∈ ℱ) :
    ContinuousOn (logMgf P p φ) ℳ := by
  rw [← hgood.relOpen_param]
  exact (hgood.concaveOn_logMgf φ hφ).continuousOn_intrinsicInterior

/-- For a good pair and any fixed `μ ∈ ℳ`, the map `φ ↦ logMgf P p φ.1 μ` is convex on the entire
finite-dimensional subspace `ℱ`. -/
theorem IsGoodPair.convexOn_logMgf_subspace (hgood : IsGoodPair P ℳ p ℱ)
    {μ : M} (hμ : μ ∈ ℳ) :
    ConvexOn ℝ Set.univ (fun φ : ℱ ↦ logMgf P p φ.1 μ) := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  let f₁ : Ω → ℝ := fun ω ↦ Real.exp (φ₁.1 ω) * p μ ω
  let f₂ : Ω → ℝ := fun ω ↦ Real.exp (φ₂.1 ω) * p μ ω
  let f : Ω → ℝ := fun ω ↦ Real.exp ((a • φ₁ + b • φ₂).1 ω) * p μ ω
  have hf_eq : f = fun ω ↦ f₁ ω ^ a * f₂ ω ^ b := by
    ext ω
    have hp_nn : 0 ≤ p μ ω := (hgood.density_pos μ hμ ω).le
    have hexp₁ : 0 ≤ Real.exp (φ₁.1 ω) := (Real.exp_pos _).le
    have hexp₂ : 0 ≤ Real.exp (φ₂.1 ω) := (Real.exp_pos _).le
    change Real.exp (a * φ₁.1 ω + b * φ₂.1 ω) * p μ ω =
      (Real.exp (φ₁.1 ω) * p μ ω) ^ a * (Real.exp (φ₂.1 ω) * p μ ω) ^ b
    rw [Real.mul_rpow hexp₁ hp_nn, Real.mul_rpow hexp₂ hp_nn,
      ← Real.exp_mul, ← Real.exp_mul, mul_comm (φ₁.1 ω) a, mul_comm (φ₂.1 ω) b,
      mul_mul_mul_comm, ← Real.exp_add, ← Real.rpow_add (hgood.density_pos μ hμ ω), hab,
      Real.rpow_one]
  have hf₁_int : Integrable f₁ P := hgood.integrable_exp_mul φ₁.1 φ₁.2 μ hμ
  have hf₂_int : Integrable f₂ P := hgood.integrable_exp_mul φ₂.1 φ₂.2 μ hμ
  have hf_int : Integrable f P :=
    hgood.integrable_exp_mul (a • φ₁ + b • φ₂).1 (a • φ₁ + b • φ₂).2 μ hμ
  have hle : ∫ ω, f ω ∂P ≤ (∫ ω, f₁ ω ∂P) ^ a * (∫ ω, f₂ ω ∂P) ^ b := by
    rw [hf_eq]
    exact integral_rpow_mul_rpow_le
      (fun ω ↦ mul_nonneg (Real.exp_pos _).le (hgood.density_pos μ hμ ω).le)
      (fun ω ↦ mul_nonneg (Real.exp_pos _).le (hgood.density_pos μ hμ ω).le)
      hf₁_int hf₂_int ha hb hab (hf_eq ▸ hf_int)
  have hI_pos : 0 < ∫ ω, f ω ∂P :=
    hgood.integral_exp_mul_pos (a • φ₁ + b • φ₂).2 hμ
  have hI₁_pos : 0 < ∫ ω, f₁ ω ∂P := hgood.integral_exp_mul_pos φ₁.2 hμ
  have hI₂_pos : 0 < ∫ ω, f₂ ω ∂P := hgood.integral_exp_mul_pos φ₂.2 hμ
  have hlog := Real.log_le_log hI_pos hle
  rwa [Real.log_mul (Real.rpow_pos_of_pos hI₁_pos a).ne' (Real.rpow_pos_of_pos hI₂_pos b).ne',
    Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos] at hlog

/-- For a good pair and any fixed `μ ∈ ℳ`, the map `φ ↦ logMgf P p φ.1 μ` is continuous on `ℱ`. -/
theorem IsGoodPair.continuous_logMgf_subspace (hgood : IsGoodPair P ℳ p ℱ)
    {μ : M} (hμ : μ ∈ ℳ) :
    Continuous (fun φ : ℱ ↦ logMgf P p φ.1 μ) := by
  let e := (Module.finBasis ℝ ℱ).equivFunL
  let G : (Fin (Module.finrank ℝ ℱ) → ℝ) → ℝ := fun v ↦ logMgf P p (e.symm v).1 μ
  have hconvG : ConvexOn ℝ Set.univ G :=
    (hgood.convexOn_logMgf_subspace hμ).comp_linearMap e.symm.toLinearMap
  have hcontG : Continuous G := hconvG.locallyLipschitz.continuous
  have hcomp : (fun φ : ℱ ↦ logMgf P p φ.1 μ) = G ∘ e := by
    ext φ
    simp [G, e]
  rw [hcomp]
  exact hcontG.comp e.continuous

end GoodPairProps

end GoodPair

/-! ### Hellinger affinity and variational duality -/

section HellingerVariational

section BasicAffinity

variable {Ω M : Type*} [MeasurableSpace Ω]

/-- The **Hellinger affinity** (or Bhattacharyya coefficient)
$\mathrm{AffH}(\mu, \nu) = \int_\Omega \sqrt{p_\mu(\omega) p_\nu(\omega)} \, \mathbb{P}(d\omega)$
between parametric densities `p μ` and `p ν` with respect to `P`. -/
noncomputable def hellingerAffinity (P : Measure Ω) (p : M → Ω → ℝ) (μ ν : M) : ℝ :=
  ∫ ω, √(p μ ω * p ν ω) ∂P

/-- Definitional unfolding of `hellingerAffinity`. -/
theorem hellingerAffinity_def (P : Measure Ω) (p : M → Ω → ℝ) (μ ν : M) :
    hellingerAffinity P p μ ν = ∫ ω, √(p μ ω * p ν ω) ∂P := by
  rfl

@[simp, grind =]
theorem hellingerAffinity_zero_left (p : M → Ω → ℝ) (μ ν : M) :
    hellingerAffinity (0 : Measure Ω) p μ ν = 0 := by
  simp [hellingerAffinity_def]

/-- Symmetry of the Hellinger affinity `hellingerAffinity P p μ ν = hellingerAffinity P p ν μ`. -/
theorem hellingerAffinity_comm (P : Measure Ω) (p : M → Ω → ℝ) (μ ν : M) :
    hellingerAffinity P p μ ν = hellingerAffinity P p ν μ := by
  rw [hellingerAffinity_def, hellingerAffinity_def]
  congr 1 with ω
  rw [mul_comm]

/-- For probability densities `f` and `g` with respect to `P`, the geometric mean
`ω ↦ √(f ω * g ω)` is `P`-integrable. -/
theorem integrable_sqrt_mul_of_isProbabilityDensity {P : Measure Ω} {f g : Ω → ℝ}
    (hf : IsProbabilityDensity P f) (hg : IsProbabilityDensity P g) :
    Integrable (fun ω ↦ √(f ω * g ω)) P := by
  refine (((hf.integrable.add hg.integrable).div_const 2).mono'
    (hf.measurable.mul hg.measurable).sqrt.aestronglyMeasurable ?_)
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  have hsq : 0 ≤ (√(f ω) - √(g ω)) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt (hf.nonneg ω), Real.sq_sqrt (hg.nonneg ω),
    Real.sqrt_mul (hf.nonneg ω) (g ω)]

/-- Nonnegativity of the Hellinger affinity `0 ≤ hellingerAffinity P p μ ν`. -/
theorem hellingerAffinity_nonneg (P : Measure Ω) (p : M → Ω → ℝ) (μ ν : M) :
    0 ≤ hellingerAffinity P p μ ν := by
  rw [hellingerAffinity_def]
  exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Self-affinity of a probability density equals `1`. -/
@[simp, grind =]
theorem hellingerAffinity_self_of_isProbabilityDensity {P : Measure Ω} {p : M → Ω → ℝ} {μ : M}
    (hp : IsProbabilityDensity P (p μ)) :
    hellingerAffinity P p μ μ = 1 := by
  rw [hellingerAffinity_def]
  have hcongr : (fun ω ↦ √(p μ ω * p μ ω)) = p μ :=
    funext fun ω ↦ Real.sqrt_mul_self (hp.nonneg ω)
  rw [hcongr, hp.integral_eq_one]

/-- The Hellinger affinity between any two probability densities with respect to `P` is at most
`1`. -/
theorem hellingerAffinity_le_one_of_isProbabilityDensity {P : Measure Ω} {p : M → Ω → ℝ}
    {μ ν : M} (hpμ : IsProbabilityDensity P (p μ)) (hpν : IsProbabilityDensity P (p ν)) :
    hellingerAffinity P p μ ν ≤ 1 := by
  rw [hellingerAffinity_def]
  have hle : ∫ ω, √(p μ ω * p ν ω) ∂P ≤ ∫ ω, (p μ ω + p ν ω) / 2 ∂P := by
    refine integral_mono (integrable_sqrt_mul_of_isProbabilityDensity hpμ hpν)
      ((hpμ.integrable.add hpν.integrable).div_const 2) fun ω ↦ ?_
    have hsq : 0 ≤ (√(p μ ω) - √(p ν ω)) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (hpμ.nonneg ω), Real.sq_sqrt (hpν.nonneg ω),
      Real.sqrt_mul (hpμ.nonneg ω) (p ν ω)]
  refine hle.trans_eq ?_
  rw [integral_div, integral_add hpμ.integrable hpν.integrable, hpμ.integral_eq_one,
    hpν.integral_eq_one]
  norm_num

/-- Bridge between the parametric real Hellinger affinity `hellingerAffinity P p μ ν` and the
measure-theoretic extended Hellinger affinity `InformationTheory.ehellingerAffinity` of the induced
probability measures `densityMeasure P (p μ)` and `densityMeasure P (p ν)`. -/
theorem ofReal_hellingerAffinity_eq_ehellingerAffinity {P : Measure Ω} {p : M → Ω → ℝ}
    {μ ν : M} (hpμ : IsProbabilityDensity P (p μ)) (hpν : IsProbabilityDensity P (p ν)) :
    ENNReal.ofReal (hellingerAffinity P p μ ν) =
      InformationTheory.ehellingerAffinity (densityMeasure P (p μ)) (densityMeasure P (p ν)) := by
  let Pμ := densityMeasure P (p μ)
  let Pν := densityMeasure P (p ν)
  have hPμ_prob : IsProbabilityMeasure Pμ := hpμ.isProbabilityMeasure
  have hPν_prob : IsProbabilityMeasure Pν := hpν.isProbabilityMeasure
  let s : Ω → ℝ := fun ω ↦ p μ ω + p ν ω
  let rμ : Ω → ℝ := fun ω ↦ p μ ω / s ω
  let rν : Ω → ℝ := fun ω ↦ p ν ω / s ω
  have hs_meas : Measurable s := hpμ.measurable.add hpν.measurable
  have hrμ_meas : Measurable rμ := hpμ.measurable.div hs_meas
  have hrν_meas : Measurable rν := hpν.measurable.div hs_meas
  have hρ_eq : Pμ + Pν = P.withDensity (fun ω ↦ ENNReal.ofReal (s ω)) := by
    dsimp [Pμ, Pν]
    rw [densityMeasure_def, densityMeasure_def,
      ← withDensity_add_left hpμ.measurable.ennreal_ofReal]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (ENNReal.ofReal_add (hpμ.nonneg ω) (hpν.nonneg ω)).symm
  have hmul_μ : (fun ω ↦ ENNReal.ofReal (s ω)) * (fun ω ↦ ENNReal.ofReal (rμ ω)) =
      fun ω ↦ ENNReal.ofReal (p μ ω) := by
    ext ω
    change ENNReal.ofReal (s ω) * ENNReal.ofReal (p μ ω / s ω) = ENNReal.ofReal (p μ ω)
    have hs_nn : 0 ≤ s ω := add_nonneg (hpμ.nonneg ω) (hpν.nonneg ω)
    rw [← ENNReal.ofReal_mul hs_nn]
    rcases hs_nn.eq_or_lt with hs0 | hs_pos
    · have hp0 : p μ ω = 0 := by linarith [hpμ.nonneg ω, hpν.nonneg ω]
      simp [← hs0, hp0]
    · rw [mul_div_cancel₀ _ hs_pos.ne']
  have hmul_ν : (fun ω ↦ ENNReal.ofReal (s ω)) * (fun ω ↦ ENNReal.ofReal (rν ω)) =
      fun ω ↦ ENNReal.ofReal (p ν ω) := by
    ext ω
    change ENNReal.ofReal (s ω) * ENNReal.ofReal (p ν ω / s ω) = ENNReal.ofReal (p ν ω)
    have hs_nn : 0 ≤ s ω := add_nonneg (hpμ.nonneg ω) (hpν.nonneg ω)
    rw [← ENNReal.ofReal_mul hs_nn]
    rcases hs_nn.eq_or_lt with hs0 | hs_pos
    · have hp0 : p ν ω = 0 := by linarith [hpμ.nonneg ω, hpν.nonneg ω]
      simp [← hs0, hp0]
    · rw [mul_div_cancel₀ _ hs_pos.ne']
  let ρ := Pμ + Pν
  have hPμ_wd : Pμ = ρ.withDensity (fun ω ↦ ENNReal.ofReal (rμ ω)) := by
    dsimp [ρ, Pμ]
    rw [hρ_eq, ← withDensity_mul P hs_meas.ennreal_ofReal hrμ_meas.ennreal_ofReal, hmul_μ,
      ← densityMeasure_def]
  have hPν_wd : Pν = ρ.withDensity (fun ω ↦ ENNReal.ofReal (rν ω)) := by
    dsimp [ρ, Pν]
    rw [hρ_eq, ← withDensity_mul P hs_meas.ennreal_ofReal hrν_meas.ennreal_ofReal, hmul_ν,
      ← densityMeasure_def]
  have hrn_μ : Pμ.rnDeriv ρ =ᵐ[ρ] fun ω ↦ ENNReal.ofReal (rμ ω) := by
    conv_lhs => rw [hPμ_wd]
    exact Measure.rnDeriv_withDensity ρ hrμ_meas.ennreal_ofReal
  have hrn_ν : Pν.rnDeriv ρ =ᵐ[ρ] fun ω ↦ ENNReal.ofReal (rν ω) := by
    conv_lhs => rw [hPν_wd]
    exact Measure.rnDeriv_withDensity ρ hrν_meas.ennreal_ofReal
  rw [InformationTheory.ehellingerAffinity_def,
    InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := ρ)
      (Measure.AbsolutelyContinuous.rfl.add_right' Pμ) (by norm_num) (by norm_num)]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12]
  have hae : (fun ω ↦ Pμ.rnDeriv ρ ω ^ (1 / 2 : ℝ) * Pν.rnDeriv ρ ω ^ (1 / 2 : ℝ)) =ᵐ[ρ]
      fun ω ↦ ENNReal.ofReal √(rμ ω * rν ω) := by
    filter_upwards [hrn_μ, hrn_ν] with ω hωμ hων
    have hrμ_nn : 0 ≤ rμ ω := div_nonneg (hpμ.nonneg ω) (add_nonneg (hpμ.nonneg ω) (hpν.nonneg ω))
    have hrν_nn : 0 ≤ rν ω := div_nonneg (hpν.nonneg ω) (add_nonneg (hpμ.nonneg ω) (hpν.nonneg ω))
    rw [hωμ, hων, ENNReal.ofReal_rpow_of_nonneg hrμ_nn (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hrν_nn (by positivity), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hrμ_nn]
  rw [lintegral_congr_ae hae]
  change ENNReal.ofReal (hellingerAffinity P p μ ν) =
    ∫⁻ ω, ENNReal.ofReal √(rμ ω * rν ω) ∂(Pμ + Pν)
  rw [hρ_eq, lintegral_withDensity_eq_lintegral_mul₀ hs_meas.ennreal_ofReal.aemeasurable
      (by fun_prop),
    hellingerAffinity_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_sqrt_mul_of_isProbabilityDensity hpμ hpν)
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  change ENNReal.ofReal √(p μ ω * p ν ω) =
    ENNReal.ofReal (s ω) * ENNReal.ofReal √(rμ ω * rν ω)
  have hs_nn : 0 ≤ s ω := add_nonneg (hpμ.nonneg ω) (hpν.nonneg ω)
  rw [← ENNReal.ofReal_mul hs_nn]
  congr 1
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hp0 : p μ ω = 0 := by linarith [hpμ.nonneg ω, hpν.nonneg ω]
    simp [← hs0, hp0]
  · calc √(p μ ω * p ν ω)
        = s ω * (√(p μ ω * p ν ω) / √(s ω ^ 2)) := by
          rw [Real.sqrt_sq hs_nn, mul_div_cancel₀ _ hs_pos.ne']
      _ = s ω * √(rμ ω * rν ω) := by
          rw [← Real.sqrt_div (mul_nonneg (hpμ.nonneg ω) (hpν.nonneg ω))]
          congr 2
          dsimp [rμ, rν]
          field_simp [hs_pos.ne']

end BasicAffinity

section HalfLogRatioDefs

variable {Ω M : Type*}

/-- The **half-log likelihood ratio** $\frac{1}{2} \ln(p_\mu(\omega) / p_\nu(\omega))$ between
parametric densities `p μ` and `p ν`. -/
noncomputable def halfLogRatio (p : M → Ω → ℝ) (μ ν : M) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * Real.log (p μ ω / p ν ω)

/-- Definitional unfolding of `halfLogRatio`. -/
theorem halfLogRatio_def (p : M → Ω → ℝ) (μ ν : M) (ω : Ω) :
    halfLogRatio p μ ν ω = (1 / 2 : ℝ) * Real.log (p μ ω / p ν ω) := by
  rfl

@[simp, grind =]
theorem halfLogRatio_self (p : M → Ω → ℝ) (μ : M) : halfLogRatio p μ μ = 0 := by
  ext ω
  rw [halfLogRatio_def, Pi.zero_apply]
  rcases eq_or_ne (p μ ω) 0 with h0 | hne
  · simp [h0]
  · simp [div_self hne]

end HalfLogRatioDefs

section HalfLogRatioLogMgf

variable {Ω M : Type*} [MeasurableSpace Ω]

/-- Evaluating `logMgf P p (-halfLogRatio p μ ν) μ` for everywhere strictly positive densities
`p μ` and `p ν` yields `Real.log (hellingerAffinity P p μ ν)`. -/
theorem logMgf_neg_halfLogRatio {P : Measure Ω} {p : M → Ω → ℝ} {μ ν : M}
    (hμ : ∀ ω, 0 < p μ ω) (hν : ∀ ω, 0 < p ν ω) :
    logMgf P p (-halfLogRatio p μ ν) μ = Real.log (hellingerAffinity P p μ ν) := by
  rw [logMgf_def, hellingerAffinity_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp
  have hdiv_pos : 0 < p ν ω / p μ ω := div_pos (hν ω) (hμ ω)
  have hlog : -halfLogRatio p μ ν ω = Real.log √(p ν ω / p μ ω) := by
    rw [halfLogRatio_def, Real.log_sqrt hdiv_pos.le,
      Real.log_div (hμ ω).ne' (hν ω).ne', Real.log_div (hν ω).ne' (hμ ω).ne']
    ring
  rw [hlog, Real.exp_log (Real.sqrt_pos.2 hdiv_pos)]
  calc √(p ν ω / p μ ω) * p μ ω
      = √(p ν ω / p μ ω) * √(p μ ω ^ 2) := by rw [Real.sqrt_sq (hμ ω).le]
    _ = √(p ν ω / p μ ω * p μ ω ^ 2) := (Real.sqrt_mul hdiv_pos.le _).symm
    _ = √(p μ ω * p ν ω) := by
        congr 1
        field_simp [(hμ ω).ne']

/-- Evaluating `logMgf P p (halfLogRatio p μ ν) ν` for everywhere strictly positive densities
`p μ` and `p ν` yields `Real.log (hellingerAffinity P p μ ν)`. -/
theorem logMgf_halfLogRatio {P : Measure Ω} {p : M → Ω → ℝ} {μ ν : M}
    (hμ : ∀ ω, 0 < p μ ω) (hν : ∀ ω, 0 < p ν ω) :
    logMgf P p (halfLogRatio p μ ν) ν = Real.log (hellingerAffinity P p μ ν) := by
  rw [logMgf_def, hellingerAffinity_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp
  have hdiv_pos : 0 < p μ ω / p ν ω := div_pos (hμ ω) (hν ω)
  have hlog : halfLogRatio p μ ν ω = Real.log √(p μ ω / p ν ω) := by
    rw [halfLogRatio_def, Real.log_sqrt hdiv_pos.le]
    ring
  rw [hlog, Real.exp_log (Real.sqrt_pos.2 hdiv_pos)]
  calc √(p μ ω / p ν ω) * p ν ω
      = √(p μ ω / p ν ω) * √(p ν ω ^ 2) := by rw [Real.sqrt_sq (hν ω).le]
    _ = √(p μ ω / p ν ω * p ν ω ^ 2) := (Real.sqrt_mul hdiv_pos.le _).symm
    _ = √(p μ ω * p ν ω) := by
        congr 1
        field_simp [(hν ω).ne']

end HalfLogRatioLogMgf

section GoodPairVariational

variable {Ω M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M] {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]

/-- For a good pair, the Hellinger affinity `hellingerAffinity P p μ ν` is strictly positive for
all `μ, ν ∈ ℳ`. -/
theorem IsGoodPair.hellingerAffinity_pos (hgood : IsGoodPair P ℳ p ℱ)
    {μ ν : M} (hμ : μ ∈ ℳ) (hν : ν ∈ ℳ) :
    0 < hellingerAffinity P p μ ν := by
  rw [hellingerAffinity_def]
  exact integral_pos_of_forall_pos (hgood.isProbabilityDensity μ hμ).measure_ne_zero
    (integrable_sqrt_mul_of_isProbabilityDensity
      (hgood.isProbabilityDensity μ hμ) (hgood.isProbabilityDensity ν hν))
    (fun ω ↦ Real.sqrt_pos.2 (mul_pos (hgood.density_pos μ hμ ω) (hgood.density_pos ν hν ω)))

/-- For a good pair, `halfLogRatio p μ ν ∈ ℱ` for all `μ, ν ∈ ℳ`. -/
theorem IsGoodPair.halfLogRatio_mem (hgood : IsGoodPair P ℳ p ℱ)
    {μ ν : M} (hμ : μ ∈ ℳ) (hν : ν ∈ ℳ) :
    halfLogRatio p μ ν ∈ ℱ := by
  have heq : halfLogRatio p μ ν = (1 / 2 : ℝ) • fun ω ↦ Real.log (p μ ω / p ν ω) :=
    funext fun ω ↦ halfLogRatio_def p μ ν ω
  rw [heq]
  exact ℱ.smul_mem (1 / 2 : ℝ) (hgood.log_div_mem μ hμ ν hν)

/-- Cauchy–Schwarz variational lower bound: for any good pair, `φ ∈ ℱ`, and `μ, ν ∈ ℳ`,
`2 * Real.log (hellingerAffinity P p μ ν) ≤ logMgf P p (-φ) μ + logMgf P p φ ν`. -/
theorem two_mul_log_hellingerAffinity_le_add_logMgf (hgood : IsGoodPair P ℳ p ℱ)
    {φ : Ω → ℝ} (hφ : φ ∈ ℱ) {μ ν : M} (hμ : μ ∈ ℳ) (hν : ν ∈ ℳ) :
    2 * Real.log (hellingerAffinity P p μ ν) ≤ logMgf P p (-φ) μ + logMgf P p φ ν := by
  let f₁ : Ω → ℝ := fun ω ↦ Real.exp ((-φ) ω) * p μ ω
  let f₂ : Ω → ℝ := fun ω ↦ Real.exp (φ ω) * p ν ω
  have hf₁_nn : ∀ ω, 0 ≤ f₁ ω :=
    fun ω ↦ mul_nonneg (Real.exp_pos _).le (hgood.density_pos μ hμ ω).le
  have hf₂_nn : ∀ ω, 0 ≤ f₂ ω :=
    fun ω ↦ mul_nonneg (Real.exp_pos _).le (hgood.density_pos ν hν ω).le
  have hpt : (fun ω ↦ √(p μ ω * p ν ω)) = fun ω ↦ f₁ ω ^ (1 / 2 : ℝ) * f₂ ω ^ (1 / 2 : ℝ) := by
    ext ω
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (hf₁_nn ω)]
    congr 1
    dsimp [f₁, f₂]
    symm
    calc Real.exp (-φ ω) * p μ ω * (Real.exp (φ ω) * p ν ω)
        = (Real.exp (-φ ω) * Real.exp (φ ω)) * (p μ ω * p ν ω) := by ring
      _ = p μ ω * p ν ω := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hf₁_int : Integrable f₁ P := hgood.integrable_exp_mul (-φ) (ℱ.neg_mem hφ) μ hμ
  have hf₂_int : Integrable f₂ P := hgood.integrable_exp_mul φ hφ ν hν
  have hprod_int : Integrable (fun ω ↦ f₁ ω ^ (1 / 2 : ℝ) * f₂ ω ^ (1 / 2 : ℝ)) P := by
    rw [← hpt]
    exact integrable_sqrt_mul_of_isProbabilityDensity
      (hgood.isProbabilityDensity μ hμ) (hgood.isProbabilityDensity ν hν)
  have hle : hellingerAffinity P p μ ν ≤
      (∫ ω, f₁ ω ∂P) ^ (1 / 2 : ℝ) * (∫ ω, f₂ ω ∂P) ^ (1 / 2 : ℝ) := by
    rw [hellingerAffinity_def, hpt]
    exact integral_rpow_mul_rpow_le hf₁_nn hf₂_nn hf₁_int hf₂_int
      (by positivity) (by positivity) (by norm_num) hprod_int
  have hI₁_pos : 0 < ∫ ω, f₁ ω ∂P := hgood.integral_exp_mul_pos (ℱ.neg_mem hφ) hμ
  have hI₂_pos : 0 < ∫ ω, f₂ ω ∂P := hgood.integral_exp_mul_pos hφ hν
  have hlog := Real.log_le_log (hgood.hellingerAffinity_pos hμ hν) hle
  rw [Real.log_mul (Real.rpow_pos_of_pos hI₁_pos _).ne' (Real.rpow_pos_of_pos hI₂_pos _).ne',
    Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos] at hlog
  rw [logMgf_def, logMgf_def]
  linarith

/-- For a good pair and `μ, ν ∈ ℳ`, `2 * Real.log (hellingerAffinity P p μ ν)` is the least
element of `(fun φ : Ω → ℝ ↦ logMgf P p (-φ) μ + logMgf P p φ ν) '' ℱ`, attained at
`halfLogRatio p μ ν ∈ ℱ`. -/
theorem isLeast_add_logMgf (hgood : IsGoodPair P ℳ p ℱ) {μ ν : M} (hμ : μ ∈ ℳ) (hν : ν ∈ ℳ) :
    IsLeast ((fun φ : Ω → ℝ ↦ logMgf P p (-φ) μ + logMgf P p φ ν) '' (ℱ : Set (Ω → ℝ)))
      (2 * Real.log (hellingerAffinity P p μ ν)) := by
  refine ⟨⟨halfLogRatio p μ ν, hgood.halfLogRatio_mem hμ hν, ?_⟩, ?_⟩
  · dsimp
    rw [logMgf_neg_halfLogRatio (hgood.density_pos μ hμ) (hgood.density_pos ν hν),
      logMgf_halfLogRatio (hgood.density_pos μ hμ) (hgood.density_pos ν hν)]
    ring
  · rintro _ ⟨φ, hφ, rfl⟩
    exact two_mul_log_hellingerAffinity_le_add_logMgf hgood hφ hμ hν

/-- Variational duality for Hellinger affinity: for any good pair and `μ, ν ∈ ℳ`, the infimum of
`logMgf P p (-φ) μ + logMgf P p φ ν` over `φ ∈ ℱ` equals
`2 * Real.log (hellingerAffinity P p μ ν)`. -/
theorem sInf_add_logMgf_eq_two_mul_log_hellingerAffinity (hgood : IsGoodPair P ℳ p ℱ)
    {μ ν : M} (hμ : μ ∈ ℳ) (hν : ν ∈ ℳ) :
    sInf ((fun φ : Ω → ℝ ↦ logMgf P p (-φ) μ + logMgf P p φ ν) '' (ℱ : Set (Ω → ℝ))) =
      2 * Real.log (hellingerAffinity P p μ ν) :=
  (isLeast_add_logMgf hgood hμ hν).csInf_eq

/-- Joint concavity of `(μ, ν) ↦ Real.log (hellingerAffinity P p μ ν)` on `ℳ ×ˢ ℳ` for any good
pair. -/
theorem IsGoodPair.concaveOn_log_hellingerAffinity (hgood : IsGoodPair P ℳ p ℱ) :
    ConcaveOn ℝ (ℳ ×ˢ ℳ) (fun μν : M × M ↦ Real.log (hellingerAffinity P p μν.1 μν.2)) := by
  refine ⟨hgood.convex_param.prod hgood.convex_param, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz : a • x + b • y ∈ ℳ ×ˢ ℳ :=
    (hgood.convex_param.prod hgood.convex_param) hx hy ha hb hab
  let φStar : Ω → ℝ := halfLogRatio p (a • x + b • y).1 (a • x + b • y).2
  have hφStar : φStar ∈ ℱ := hgood.halfLogRatio_mem hz.1 hz.2
  have hneg_φStar : -φStar ∈ ℱ := ℱ.neg_mem hφStar
  have hconc₁ := (hgood.concaveOn_logMgf (-φStar) hneg_φStar).2 hx.1 hy.1 ha hb hab
  have hconc₂ := (hgood.concaveOn_logMgf φStar hφStar).2 hx.2 hy.2 ha hb hab
  have hval_z : logMgf P p (-φStar) (a • x + b • y).1 + logMgf P p φStar (a • x + b • y).2 =
      2 * Real.log (hellingerAffinity P p (a • x + b • y).1 (a • x + b • y).2) := by
    change logMgf P p (-halfLogRatio p (a • x + b • y).1 (a • x + b • y).2) (a • x + b • y).1 +
        logMgf P p (halfLogRatio p (a • x + b • y).1 (a • x + b • y).2) (a • x + b • y).2 =
      2 * Real.log (hellingerAffinity P p (a • x + b • y).1 (a • x + b • y).2)
    rw [logMgf_neg_halfLogRatio (hgood.density_pos _ hz.1) (hgood.density_pos _ hz.2),
      logMgf_halfLogRatio (hgood.density_pos _ hz.1) (hgood.density_pos _ hz.2)]
    ring
  have hlb_x := two_mul_log_hellingerAffinity_le_add_logMgf hgood hφStar hx.1 hx.2
  have hlb_y := two_mul_log_hellingerAffinity_le_add_logMgf hgood hφStar hy.1 hy.2
  change a * Real.log (hellingerAffinity P p x.1 x.2) +
      b * Real.log (hellingerAffinity P p y.1 y.2) ≤
    Real.log (hellingerAffinity P p (a • x + b • y).1 (a • x + b • y).2)
  change a * logMgf P p (-φStar) x.1 + b * logMgf P p (-φStar) y.1 ≤
    logMgf P p (-φStar) (a • x + b • y).1 at hconc₁
  change a * logMgf P p φStar x.2 + b * logMgf P p φStar y.2 ≤
    logMgf P p φStar (a • x + b • y).2 at hconc₂
  nlinarith

/-- Joint continuity of `(μ, ν) ↦ Real.log (hellingerAffinity P p μ ν)` on `ℳ ×ˢ ℳ` for any good
pair. -/
theorem IsGoodPair.continuousOn_log_hellingerAffinity (hgood : IsGoodPair P ℳ p ℱ) :
    ContinuousOn (fun μν : M × M ↦ Real.log (hellingerAffinity P p μν.1 μν.2)) (ℳ ×ˢ ℳ) := by
  have hint : intrinsicInterior ℝ (ℳ ×ˢ ℳ) = ℳ ×ˢ ℳ := by
    rw [intrinsicInterior_prod_eq, hgood.relOpen_param]
  rw [← hint]
  exact hgood.concaveOn_log_hellingerAffinity.continuousOn_intrinsicInterior

/-- Joint continuity of `(μ, ν) ↦ hellingerAffinity P p μ ν` on `ℳ ×ˢ ℳ` for any good pair. -/
theorem IsGoodPair.continuousOn_hellingerAffinity (hgood : IsGoodPair P ℳ p ℱ) :
    ContinuousOn (fun μν : M × M ↦ hellingerAffinity P p μν.1 μν.2) (ℳ ×ˢ ℳ) := by
  refine (Real.continuous_exp.comp_continuousOn hgood.continuousOn_log_hellingerAffinity).congr ?_
  intro μν hμν
  exact (Real.exp_log (hgood.hellingerAffinity_pos hμν.1 hμν.2)).symm

end GoodPairVariational

end HellingerVariational

/-! ### $\epsilon$-risk, minimax risk, and affine risk -/

section EpsRisk

section Defs

variable {Ω E M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup M] [Module ℝ M]

/-- The worst-case tail error probability
$\sup_{x \in \mathcal{X}} \mathbb{P}_{\omega \sim p_{A(x)}}
  (|\widehat{g}(\omega) - \langle g, x \rangle| > \delta)$
of an estimator `gHat : Ω → ℝ` for the linear functional `x ↦ ⟪g, x⟫_ℝ` over `𝒳`. -/
noncomputable def worstCaseTailProb (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun x : E ↦ (densityMeasure P (p (A x))).real {ω | δ < (|gHat ω - ⟪g, x⟫_ℝ|)}) '' 𝒳)

/-- Definitional unfolding of `worstCaseTailProb`. -/
theorem worstCaseTailProb_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (δ : ℝ) :
    worstCaseTailProb P 𝒳 g A p gHat δ =
      sSup ((fun x : E ↦
        (densityMeasure P (p (A x))).real {ω | δ < (|gHat ω - ⟪g, x⟫_ℝ|)}) '' 𝒳) := by
  rfl

@[simp, grind =]
theorem worstCaseTailProb_empty (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (δ : ℝ) :
    worstCaseTailProb P (∅ : Set E) g A p gHat δ = 0 := by
  simp [worstCaseTailProb_def]

/-- The set of error radii `δ : ℝ` at which the worst-case tail probability of `gHat` is strictly
less than `ε`. -/
def epsRiskSet (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (ε : ℝ) : Set ℝ :=
  {δ : ℝ | worstCaseTailProb P 𝒳 g A p gHat δ < ε}

/-- Definitional unfolding of `epsRiskSet`. -/
theorem epsRiskSet_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (ε : ℝ) :
    epsRiskSet P 𝒳 g A p gHat ε = {δ : ℝ | worstCaseTailProb P 𝒳 g A p gHat δ < ε} := by
  rfl

@[simp, grind =]
theorem mem_epsRiskSet_iff {P : Measure Ω} {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}
    {p : M → Ω → ℝ} {gHat : Ω → ℝ} {ε δ : ℝ} :
    δ ∈ epsRiskSet P 𝒳 g A p gHat ε ↔ worstCaseTailProb P 𝒳 g A p gHat δ < ε := by
  rfl

/-- The **$\epsilon$-risk** $\mathcal{R}(\widehat{g}; \epsilon)$ of an estimator `gHat : Ω → ℝ`,
defined as the infimum of all error radii `δ` with `worstCaseTailProb P 𝒳 g A p gHat δ < ε`. -/
noncomputable def epsRisk (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (ε : ℝ) : ℝ :=
  sInf (epsRiskSet P 𝒳 g A p gHat ε)

/-- Definitional unfolding of `epsRisk`. -/
theorem epsRisk_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (ε : ℝ) :
    epsRisk P 𝒳 g A p gHat ε = sInf (epsRiskSet P 𝒳 g A p gHat ε) := by
  rfl

@[simp, grind =]
theorem epsRisk_empty (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (gHat : Ω → ℝ) (ε : ℝ) :
    epsRisk P (∅ : Set E) g A p gHat ε = 0 := by
  rw [epsRisk_def]
  by_cases hε : 0 < ε
  · have hset : epsRiskSet P (∅ : Set E) g A p gHat ε = Set.univ := by
      ext δ
      simp [hε]
    rw [hset, Real.sInf_univ]
  · have hset : epsRiskSet P (∅ : Set E) g A p gHat ε = ∅ := by
      ext δ
      simp [hε]
    rw [hset, Real.sInf_empty]

/-- The **minimax optimal $\epsilon$-risk** $\mathcal{R}_*(\epsilon)$, defined as the infimum of
`epsRisk P 𝒳 g A p gHat ε` over all Borel measurable estimators `gHat : Ω → ℝ`. -/
noncomputable def minimaxEpsRisk (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun gHat : Ω → ℝ ↦ epsRisk P 𝒳 g A p gHat ε) '' {gHat | Measurable gHat})

/-- Definitional unfolding of `minimaxEpsRisk`. -/
theorem minimaxEpsRisk_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ε : ℝ) :
    minimaxEpsRisk P 𝒳 g A p ε =
      sInf ((fun gHat : Ω → ℝ ↦ epsRisk P 𝒳 g A p gHat ε) '' {gHat | Measurable gHat}) := by
  rfl

@[simp, grind =]
theorem minimaxEpsRisk_empty (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ε : ℝ) :
    minimaxEpsRisk P (∅ : Set E) g A p ε = 0 := by
  rw [minimaxEpsRisk_def]
  have hset : ((fun gHat : Ω → ℝ ↦ epsRisk P (∅ : Set E) g A p gHat ε) ''
      {gHat | Measurable gHat}) = {0} := by
    ext y
    simp only [mem_image, Set.mem_ofPred_eq, epsRisk_empty, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, measurable_const, hy.symm⟩⟩
  rw [hset, csInf_singleton]

/-- The **affine $\epsilon$-risk** $\mathcal{R}_{\mathrm{aff}}(\epsilon)$, defined as the infimum
of `epsRisk P 𝒳 g A p gHat.1 ε` over all estimators `gHat` in the subspace `ℱ`. -/
noncomputable def affineEpsRisk (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ℱ : Submodule ℝ (Ω → ℝ)) (ε : ℝ) : ℝ :=
  sInf ((fun gHat : ℱ ↦ epsRisk P 𝒳 g A p gHat.1 ε) '' Set.univ)

/-- Definitional unfolding of `affineEpsRisk`. -/
theorem affineEpsRisk_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ℱ : Submodule ℝ (Ω → ℝ)) (ε : ℝ) :
    affineEpsRisk P 𝒳 g A p ℱ ε =
      sInf ((fun gHat : ℱ ↦ epsRisk P 𝒳 g A p gHat.1 ε) '' Set.univ) := by
  rfl

@[simp, grind =]
theorem affineEpsRisk_empty (P : Measure Ω) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (ℱ : Submodule ℝ (Ω → ℝ)) (ε : ℝ) :
    affineEpsRisk P (∅ : Set E) g A p ℱ ε = 0 := by
  rw [affineEpsRisk_def]
  have hset : ((fun gHat : ℱ ↦ epsRisk P (∅ : Set E) g A p gHat.1 ε) '' Set.univ) = {0} := by
    ext y
    simp only [mem_image, mem_univ, true_and, epsRisk_empty, mem_singleton_iff]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, hy.symm⟩⟩
  rw [hset, csInf_singleton]

/-- Pointwise upper bounds on the tail probability across a nonempty state set `𝒳` bound
`worstCaseTailProb`. -/
theorem worstCaseTailProb_le_of_forall_le {P : Measure Ω} {𝒳 : Set E} {g : E}
    {A : E →ᵃ[ℝ] M} {p : M → Ω → ℝ} (h𝒳_ne : 𝒳.Nonempty)
    {gHat : Ω → ℝ} {δ c : ℝ}
    (hle : ∀ x ∈ 𝒳, (densityMeasure P (p (A x))).real {ω | δ < (|gHat ω - ⟪g, x⟫_ℝ|)} ≤ c) :
    worstCaseTailProb P 𝒳 g A p gHat δ ≤ c := by
  rw [worstCaseTailProb_def]
  refine csSup_le (h𝒳_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hle x hx

end Defs

section LowerBounds

variable {Ω E M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]
  {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}

private lemma bddAbove_tailProb_image (hgood : IsGoodPair P ℳ p ℱ) (hA : Set.MapsTo A 𝒳 ℳ)
    (gHat : Ω → ℝ) (δ : ℝ) :
    BddAbove ((fun x : E ↦
      (densityMeasure P (p (A x))).real {ω | δ < (|gHat ω - ⟪g, x⟫_ℝ|)}) '' 𝒳) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hprob : IsProbabilityMeasure (densityMeasure P (p (A x))) :=
    (hgood.isProbabilityDensity (A x) (hA hx)).isProbabilityMeasure
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

/-- Zero is a lower bound of `epsRiskSet P 𝒳 g A p gHat ε` whenever `𝒳` is nonempty, `A` maps `𝒳`
into `ℳ` for a good pair, and `ε < 1`. -/
theorem zero_mem_lowerBounds_epsRiskSet (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (hA : Set.MapsTo A 𝒳 ℳ) (gHat : Ω → ℝ) {ε : ℝ} (hε₁ : ε < 1) :
    (0 : ℝ) ∈ lowerBounds (epsRiskSet P 𝒳 g A p gHat ε) := by
  intro δ hδ
  by_contra! hneg
  obtain ⟨x₀, hx₀⟩ := h𝒳_ne
  have hprob : IsProbabilityMeasure (densityMeasure P (p (A x₀))) :=
    (hgood.isProbabilityDensity (A x₀) (hA hx₀)).isProbabilityMeasure
  have huniv : {ω : Ω | δ < (|gHat ω - ⟪g, x₀⟫_ℝ|)} = Set.univ := by
    ext ω
    simp [hneg.trans_le (abs_nonneg _)]
  have hone : 1 ≤ worstCaseTailProb P 𝒳 g A p gHat δ := by
    rw [worstCaseTailProb_def]
    have hmem : (densityMeasure P (p (A x₀))).real {ω | δ < (|gHat ω - ⟪g, x₀⟫_ℝ|)} ∈
        (fun x : E ↦ (densityMeasure P (p (A x))).real {ω | δ < (|gHat ω - ⟪g, x⟫_ℝ|)}) '' 𝒳 :=
      ⟨x₀, hx₀, rfl⟩
    have hle := le_csSup (bddAbove_tailProb_image (g := g) hgood hA gHat δ) hmem
    rwa [huniv, probReal_univ] at hle
  rw [mem_epsRiskSet_iff] at hδ
  linarith

/-- The set `epsRiskSet P 𝒳 g A p gHat ε` is bounded below (by `0`) whenever `𝒳` is nonempty, `A`
maps `𝒳` into `ℳ` for a good pair, and `ε < 1`. -/
theorem bddBelow_epsRiskSet (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (hA : Set.MapsTo A 𝒳 ℳ) (gHat : Ω → ℝ) {ε : ℝ} (hε₁ : ε < 1) :
    BddBelow (epsRiskSet P 𝒳 g A p gHat ε) :=
  ⟨0, zero_mem_lowerBounds_epsRiskSet hgood h𝒳_ne hA gHat hε₁⟩

/-- Any radius `δ ∈ epsRiskSet P 𝒳 g A p gHat ε` upper-bounds `epsRisk P 𝒳 g A p gHat ε` when `𝒳`
is nonempty, `A` maps `𝒳` into `ℳ`, and `ε < 1`. -/
theorem epsRisk_le_of_mem_epsRiskSet (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (hA : Set.MapsTo A 𝒳 ℳ)
    {gHat : Ω → ℝ} {ε δ : ℝ} (hε₁ : ε < 1) (hδ : δ ∈ epsRiskSet P 𝒳 g A p gHat ε) :
    epsRisk P 𝒳 g A p gHat ε ≤ δ := by
  rw [epsRisk_def]
  exact csInf_le (bddBelow_epsRiskSet hgood h𝒳_ne hA gHat hε₁) hδ

end LowerBounds

section CompactRiskBounds

variable {Ω E M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]
  {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}

private lemma tvDist_lt_of_hellingerAffinity_gt (hgood : IsGoodPair P ℳ p ℱ)
    {μ ν : M} (hμ : μ ∈ ℳ) (hν : ν ∈ ℳ) {η : ℝ} (hη : 0 < η)
    (haff : 1 - η ^ 2 / 9 < hellingerAffinity P p μ ν) :
    tvDist (densityMeasure P (p μ)) (densityMeasure P (p ν)) < η := by
  let Pμ := densityMeasure P (p μ)
  let Pν := densityMeasure P (p ν)
  have hPμ_prob : IsProbabilityMeasure Pμ := (hgood.isProbabilityDensity μ hμ).isProbabilityMeasure
  have hPν_prob : IsProbabilityMeasure Pν := (hgood.isProbabilityDensity ν hν).isProbabilityMeasure
  set a := hellingerAffinity P p μ ν
  have ha_nn : 0 ≤ a := hellingerAffinity_nonneg P p μ ν
  have ha_le : a ≤ 1 := hellingerAffinity_le_one_of_isProbabilityDensity
    (hgood.isProbabilityDensity μ hμ) (hgood.isProbabilityDensity ν hν)
  have hetv := InformationTheory.etvDist_sq_le_four_mul_one_sub_ehellingerAffinity_sq
    (μ := Pμ) (ν := Pν)
  rw [← ofReal_hellingerAffinity_eq_ehellingerAffinity
    (hgood.isProbabilityDensity μ hμ) (hgood.isProbabilityDensity ν hν)] at hetv
  have hrhs_ne_top : (4 : ℝ≥0∞) * (1 - ENNReal.ofReal a ^ 2) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hreal := ENNReal.toReal_mono hrhs_ne_top hetv
  have hlhs_eq : (etvDist Pμ Pν ^ 2).toReal = tvDist Pμ Pν ^ 2 := by
    rw [sq, ENNReal.toReal_mul, ← sq, tvDist]
  have hrhs_eq : ((4 : ℝ≥0∞) * (1 - ENNReal.ofReal a ^ 2)).toReal = 4 * (1 - a ^ 2) := by
    have ha2_le : a ^ 2 ≤ 1 := by nlinarith
    have hof_sq : ENNReal.ofReal a ^ 2 = ENNReal.ofReal (a ^ 2) := by
      rw [sq, ← ENNReal.ofReal_mul ha_nn, ← sq]
    rw [ENNReal.toReal_mul, hof_sq,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 ha2_le) ENNReal.one_ne_top,
      ENNReal.toReal_ofReal (sq_nonneg a)]
    norm_num
  rw [hlhs_eq, hrhs_eq] at hreal
  have htv_nn : 0 ≤ tvDist Pμ Pν := ENNReal.toReal_nonneg
  have h1a2 : 1 - a ^ 2 ≤ 2 * (1 - a) := by nlinarith
  have hsq_lt : tvDist Pμ Pν ^ 2 < η ^ 2 := by nlinarith
  nlinarith

private lemma exists_nat_tail_prob_lt (μ : Measure Ω) [IsProbabilityMeasure μ]
    {gHat : Ω → ℝ} (hgHat : Measurable gHat) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, μ.real {ω | (N : ℝ) < (|gHat ω|)} < η := by
  let E_n : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) < (|gHat ω|)}
  have hmeas : ∀ n, MeasurableSet (E_n n) := fun n ↦
    measurableSet_lt measurable_const hgHat.norm
  have hanti : Antitone E_n := fun m n hmn ω hω ↦
    show (m : ℝ) < |gHat ω| from lt_of_le_of_lt (Nat.cast_le.2 hmn) hω
  have hiInter : ⋂ n, E_n n = ∅ := by
    ext ω
    simp only [mem_iInter, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt,
      E_n]
    exact exists_nat_ge |gHat ω|
  have htend := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hmeas n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top μ (E_n 0)⟩
  rw [hiInter, measure_empty] at htend
  have hη_pos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop'.1 htend _ (Iio_mem_nhds hη_pos))
  refine ⟨N, ?_⟩
  have hlt : μ (E_n N) < ENNReal.ofReal η := hN N le_rfl
  exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hlt |>.trans_eq
    (ENNReal.toReal_ofReal hη.le)

/-- For any Borel measurable estimator `gHat : Ω → ℝ`, compact state set `𝒳` mapped into `ℳ` by an
affine map `A`, good pair `(p, ℱ)`, and error tolerance `0 < ε`, the set
`epsRiskSet P 𝒳 g A p gHat ε` is nonempty. -/
theorem nonempty_epsRiskSet_of_measurable (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {gHat : Ω → ℝ} (hgHat : Measurable gHat) {ε : ℝ} (hε₀ : 0 < ε) :
    (epsRiskSet P 𝒳 g A p gHat ε).Nonempty := by
  rcases 𝒳.eq_empty_or_nonempty with rfl | h𝒳_ne
  · exact ⟨0, by simp [hε₀]⟩
  have hcontA : Continuous A := by
    have heq : (A : E → M) = fun x ↦ A.linear (x - 0) + A 0 := by
      ext x
      have hx : x = (x -ᵥ (0 : E)) +ᵥ (0 : E) := by simp
      conv_lhs => rw [hx, AffineMap.map_vadd]
      simp [vsub_eq_sub, vadd_eq_add]
    rw [heq]
    exact (A.linear.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).add continuous_const
  let η : ℝ := ε / 3
  have hη : 0 < η := by positivity
  have hopen_cover : ∀ z : 𝒳, ∃ U : Set E, IsOpen U ∧ z.1 ∈ U ∧
      ∀ x ∈ U ∩ 𝒳, 1 - η ^ 2 / 9 < hellingerAffinity P p (A x) (A z.1) := by
    intro z
    have hcont_z : ContinuousOn (fun x ↦ hellingerAffinity P p (A x) (A z.1)) 𝒳 := by
      refine hgood.continuousOn_hellingerAffinity.comp
        (hcontA.continuousOn.prodMk continuousOn_const) ?_
      intro x hx
      exact ⟨hA hx, hA z.2⟩
    have hz_val : 1 - η ^ 2 / 9 < hellingerAffinity P p (A z.1) (A z.1) := by
      rw [hellingerAffinity_self_of_isProbabilityDensity
        (hgood.isProbabilityDensity (A z.1) (hA z.2))]
      have hsq : 0 < η ^ 2 / 9 := by positivity
      linarith
    obtain ⟨U, hU_open, hzU, hU_sub⟩ :=
      continuousOn_iff.1 hcont_z z.1 z.2 (Set.Ioi (1 - η ^ 2 / 9)) isOpen_Ioi hz_val
    exact ⟨U, hU_open, hzU, fun x hx ↦ hU_sub hx⟩
  choose U hU_open hzU hU_aff using hopen_cover
  have hcov : 𝒳 ⊆ ⋃ z : 𝒳, U z := fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hzU ⟨x, hx⟩⟩
  obtain ⟨F, hF_cov⟩ := h𝒳_comp.elim_finite_subcover U hU_open hcov
  have hN_ex : ∀ z : 𝒳, ∃ N : ℕ,
      (densityMeasure P (p (A z.1))).real {ω | (N : ℝ) < (|gHat ω|)} < η := by
    intro z
    have hprob : IsProbabilityMeasure (densityMeasure P (p (A z.1))) :=
      (hgood.isProbabilityDensity (A z.1) (hA z.2)).isProbabilityMeasure
    exact exists_nat_tail_prob_lt (densityMeasure P (p (A z.1))) hgHat hη
  choose N_of hN_of using hN_ex
  let N_max : ℕ := F.sup N_of
  obtain ⟨M_g, hM_g⟩ :=
    (h𝒳_comp.image (continuous_const.inner (𝕜 := ℝ) continuous_id).abs).bddAbove
  let δ : ℝ := (N_max : ℝ) + max 0 M_g
  refine ⟨δ, ?_⟩
  rw [mem_epsRiskSet_iff]
  refine (worstCaseTailProb_le_of_forall_le h𝒳_ne (c := 2 * η) fun x hx ↦ ?_).trans_lt (by
    dsimp [η]; linarith)
  have hx_union := hF_cov hx
  simp only [mem_iUnion, exists_prop] at hx_union
  obtain ⟨z, hzF, hxU⟩ := hx_union
  have htv : tvDist (densityMeasure P (p (A x))) (densityMeasure P (p (A z.1))) < η :=
    tvDist_lt_of_hellingerAffinity_gt hgood (hA hx) (hA z.2) hη (hU_aff z x ⟨hxU, hx⟩)
  let P_x := densityMeasure P (p (A x))
  let P_z := densityMeasure P (p (A z.1))
  have hPx_prob : IsProbabilityMeasure P_x :=
    (hgood.isProbabilityDensity (A x) (hA hx)).isProbabilityMeasure
  have hPz_prob : IsProbabilityMeasure P_z :=
    (hgood.isProbabilityDensity (A z.1) (hA z.2)).isProbabilityMeasure
  let S_x : Set Ω := {ω | δ < (|gHat ω - ⟪g, x⟫_ℝ|)}
  have hSx_meas : MeasurableSet S_x :=
    measurableSet_lt measurable_const (hgHat.sub measurable_const).norm
  have hdiff := abs_measureReal_sub_le_tvDist (μ := P_x) (ν := P_z) hSx_meas
  have hgx_le : |⟪g, x⟫_ℝ| ≤ max 0 M_g :=
    (hM_g ⟨x, hx, rfl⟩).trans (le_max_right 0 M_g)
  have hSx_sub : S_x ⊆ {ω | (N_of z : ℝ) < (|gHat ω|)} := by
    intro ω hω
    have hN_le : (N_of z : ℝ) ≤ (N_max : ℝ) := Nat.cast_le.2 (Finset.le_sup hzF)
    have htri : |gHat ω - ⟪g, x⟫_ℝ| ≤ |gHat ω| + |⟪g, x⟫_ℝ| := abs_sub _ _
    change δ < |gHat ω - ⟪g, x⟫_ℝ| at hω
    dsimp [δ] at hω
    change (N_of z : ℝ) < |gHat ω|
    linarith
  have hPz_le : P_z.real S_x < η :=
    (measureReal_mono hSx_sub).trans_lt (hN_of z)
  have habs := (le_abs_self (P_x.real S_x - P_z.real S_x)).trans hdiff
  linarith

/-- Nonnegativity of the $\epsilon$-risk `0 ≤ epsRisk P 𝒳 g A p gHat ε` for any Borel measurable
estimator `gHat` when `𝒳` is nonempty and compact, `A` maps `𝒳` into `ℳ`, and `0 < ε < 1`. -/
theorem epsRisk_nonneg (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {gHat : Ω → ℝ} (hgHat : Measurable gHat) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 ≤ epsRisk P 𝒳 g A p gHat ε := by
  rw [epsRisk_def]
  exact le_csInf (nonempty_epsRiskSet_of_measurable hgood h𝒳_comp hA hgHat hε₀)
    (zero_mem_lowerBounds_epsRiskSet hgood h𝒳_ne hA gHat hε₁)

/-- Nonnegativity of the minimax optimal risk `0 ≤ minimaxEpsRisk P 𝒳 g A p ε` when `𝒳` is nonempty
and compact, `A` maps `𝒳` into `ℳ`, and `0 < ε < 1`. -/
theorem minimaxEpsRisk_nonneg (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 ≤ minimaxEpsRisk P 𝒳 g A p ε := by
  rw [minimaxEpsRisk_def]
  refine le_csInf ⟨epsRisk P 𝒳 g A p 0 ε, 0, measurable_const, rfl⟩ ?_
  rintro _ ⟨gHat, hgHat, rfl⟩
  exact epsRisk_nonneg hgood h𝒳_ne h𝒳_comp hA hgHat hε₀ hε₁

/-- The minimax optimal risk is at most `epsRisk P 𝒳 g A p gHat ε` for every Borel measurable
estimator `gHat : Ω → ℝ`. -/
theorem minimaxEpsRisk_le_epsRisk_of_measurable (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {gHat : Ω → ℝ} (hgHat : Measurable gHat) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    minimaxEpsRisk P 𝒳 g A p ε ≤ epsRisk P 𝒳 g A p gHat ε := by
  rw [minimaxEpsRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨gHat, hgHat, rfl⟩
  rintro _ ⟨h, hh, rfl⟩
  exact epsRisk_nonneg hgood h𝒳_ne h𝒳_comp hA hh hε₀ hε₁

/-- The minimax optimal risk is at most the affine risk `affineEpsRisk P 𝒳 g A p ℱ ε`. -/
theorem minimaxEpsRisk_le_affineEpsRisk (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    minimaxEpsRisk P 𝒳 g A p ε ≤ affineEpsRisk P 𝒳 g A p ℱ ε := by
  rw [affineEpsRisk_def]
  refine le_csInf ⟨epsRisk P 𝒳 g A p 0 ε, 0, mem_univ _, rfl⟩ ?_
  rintro _ ⟨gHat, -, rfl⟩
  exact minimaxEpsRisk_le_epsRisk_of_measurable hgood h𝒳_ne h𝒳_comp hA
    (hgood.measurable_mem gHat.1 gHat.2) hε₀ hε₁

/-- For any affine estimator `gHat ∈ ℱ`,
`affineEpsRisk P 𝒳 g A p ℱ ε ≤ epsRisk P 𝒳 g A p gHat ε`. -/
theorem affineEpsRisk_le_epsRisk_of_mem (hgood : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {gHat : Ω → ℝ} (hgHat : gHat ∈ ℱ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    affineEpsRisk P 𝒳 g A p ℱ ε ≤ epsRisk P 𝒳 g A p gHat ε := by
  rw [affineEpsRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨gHat, hgHat⟩, mem_univ _, rfl⟩
  rintro _ ⟨φ, -, rfl⟩
  exact epsRisk_nonneg hgood h𝒳_ne h𝒳_comp hA (hgood.measurable_mem φ.1 φ.2) hε₀ hε₁

end CompactRiskBounds

end EpsRisk

/-! ### Concrete discrete good-pair instance -/

section DiscreteExample

/-- Concrete good pair for Bernoulli observations on `Bool` with counting measure `Measure.count`,
parameter domain `Set.Ioo (0 : ℝ) 1`, density `p μ b = if b then μ else 1 - μ`, and full estimator
space `⊤ : Submodule ℝ (Bool → ℝ)`. -/
theorem isGoodPair_bernoulli_Ioo :
    IsGoodPair (Measure.count : Measure Bool) (Set.Ioo (0 : ℝ) 1)
      (fun (μ : ℝ) (b : Bool) ↦ if b then μ else 1 - μ)
      (⊤ : Submodule ℝ (Bool → ℝ)) where
  convex_param := convex_Ioo 0 1
  relOpen_param := by
    refine Subset.antisymm intrinsicInterior_subset ?_
    conv_lhs => rw [← (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).interior_eq]
    exact interior_subset_intrinsicInterior
  isProbabilityDensity μ hμ :=
    { measurable := fun _ _ ↦ trivial
      nonneg := fun b ↦ by cases b <;> dsimp <;> linarith [hμ.1, hμ.2]
      integrable := Integrable.of_finite
      integral_eq_one := by
        rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
        simp }
  density_pos μ hμ b := by cases b <;> dsimp <;> linarith [hμ.1, hμ.2]
  measurable_mem _ _ _ _ := trivial
  const_mem _ := trivial
  log_div_mem _ _ _ _ := trivial
  integrable_exp_mul _ _ _ _ := Integrable.of_finite
  concaveOn_logMgf φ _ := by
    refine ⟨convex_Ioo 0 1, fun μ hμ ν hν a b ha hb hab ↦ ?_⟩
    have hval (θ : ℝ) : logMgf (Measure.count : Measure Bool)
        (fun (t : ℝ) (x : Bool) ↦ if x then t else 1 - t) φ θ =
        Real.log (Real.exp (φ true) * θ + Real.exp (φ false) * (1 - θ)) := by
      rw [logMgf_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp
    rw [hval μ, hval ν, hval (a • μ + b • ν)]
    let L : ℝ → ℝ := fun θ ↦ Real.exp (φ true) * θ + Real.exp (φ false) * (1 - θ)
    have hL_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : 0 < L θ := by
      dsimp [L]
      have h1 : 0 < Real.exp (φ true) := Real.exp_pos _
      have h2 : 0 < Real.exp (φ false) := Real.exp_pos _
      nlinarith [hθ.1, hθ.2]
    have hL_aff : L (a • μ + b • ν) = a • L μ + b • L ν := by
      change Real.exp (φ true) * (a * μ + b * ν) + Real.exp (φ false) * (1 - (a * μ + b * ν)) =
        a * (Real.exp (φ true) * μ + Real.exp (φ false) * (1 - μ)) +
          b * (Real.exp (φ true) * ν + Real.exp (φ false) * (1 - ν))
      rw [show (1 : ℝ) - (a * μ + b * ν) = (a + b) - (a * μ + b * ν) by rw [hab]]
      ring
    change a • Real.log (L μ) + b • Real.log (L ν) ≤ Real.log (L (a • μ + b • ν))
    rw [hL_aff]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (hL_pos hμ) (hL_pos hν) ha hb hab

end DiscreteExample

end Papers.arxiv_2112_03390
