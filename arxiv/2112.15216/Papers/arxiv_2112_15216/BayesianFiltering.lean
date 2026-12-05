module

/- Source paper attribution (adapted work):
   Adapted from: Peter Jan van Leeuwen, Dan Crisan, Oana Lang, and Roland Potthast,
   "Bayesian Inference for Fluid Dynamics: A Case Study for the Stochastic Rotating
   Shallow Water Model", arXiv:2112.15216 (v1), https://arxiv.org/abs/2112.15216.
   Copyright (c) 2021 Peter Jan van Leeuwen, Dan Crisan, Oana Lang, Roland Potthast;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.FeynmanKacSemigroup
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Nonlinear Bayesian Filtering, Particle Approximations, and Ensemble Diagnostics

Sequential Bayesian data assimilation, weighted empirical particle approximations, tempered
posterior transformations, and Euclidean ensemble error diagnostics for
`arXiv:2112.15216v1`:

1. **Additive Gaussian observation model and likelihoods**: noisy observation map
   `ProbabilityTheory.noisyObservation`, standard and isotropic Euclidean Gaussian densities
   `ProbabilityTheory.stdGaussianObsDensity` and `ProbabilityTheory.isotropicGaussianObsDensity`,
   and observation likelihood `ProbabilityTheory.obsLikelihood`, together with `[0, 1]` bounds,
   bridge to `ProbabilityTheory.gaussianObsLikelihood`, and the conditional observation law
   integral identity `ProbabilityTheory.setIntegral_obsLikelihood_eq_prob_noisyObservation`.
2. **Bayesian prediction-assimilation recursion and tempered posteriors**: normalizing constant
   `ProbabilityTheory.bayesNormalizer`, Markov forecast prior `ProbabilityTheory.forecastPrior`,
   projective-product assimilation step `ProbabilityTheory.assimilationStep`, discrete-time
   posterior recursion `ProbabilityTheory.filteringPosteriorFlow`, and tempered posterior
   `ProbabilityTheory.temperedPosterior`, with scale invariance, ratio evaluation, probability
   measure preservation, bridge to `ProbabilityTheory.feynmanKacStep`, and equivariance under
   measurable equivalences.
3. **Weighted empirical particle measures**: Dirac mixture `ProbabilityTheory.particleMeasure` and
   equal-weight prior `ProbabilityTheory.uniformParticleMeasure`, with observable pairing,
   pushforward under model evolution maps, and exact Bayesian importance-weight update into
   `ProbabilityTheory.normalizeWeights`.
4. **Euclidean ensemble diagnostics**: vector mean `ProbabilityTheory.ensembleMeanVec`, root mean
   square error `ProbabilityTheory.ensembleRMSE`, and ensemble spread
   `ProbabilityTheory.ensembleSpread`, with coordinate bridge to `ProbabilityTheory.ensembleMean`
   and the orthogonal mean-squared error decomposition
   `ProbabilityTheory.mean_sq_dist_eq_ensembleRMSE_sq_add_ensembleSpread_sq`, followed by a
   concrete 50-particle non-vacuity instantiation on $\mathbb{R}^3$.

## Main declarations

- Observation model and Gaussian likelihoods:
  `ProbabilityTheory.noisyObservation`, `ProbabilityTheory.stdGaussianObsDensity`,
  `ProbabilityTheory.isotropicGaussianObsDensity`, `ProbabilityTheory.obsLikelihood`,
  `ProbabilityTheory.stdGaussianObsDensity_pos`, `ProbabilityTheory.stdGaussianObsDensity_le_one`,
  `ProbabilityTheory.isotropicGaussianObsDensity_one`,
  `ProbabilityTheory.isotropicGaussianObsDensity_pos`, `ProbabilityTheory.obsLikelihood_pos`,
  `ProbabilityTheory.obsLikelihood_le_one`, `ProbabilityTheory.measurable_obsLikelihood`,
  `ProbabilityTheory.isBoundedMeasurable_obsLikelihood`,
  `ProbabilityTheory.obsLikelihood_eq_mul_gaussianObsLikelihood`,
  `ProbabilityTheory.setIntegral_obsLikelihood_eq_prob_noisyObservation`.
- Filtering recursion and tempered posteriors:
  `ProbabilityTheory.bayesNormalizer`, `ProbabilityTheory.forecastPrior`,
  `ProbabilityTheory.assimilationStep`, `ProbabilityTheory.filteringPosteriorFlow`,
  `ProbabilityTheory.temperedPosterior`, `ProbabilityTheory.boltzmannGibbs_const_mul`,
  `ProbabilityTheory.assimilationStep_measureReal_apply`,
  `ProbabilityTheory.bayesNormalizer_obsLikelihood_pos`,
  `ProbabilityTheory.isProbabilityMeasure_assimilationStep`,
  `ProbabilityTheory.isProbabilityMeasure_filteringPosteriorFlow`,
  `ProbabilityTheory.forecastPrior_assimilationStep_eq_feynmanKacStep`,
  `ProbabilityTheory.map_measurableEquiv_boltzmannGibbs`,
  `ProbabilityTheory.map_measurableEquiv_temperedPosterior`.
- Empirical particle approximations:
  `ProbabilityTheory.particleMeasure`, `ProbabilityTheory.uniformParticleMeasure`,
  `ProbabilityTheory.measureEval_particleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_particleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_uniformParticleMeasure`,
  `ProbabilityTheory.map_particleMeasure`,
  `ProbabilityTheory.boltzmannGibbs_uniformParticleMeasure`.
- Ensemble diagnostics and 50-particle $\mathbb{R}^3$ verification:
  `ProbabilityTheory.ensembleMeanVec`, `ProbabilityTheory.ensembleRMSE`,
  `ProbabilityTheory.ensembleSpread`, `ProbabilityTheory.ensembleMeanVec_apply_eq_ensembleMean`,
  `ProbabilityTheory.ensembleRMSE_nonneg`, `ProbabilityTheory.ensembleSpread_nonneg`,
  `ProbabilityTheory.mean_sq_dist_eq_ensembleRMSE_sq_add_ensembleSpread_sq`,
  `ProbabilityTheory.nonvacuous_filtering_and_particle_update_fin50_fin3`.

## Source correspondence

- `arXiv:2112.15216v1`, `\label{particlefiltersection}` (Introduction, observation model,
  Gaussian likelihood integral identity, and particle pushforward):
  `ProbabilityTheory.noisyObservation`, `ProbabilityTheory.stdGaussianObsDensity`,
  `ProbabilityTheory.isotropicGaussianObsDensity`, `ProbabilityTheory.obsLikelihood`,
  `ProbabilityTheory.stdGaussianObsDensity_le_one`,
  `ProbabilityTheory.setIntegral_obsLikelihood_eq_prob_noisyObservation`,
  `ProbabilityTheory.particleMeasure`, `ProbabilityTheory.uniformParticleMeasure`,
  `ProbabilityTheory.map_particleMeasure`,
  `ProbabilityTheory.boltzmannGibbs_uniformParticleMeasure`.
- `arXiv:2112.15216v1`, `\label{recursionformula}` (projective-product filtering recursion and
  tempered posterior representation):
  `ProbabilityTheory.bayesNormalizer`, `ProbabilityTheory.forecastPrior`,
  `ProbabilityTheory.assimilationStep`, `ProbabilityTheory.filteringPosteriorFlow`,
  `ProbabilityTheory.temperedPosterior`, `ProbabilityTheory.boltzmannGibbs_const_mul`,
  `ProbabilityTheory.assimilationStep_measureReal_apply`,
  `ProbabilityTheory.isProbabilityMeasure_filteringPosteriorFlow`,
  `ProbabilityTheory.forecastPrior_assimilationStep_eq_feynmanKacStep`,
  `ProbabilityTheory.map_measurableEquiv_boltzmannGibbs`,
  `ProbabilityTheory.map_measurableEquiv_temperedPosterior`.
- `arXiv:2112.15216v1`, Lorenz '63 and SRSW data assimilation diagnostics (RMSE and ES):
  `ProbabilityTheory.ensembleMeanVec`, `ProbabilityTheory.ensembleRMSE`,
  `ProbabilityTheory.ensembleSpread`, `ProbabilityTheory.ensembleMeanVec_apply_eq_ensembleMean`,
  `ProbabilityTheory.mean_sq_dist_eq_ensembleRMSE_sq_add_ensembleSpread_sq`,
  `ProbabilityTheory.nonvacuous_filtering_and_particle_update_fin50_fin3`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_15216

/-! ### Additive Gaussian observation model and likelihoods -/

section ObservationModel

/-- Additive noisy observation random variable $Z(\omega) = \mathscr{H}(X(\omega)) + V(\omega)$
associated to an observation map $H : E \to F$, signal $X : \Omega \to E$, and noise
$V : \Omega \to F$. -/
def noisyObservation {Ω E F : Type*} [Add F] (H : E → F) (X : Ω → E) (V : Ω → F) (ω : Ω) : F :=
  H (X ω) + V ω

/-- Definitional unfolding of `ProbabilityTheory.noisyObservation`. -/
lemma noisyObservation_def {Ω E F : Type*} [Add F] (H : E → F) (X : Ω → E) (V : Ω → F) :
    noisyObservation H X V = fun ω ↦ H (X ω) + V ω := rfl

@[simp, grind =]
lemma noisyObservation_apply {Ω E F : Type*} [Add F] (H : E → F) (X : Ω → E) (V : Ω → F)
    (ω : Ω) : noisyObservation H X V ω = H (X ω) + V ω := rfl

/-- Standard $d_Z$-dimensional Euclidean Gaussian Lebesgue density
$g(v) = (2\pi)^{-d_Z / 2} \exp(-\frac{1}{2} \|v\|^2)$ on `EuclideanSpace ℝ (Fin dZ)`. -/
noncomputable def stdGaussianObsDensity (dZ : ℕ) (v : EuclideanSpace ℝ (Fin dZ)) : ℝ :=
  (2 * Real.pi) ^ (-(dZ : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.stdGaussianObsDensity`. -/
lemma stdGaussianObsDensity_def (dZ : ℕ) :
    stdGaussianObsDensity dZ =
      fun v ↦ (2 * Real.pi) ^ (-(dZ : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := rfl

@[simp, grind =]
lemma stdGaussianObsDensity_apply (dZ : ℕ) (v : EuclideanSpace ℝ (Fin dZ)) :
    stdGaussianObsDensity dZ v =
      (2 * Real.pi) ^ (-(dZ : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := rfl

/-- Isotropic $d_Z$-dimensional Euclidean Gaussian observation error density with noise scale
$\sigma$: $(2\pi\sigma^2)^{-d_Z / 2} \exp(-\|v\|^2 / (2\sigma^2))$. -/
noncomputable def isotropicGaussianObsDensity (σ : ℝ) (dZ : ℕ)
    (v : EuclideanSpace ℝ (Fin dZ)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(dZ : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.isotropicGaussianObsDensity`. -/
lemma isotropicGaussianObsDensity_def (σ : ℝ) (dZ : ℕ) :
    isotropicGaussianObsDensity σ dZ =
      fun v ↦ (2 * Real.pi * σ ^ 2) ^ (-(dZ : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2)) := rfl

@[simp, grind =]
lemma isotropicGaussianObsDensity_apply (σ : ℝ) (dZ : ℕ) (v : EuclideanSpace ℝ (Fin dZ)) :
    isotropicGaussianObsDensity σ dZ v =
      (2 * Real.pi * σ ^ 2) ^ (-(dZ : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Standard-normal observation likelihood $g^z(x) = g(z - \mathscr{H}(x))$ on
`EuclideanSpace ℝ (Fin dX)` given observation operator
$H : \mathbb{R}^{d_X} \to \mathbb{R}^{d_Z}$ and observed vector $z \in \mathbb{R}^{d_Z}$. -/
noncomputable def obsLikelihood {dX dZ : ℕ}
    (H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ))
    (z : EuclideanSpace ℝ (Fin dZ)) (x : EuclideanSpace ℝ (Fin dX)) : ℝ :=
  stdGaussianObsDensity dZ (z - H x)

/-- Definitional unfolding of `ProbabilityTheory.obsLikelihood`. -/
lemma obsLikelihood_def {dX dZ : ℕ}
    (H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ))
    (z : EuclideanSpace ℝ (Fin dZ)) :
    obsLikelihood H z = fun x ↦ stdGaussianObsDensity dZ (z - H x) := rfl

@[simp, grind =]
lemma obsLikelihood_apply {dX dZ : ℕ}
    (H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ))
    (z : EuclideanSpace ℝ (Fin dZ)) (x : EuclideanSpace ℝ (Fin dX)) :
    obsLikelihood H z x = stdGaussianObsDensity dZ (z - H x) := rfl

/-- For every dimension $d_Z \in \mathbb{N}$ and $v \in \mathbb{R}^{d_Z}$,
`stdGaussianObsDensity dZ v` is strictly positive. -/
theorem stdGaussianObsDensity_pos (dZ : ℕ) (v : EuclideanSpace ℝ (Fin dZ)) :
    0 < stdGaussianObsDensity dZ v :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- For every dimension $d_Z \in \mathbb{N}$ and $v \in \mathbb{R}^{d_Z}$,
`stdGaussianObsDensity dZ v` is bounded above by $1$. -/
theorem stdGaussianObsDensity_le_one (dZ : ℕ) (v : EuclideanSpace ℝ (Fin dZ)) :
    stdGaussianObsDensity dZ v ≤ 1 := by
  rw [stdGaussianObsDensity_apply]
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hexp_le : -(dZ : ℝ) / 2 ≤ 0 := by
    have hdZ : (0 : ℝ) ≤ (dZ : ℝ) := Nat.cast_nonneg dZ
    linarith
  have h1 : (2 * Real.pi) ^ (-(dZ : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hpi hexp_le
  have h2 : Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsq : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
    linarith
  exact (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- At unit noise scale $\sigma = 1$, `isotropicGaussianObsDensity 1 dZ` coincides with
`stdGaussianObsDensity dZ`. -/
theorem isotropicGaussianObsDensity_one (dZ : ℕ) (v : EuclideanSpace ℝ (Fin dZ)) :
    isotropicGaussianObsDensity 1 dZ v = stdGaussianObsDensity dZ v := by
  rw [isotropicGaussianObsDensity_apply, stdGaussianObsDensity_apply]
  congr 1
  · norm_num
  · congr 1
    ring

/-- For any nonzero noise scale $\sigma \ne 0$, `isotropicGaussianObsDensity σ dZ v` is strictly
positive. -/
theorem isotropicGaussianObsDensity_pos {σ : ℝ} (hσ : σ ≠ 0) (dZ : ℕ)
    (v : EuclideanSpace ℝ (Fin dZ)) : 0 < isotropicGaussianObsDensity σ dZ v := by
  rw [isotropicGaussianObsDensity_apply]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- The standard-normal observation likelihood `obsLikelihood H z x` is strictly positive for all
states $x \in \mathbb{R}^{d_X}$ and observations $z \in \mathbb{R}^{d_Z}$. -/
theorem obsLikelihood_pos {dX dZ : ℕ}
    (H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ))
    (z : EuclideanSpace ℝ (Fin dZ)) (x : EuclideanSpace ℝ (Fin dX)) :
    0 < obsLikelihood H z x :=
  stdGaussianObsDensity_pos dZ (z - H x)

/-- The standard-normal observation likelihood `obsLikelihood H z x` is at most $1$ for all
$d_X, d_Z \in \mathbb{N}$, $z \in \mathbb{R}^{d_Z}$, and $x \in \mathbb{R}^{d_X}$. -/
theorem obsLikelihood_le_one {dX dZ : ℕ}
    (H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ))
    (z : EuclideanSpace ℝ (Fin dZ)) (x : EuclideanSpace ℝ (Fin dX)) :
    obsLikelihood H z x ≤ 1 :=
  stdGaussianObsDensity_le_one dZ (z - H x)

private lemma continuous_stdGaussianObsDensity (dZ : ℕ) :
    Continuous (stdGaussianObsDensity dZ) := by
  rw [stdGaussianObsDensity_def]
  fun_prop

/-- If the observation operator $H : \mathbb{R}^{d_X} \to \mathbb{R}^{d_Z}$ is Borel-measurable,
then `obsLikelihood H z` is Borel-measurable for every $z \in \mathbb{R}^{d_Z}$. -/
theorem measurable_obsLikelihood {dX dZ : ℕ}
    {H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ)} (hH : Measurable H)
    (z : EuclideanSpace ℝ (Fin dZ)) : Measurable (obsLikelihood H z) := by
  rw [obsLikelihood_def]
  exact ((continuous_stdGaussianObsDensity dZ).comp
    (continuous_const.sub continuous_id)).measurable.comp hH

/-- If $H : \mathbb{R}^{d_X} \to \mathbb{R}^{d_Z}$ is Borel-measurable, then `obsLikelihood H z`
is bounded measurable (`MeasureTheory.IsBoundedMeasurable`) for every $z \in \mathbb{R}^{d_Z}$. -/
theorem isBoundedMeasurable_obsLikelihood {dX dZ : ℕ}
    {H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ)} (hH : Measurable H)
    (z : EuclideanSpace ℝ (Fin dZ)) : IsBoundedMeasurable (obsLikelihood H z) :=
  ⟨measurable_obsLikelihood hH z, 1, fun x ↦ by
    rw [abs_of_pos (obsLikelihood_pos H z x)]
    exact obsLikelihood_le_one H z x⟩

/-- Factorization of `ProbabilityTheory.obsLikelihood` as the Gaussian normalization constant
$(2\pi)^{-d_Z / 2}$ times the unnormalized unit-precision likelihood
`ProbabilityTheory.gaussianObsLikelihood 1`. -/
theorem obsLikelihood_eq_mul_gaussianObsLikelihood {dX dZ : ℕ}
    (H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ))
    (z : EuclideanSpace ℝ (Fin dZ)) (x : EuclideanSpace ℝ (Fin dX)) :
    obsLikelihood H z x =
      (2 * Real.pi) ^ (-(dZ : ℝ) / 2) *
        gaussianObsLikelihood (1 : Matrix (Fin dZ) (Fin dZ) ℝ)
          (fun x' i ↦ H x' i) (fun i ↦ z i) x := by
  rw [obsLikelihood_apply, stdGaussianObsDensity_apply, gaussianObsLikelihood_apply,
    obsQuadraticForm_apply, Matrix.one_mulVec]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  simp only [Pi.sub_apply, PiLp.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma prod_gaussianPDFReal_eq_stdGaussianObsDensity (dZ : ℕ) (u : Fin dZ → ℝ) :
    ∏ i : Fin dZ, gaussianPDFReal 0 1 (u i) =
      stdGaussianObsDensity dZ (WithLp.toLp 2 u) := by
  have h1d : ∀ r : ℝ, gaussianPDFReal 0 1 r =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := fun r ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    · congr 1
      ring
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_sum,
    stdGaussianObsDensity_apply, EuclideanSpace.real_norm_sq_eq]
  congr 1
  · congr 1
    ring
  · congr 1
    simp only [Finset.mul_sum]

private lemma measure_pi_gaussianReal_eq_withDensity (dZ : ℕ) :
    Measure.pi (fun _ : Fin dZ ↦ gaussianReal 0 1) =
      (volume : Measure (Fin dZ → ℝ)).withDensity
        (fun u ↦ ENNReal.ofReal (∏ i : Fin dZ, gaussianPDFReal 0 1 (u i))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  let g : Fin dZ → ℝ → ℝ := fun i ↦ (s i).indicator (gaussianPDFReal 0 1)
  have hg_int : ∀ i : Fin dZ, Integrable (g i) volume :=
    fun i ↦ (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hg_nonneg : ∀ (i : Fin dZ) (r : ℝ), 0 ≤ g i r :=
    fun i r ↦ Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg 0 1 y) r
  have hprod_int : Integrable (fun u : Fin dZ → ℝ ↦ ∏ i, gaussianPDFReal 0 1 (u i)) volume :=
    Integrable.fintype_prod_dep (fun _ ↦ integrable_gaussianPDFReal 0 1)
  have hind_eq : (Set.univ.pi s).indicator
        (fun u : Fin dZ → ℝ ↦ ∏ i, gaussianPDFReal 0 1 (u i)) =
      fun u : Fin dZ → ℝ ↦ ∏ i, g i (u i) := by
    ext u
    by_cases hu : u ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hu]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hu i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hu]
      rw [Set.mem_univ_pi, not_forall] at hu
      rcases hu with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem hi₀ _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hprod_int.integrableOn
      (Filter.Eventually.of_forall fun u ↦
        Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (u i)),
    ← integral_indicator (MeasurableSet.univ_pi hs), hind_eq,
    integral_fintype_prod_volume_eq_prod g,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (hg_nonneg i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show g i = (s i).indicator (gaussianPDFReal 0 1) from rfl, integral_indicator (hs i),
    ← gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]

private lemma stdGaussian_eq_withDensity_stdGaussianObsDensity (dZ : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin dZ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin dZ))).withDensity
        (fun v ↦ ENNReal.ofReal (stdGaussianObsDensity dZ v)) := by
  let e : (Fin dZ → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin dZ) := MeasurableEquiv.toLp 2 (Fin dZ → ℝ)
  have hvp : (volume : Measure (Fin dZ → ℝ)).map e = volume :=
    (PiLp.volume_preserving_toLp (Fin dZ)).map_eq
  rw [← map_pi_eq_stdGaussian, measure_pi_gaussianReal_eq_withDensity]
  ext B hB
  change (Measure.map e _ B) = _
  rw [Measure.map_apply e.measurable hB, withDensity_apply _ (hB.preimage e.measurable),
    withDensity_apply _ hB, ← hvp]
  have hf_meas : Measurable (fun v ↦ ENNReal.ofReal (stdGaussianObsDensity dZ v)) :=
    (continuous_stdGaussianObsDensity dZ).measurable.ennreal_ofReal
  rw [setLIntegral_map hB hf_meas e.measurable]
  refine setLIntegral_congr_fun (hB.preimage e.measurable) fun u _ ↦ ?_
  rw [prod_gaussianPDFReal_eq_stdGaussianObsDensity]
  rfl

private lemma integrable_stdGaussianObsDensity (dZ : ℕ) :
    Integrable (stdGaussianObsDensity dZ) (volume : Measure (EuclideanSpace ℝ (Fin dZ))) := by
  have hm : AEStronglyMeasurable (stdGaussianObsDensity dZ) volume :=
    (continuous_stdGaussianObsDensity dZ).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun v ↦ (stdGaussianObsDensity_pos dZ v).le)]
  have huniv : (stdGaussian (EuclideanSpace ℝ (Fin dZ))) Set.univ = 1 := measure_univ
  rw [stdGaussian_eq_withDensity_stdGaussianObsDensity,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [huniv]
  exact ENNReal.one_lt_top

/-- Lebesgue integral representation of the conditional noisy-observation law: for any
$H : \mathbb{R}^{d_X} \to \mathbb{R}^{d_Z}$, fixed state $x \in \mathbb{R}^{d_X}$, Borel set
$A \subseteq \mathbb{R}^{d_Z}$, and standard-Gaussian noise $V : \Omega \to \mathbb{R}^{d_Z}$
under $P$, the integral of `obsLikelihood H z x` over $A$ equals the probability
$P(\{\omega \mid H(x) + V(\omega) \in A\})$. -/
theorem setIntegral_obsLikelihood_eq_prob_noisyObservation {dX dZ : ℕ}
    (H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ))
    (x : EuclideanSpace ℝ (Fin dX)) {A : Set (EuclideanSpace ℝ (Fin dZ))} (hA : MeasurableSet A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin dZ)}
    (hV : HasLaw V (stdGaussian (EuclideanSpace ℝ (Fin dZ))) P) :
    ∫ z in A, obsLikelihood H z x = P.real {ω | H x + V ω ∈ A} := by
  let B : Set (EuclideanSpace ℝ (Fin dZ)) := {v | H x + v ∈ A}
  have hB : MeasurableSet B := hA.preimage (measurable_const_add (H x))
  rw [hV.measureReal_eq hB, stdGaussian_eq_withDensity_stdGaussianObsDensity,
    measureReal_def, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stdGaussianObsDensity dZ).integrableOn
      (Filter.Eventually.of_forall fun v ↦ (stdGaussianObsDensity_pos dZ v).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun v _ ↦ (stdGaussianObsDensity_pos dZ v).le)]
  rw [← integral_indicator hA, ← integral_indicator hB,
    ← integral_sub_right_eq_self (fun v ↦ B.indicator (stdGaussianObsDensity dZ) v) (H x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ A
  · have hsub : z - H x ∈ B := by
      change H x + (z - H x) ∈ A
      rwa [add_sub_cancel]
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hsub, obsLikelihood_apply]
  · have hsub : z - H x ∉ B := by
      change ¬ (H x + (z - H x) ∈ A)
      rwa [add_sub_cancel]
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hsub]

end ObservationModel

/-! ### Projective product, normalizing constant, filtering recursion, and tempered posterior -/

section FilteringRecursion

/-- Bayesian normalizing constant $\beta = \int_E g(x)\,p(\mathrm{d}x)$ of a likelihood potential
$g : E \to \mathbb{R}$ with respect to a prior measure $p$ on $E$. -/
noncomputable def bayesNormalizer {E : Type*} [MeasurableSpace E] (g : E → ℝ) (p : Measure E) :
    ℝ :=
  measureEval p g

/-- Definitional unfolding of `ProbabilityTheory.bayesNormalizer` in terms of
`ProbabilityTheory.measureEval`. -/
lemma bayesNormalizer_def {E : Type*} [MeasurableSpace E] (g : E → ℝ) (p : Measure E) :
    bayesNormalizer g p = measureEval p g := rfl

@[simp, grind =]
lemma bayesNormalizer_apply {E : Type*} [MeasurableSpace E] (g : E → ℝ) (p : Measure E) :
    bayesNormalizer g p = ∫ x, g x ∂p := rfl

/-- Background forecast prior $p = \pi \mathcal{K} = \mathcal{K} \circ_m \pi$ obtained by evolving
an analysis distribution $\pi$ forward along a transition kernel $K : \mathrm{Kernel}\,E\,E$. -/
noncomputable def forecastPrior {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    (π : Measure E) : Measure E :=
  K ∘ₘ π

/-- Definitional unfolding of `ProbabilityTheory.forecastPrior`. -/
lemma forecastPrior_def {E : Type*} [MeasurableSpace E] (K : Kernel E E) :
    forecastPrior K = fun π ↦ K ∘ₘ π := rfl

@[simp, grind =]
lemma forecastPrior_apply {E : Type*} [MeasurableSpace E] (K : Kernel E E) (π : Measure E) :
    forecastPrior K π = K ∘ₘ π := rfl

/-- Single-step Bayesian forecast-and-assimilation operator
$\pi \mapsto g \star (\pi \mathcal{K})$, applying `ProbabilityTheory.boltzmannGibbs` with
likelihood $g$ to `ProbabilityTheory.forecastPrior K π`. -/
noncomputable def assimilationStep {E : Type*} [MeasurableSpace E] (K : Kernel E E) (g : E → ℝ)
    (π : Measure E) : Measure E :=
  boltzmannGibbs g (forecastPrior K π)

/-- Definitional unfolding of `ProbabilityTheory.assimilationStep`. -/
lemma assimilationStep_def {E : Type*} [MeasurableSpace E] (K : Kernel E E) (g : E → ℝ) :
    assimilationStep K g = fun π ↦ boltzmannGibbs g (forecastPrior K π) := rfl

@[simp, grind =]
lemma assimilationStep_apply {E : Type*} [MeasurableSpace E] (K : Kernel E E) (g : E → ℝ)
    (π : Measure E) : assimilationStep K g π = boltzmannGibbs g (K ∘ₘ π) := rfl

/-- Discrete-time Bayesian filtering posterior flow $(\pi_t)_{t \in \mathbb{N}}$ starting from
$\pi_0$ and updating via $\pi_{t+1} = g_t \star (\pi_t \mathcal{K}_t)$. -/
noncomputable def filteringPosteriorFlow {E : Type*} [MeasurableSpace E] (π₀ : Measure E)
    (K : ℕ → Kernel E E) (g : ℕ → E → ℝ) : ℕ → Measure E
  | 0 => π₀
  | t + 1 => assimilationStep (K t) (g t) (filteringPosteriorFlow π₀ K g t)

@[simp, grind =]
lemma filteringPosteriorFlow_zero {E : Type*} [MeasurableSpace E] (π₀ : Measure E)
    (K : ℕ → Kernel E E) (g : ℕ → E → ℝ) :
    filteringPosteriorFlow π₀ K g 0 = π₀ := rfl

/-- One-step recursion formula for `ProbabilityTheory.filteringPosteriorFlow` in terms of
`ProbabilityTheory.assimilationStep`. -/
lemma filteringPosteriorFlow_succ {E : Type*} [MeasurableSpace E] (π₀ : Measure E)
    (K : ℕ → Kernel E E) (g : ℕ → E → ℝ) (t : ℕ) :
    filteringPosteriorFlow π₀ K g (t + 1) =
      assimilationStep (K t) (g t) (filteringPosteriorFlow π₀ K g t) := rfl

@[simp, grind =]
lemma filteringPosteriorFlow_succ_apply {E : Type*} [MeasurableSpace E] (π₀ : Measure E)
    (K : ℕ → Kernel E E) (g : ℕ → E → ℝ) (t : ℕ) :
    filteringPosteriorFlow π₀ K g (t + 1) =
      boltzmannGibbs (g t) (K t ∘ₘ filteringPosteriorFlow π₀ K g t) := rfl

/-- Tempered posterior distribution $\pi^\phi(B) \propto \int_B g(x)^\phi\,p(\mathrm{d}x)$ at
inverse temperature $\phi \in \mathbb{R}$, tilting a prior $p$ by $x \mapsto g(x)^\phi$. -/
noncomputable def temperedPosterior {E : Type*} [MeasurableSpace E] (g : E → ℝ) (φ : ℝ)
    (p : Measure E) : Measure E :=
  boltzmannGibbs (fun x ↦ (g x) ^ φ) p

/-- Definitional unfolding of `ProbabilityTheory.temperedPosterior`. -/
lemma temperedPosterior_def {E : Type*} [MeasurableSpace E] (g : E → ℝ) (φ : ℝ) :
    temperedPosterior g φ = fun p ↦ boltzmannGibbs (fun x ↦ (g x) ^ φ) p := rfl

@[simp, grind =]
lemma temperedPosterior_apply {E : Type*} [MeasurableSpace E] (g : E → ℝ) (φ : ℝ)
    (p : Measure E) : temperedPosterior g φ p = boltzmannGibbs (fun x ↦ (g x) ^ φ) p := rfl

/-- Positive scalar invariance of `ProbabilityTheory.boltzmannGibbs`: scaling a potential $g$ by
any positive constant $c > 0$ leaves the tilted measure unchanged. -/
theorem boltzmannGibbs_const_mul {E : Type*} [MeasurableSpace E] {c : ℝ} (hc : 0 < c)
    (g : E → ℝ) (p : Measure E) :
    boltzmannGibbs (fun x ↦ c * g x) p = boltzmannGibbs g p := by
  by_cases hpos : 0 < measureEval p g
  · have hpos_c : 0 < measureEval p (fun x ↦ c * g x) := by
      rw [measureEval_const_mul]
      exact mul_pos hc hpos
    rw [boltzmannGibbs_of_pos hpos_c, boltzmannGibbs_of_pos hpos, measureEval_const_mul,
      ENNReal.ofReal_mul hc.le]
    ext s hs
    rw [smul_apply, smul_apply, withDensity_apply _ hs, withDensity_apply _ hs,
      smul_eq_mul, smul_eq_mul]
    have hmul : ∫⁻ x in s, ENNReal.ofReal (c * g x) ∂p =
        ENNReal.ofReal c * ∫⁻ x in s, ENNReal.ofReal (g x) ∂p := by
      simp_rw [ENNReal.ofReal_mul hc.le]
      exact lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top
    rw [hmul, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc).ne')
      (Or.inl ENNReal.ofReal_ne_top),
      mul_comm (ENNReal.ofReal c)⁻¹, mul_assoc ((ENNReal.ofReal (measureEval p g))⁻¹),
      ← mul_assoc (ENNReal.ofReal c)⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul]
  · have hle : measureEval p g ≤ 0 := not_lt.mp hpos
    have hle_c : measureEval p (fun x ↦ c * g x) ≤ 0 := by
      rw [measureEval_const_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le hle
    rw [boltzmannGibbs_of_nonpos hle_c, boltzmannGibbs_of_nonpos hle]

/-- Ratio formula for `ProbabilityTheory.assimilationStep` on measurable sets $B \subseteq E$:
$(\mathrm{assimilationStep}\,K\,g\,\pi)(B) =
(\int_B g(x)\,p(\mathrm{d}x)) / \beta$ where $p = \mathrm{forecastPrior}\,K\,\pi$ and
$\beta = \mathrm{bayesNormalizer}\,g\,p$. -/
theorem assimilationStep_measureReal_apply {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    {g : E → ℝ} {π : Measure E} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (forecastPrior K π))
    (hpos : 0 < bayesNormalizer g (forecastPrior K π)) {B : Set E} (hB : MeasurableSet B) :
    (assimilationStep K g π).real B =
      (∫ x in B, g x ∂forecastPrior K π) / bayesNormalizer g (forecastPrior K π) := by
  rw [assimilationStep_apply, ← forecastPrior_apply, bayesNormalizer_def]
  exact boltzmannGibbs_measureReal_apply hg_nonneg hg_int hpos hB

private lemma measureEval_pos_of_boundedMeasurable_pos {E : Type*} [MeasurableSpace E]
    (p : Measure E) [IsProbabilityMeasure p] {g : E → ℝ} (hg : IsBoundedMeasurable g)
    (hg_pos : ∀ x, 0 < g x) : 0 < measureEval p g := by
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hg_pos x).le) hg.integrable_finite).mpr ?_
  rw [show Function.support g = Set.univ from Set.eq_univ_of_forall fun x ↦ (hg_pos x).ne',
    measure_univ]
  exact zero_lt_one

/-- For any probability measure $p$ on $\mathbb{R}^{d_X}$ and Borel-measurable observation
operator $H : \mathbb{R}^{d_X} \to \mathbb{R}^{d_Z}$, the normalizing constant
`bayesNormalizer (obsLikelihood H z) p` is strictly positive. -/
theorem bayesNormalizer_obsLikelihood_pos {dX dZ : ℕ}
    {H : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ)} (hH : Measurable H)
    (z : EuclideanSpace ℝ (Fin dZ)) (p : Measure (EuclideanSpace ℝ (Fin dX)))
    [IsProbabilityMeasure p] :
    0 < bayesNormalizer (obsLikelihood H z) p := by
  rw [bayesNormalizer_def]
  exact measureEval_pos_of_boundedMeasurable_pos p
    (isBoundedMeasurable_obsLikelihood hH z) (obsLikelihood_pos H z)

/-- A Markov transition kernel $K$ and a strictly positive bounded measurable likelihood $g$
map any probability measure $\pi$ to a probability measure under `assimilationStep K g`. -/
theorem isProbabilityMeasure_assimilationStep {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] {g : E → ℝ} (hg : IsBoundedMeasurable g)
    (hg_pos : ∀ x, 0 < g x) (π : Measure E) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (assimilationStep K g π) := by
  rw [assimilationStep_apply]
  exact isProbabilityMeasure_boltzmannGibbs (fun x ↦ (hg_pos x).le) hg.integrable_finite
    (measureEval_pos_of_boundedMeasurable_pos (K ∘ₘ π) hg hg_pos)

/-- Starting from a probability measure $\pi_0$ on $\mathbb{R}^{d_X}$ with Markov transition
kernels $(K_t)_{t \in \mathbb{N}}$ and Borel-measurable observation operators
$(H_t)_{t \in \mathbb{N}}$, every posterior in
`filteringPosteriorFlow π₀ K (fun t ↦ obsLikelihood (H t) (z t))` is a probability measure. -/
theorem isProbabilityMeasure_filteringPosteriorFlow {dX dZ : ℕ}
    (π₀ : Measure (EuclideanSpace ℝ (Fin dX))) [IsProbabilityMeasure π₀]
    (K : ℕ → Kernel (EuclideanSpace ℝ (Fin dX)) (EuclideanSpace ℝ (Fin dX)))
    [∀ t, IsMarkovKernel (K t)]
    {H : ℕ → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dZ)}
    (hH : ∀ t, Measurable (H t)) (z : ℕ → EuclideanSpace ℝ (Fin dZ)) (t : ℕ) :
    IsProbabilityMeasure
      (filteringPosteriorFlow π₀ K (fun s ↦ obsLikelihood (H s) (z s)) t) := by
  induction t with
  | zero =>
    rw [filteringPosteriorFlow_zero]
    infer_instance
  | succ s ih =>
    rw [filteringPosteriorFlow_succ]
    exact isProbabilityMeasure_assimilationStep (K s)
      (isBoundedMeasurable_obsLikelihood (hH s) (z s)) (obsLikelihood_pos (H s) (z s)) _

/-- Bridge between Bayesian posterior assimilation and Del Moral's predictive Feynman–Kac step:
evolving `assimilationStep K₁ g π` forward under `forecastPrior K₂` equals applying
`ProbabilityTheory.feynmanKacStep K₂ g` to `forecastPrior K₁ π`. -/
theorem forecastPrior_assimilationStep_eq_feynmanKacStep {E : Type*} [MeasurableSpace E]
    (K₂ K₁ : Kernel E E) (g : E → ℝ) (π : Measure E) :
    forecastPrior K₂ (assimilationStep K₁ g π) =
      feynmanKacStep K₂ g (forecastPrior K₁ π) := by
  rw [forecastPrior_apply, assimilationStep_apply, forecastPrior_apply, feynmanKacStep_def]

/-- Equivariance of `ProbabilityTheory.boltzmannGibbs` under any measurable equivalence
$S : E \simeq^m E$: pushing forward $\Psi_{g \circ S}(p)$ along $S$ equals tilting $p \circ S^{-1}$
by $g$. -/
theorem map_measurableEquiv_boltzmannGibbs {E : Type*} [MeasurableSpace E] (S : E ≃ᵐ E)
    (g : E → ℝ) (p : Measure E) :
    (boltzmannGibbs (g ∘ S) p).map S = boltzmannGibbs g (p.map S) := by
  have heval : measureEval p (g ∘ S) = measureEval (p.map S) g := by
    rw [measureEval_apply, measureEval_apply, integral_map_equiv S g]
    rfl
  by_cases hpos : 0 < measureEval (p.map S) g
  · have hpos' : 0 < measureEval p (g ∘ S) := heval.symm ▸ hpos
    rw [boltzmannGibbs_of_pos hpos', boltzmannGibbs_of_pos hpos, heval]
    ext B hB
    rw [Measure.map_apply S.measurable hB, smul_apply, smul_apply,
      withDensity_apply _ (hB.preimage S.measurable), withDensity_apply _ hB,
      smul_eq_mul, smul_eq_mul]
    congr 1
    rw [← lintegral_indicator (hB.preimage S.measurable), ← lintegral_indicator hB,
      lintegral_map_equiv _ S]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : S x ∈ B
    · have hx' : x ∈ S ⁻¹' B := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, Function.comp_apply]
    · have hx' : x ∉ S ⁻¹' B := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  · have hle : measureEval (p.map S) g ≤ 0 := not_lt.mp hpos
    have hle' : measureEval p (g ∘ S) ≤ 0 := heval.symm ▸ hle
    rw [boltzmannGibbs_of_nonpos hle', boltzmannGibbs_of_nonpos hle, Measure.map_zero]

/-- Equivariance of `ProbabilityTheory.temperedPosterior` under any measurable equivalence
$S : E \simeq^m E$. -/
theorem map_measurableEquiv_temperedPosterior {E : Type*} [MeasurableSpace E] (S : E ≃ᵐ E)
    (g : E → ℝ) (φ : ℝ) (p : Measure E) :
    (temperedPosterior (g ∘ S) φ p).map S = temperedPosterior g φ (p.map S) := by
  rw [temperedPosterior_apply, temperedPosterior_apply]
  exact map_measurableEquiv_boltzmannGibbs S (fun x ↦ (g x) ^ φ) p

end FilteringRecursion

/-! ### Weighted empirical particle measures and model pushforward -/

section ParticleApproximation

/-- Weighted empirical particle measure $\pi^N = \sum_{\ell \in \mathrm{Fin}\,N} w^\ell
\delta_{x^\ell}$ with real weights $w : \mathrm{Fin}\,N \to \mathbb{R}$ (mapped via
`ENNReal.ofReal`) and particle positions $x : \mathrm{Fin}\,N \to E$. -/
noncomputable def particleMeasure {N : ℕ} {E : Type*} [MeasurableSpace E] (w : Fin N → ℝ)
    (x : Fin N → E) : Measure E :=
  ∑ ℓ : Fin N, ENNReal.ofReal (w ℓ) • Measure.dirac (x ℓ)

/-- Definitional unfolding of `ProbabilityTheory.particleMeasure`. -/
lemma particleMeasure_def {N : ℕ} {E : Type*} [MeasurableSpace E] (w : Fin N → ℝ)
    (x : Fin N → E) :
    particleMeasure w x = ∑ ℓ : Fin N, ENNReal.ofReal (w ℓ) • Measure.dirac (x ℓ) := rfl

@[simp, grind =]
lemma particleMeasure_apply {N : ℕ} {E : Type*} [MeasurableSpace E] (w : Fin N → ℝ)
    (x : Fin N → E) {A : Set E} (hA : MeasurableSet A) :
    particleMeasure w x A = ∑ ℓ : Fin N, ENNReal.ofReal (w ℓ) * A.indicator 1 (x ℓ) := by
  rw [particleMeasure_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]

/-- Equal-weight empirical particle measure
$p^N = \frac{1}{N} \sum_{\ell \in \mathrm{Fin}\,N} \delta_{x^\ell}$ associated to an ensemble
$x : \mathrm{Fin}\,N \to E$. -/
noncomputable def uniformParticleMeasure {N : ℕ} {E : Type*} [MeasurableSpace E]
    (x : Fin N → E) : Measure E :=
  particleMeasure (fun _ ↦ (N : ℝ)⁻¹) x

/-- Definitional unfolding of `ProbabilityTheory.uniformParticleMeasure`. -/
lemma uniformParticleMeasure_def {N : ℕ} {E : Type*} [MeasurableSpace E] (x : Fin N → E) :
    uniformParticleMeasure x = particleMeasure (fun _ ↦ (N : ℝ)⁻¹) x := rfl

@[simp, grind =]
lemma uniformParticleMeasure_apply {N : ℕ} {E : Type*} [MeasurableSpace E] (x : Fin N → E)
    {A : Set E} (hA : MeasurableSet A) :
    uniformParticleMeasure x A =
      ∑ ℓ : Fin N, ENNReal.ofReal ((N : ℝ)⁻¹) * A.indicator 1 (x ℓ) :=
  particleMeasure_apply _ x hA

/-- Pairing a nonnegative-weighted particle measure `particleMeasure w x` with a measurable
observable $h : E \to \mathbb{R}$ evaluates to the weighted finite sum
$\sum_{\ell \in \mathrm{Fin}\,N} w^\ell h(x^\ell)$. -/
theorem measureEval_particleMeasure {N : ℕ} {E : Type*} [MeasurableSpace E] {w : Fin N → ℝ}
    (hw : ∀ ℓ, 0 ≤ w ℓ) (x : Fin N → E) {h : E → ℝ} (hh : Measurable h) :
    measureEval (particleMeasure w x) h = ∑ ℓ : Fin N, w ℓ * h (x ℓ) := by
  have hint : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)),
      Integrable h (ENNReal.ofReal (w ℓ) • Measure.dirac (x ℓ)) := fun ℓ _ ↦ by
    have hdir : Integrable h (Measure.dirac (x ℓ)) :=
      (integrable_const (h (x ℓ))).congr (ae_eq_dirac' hh).symm
    exact hdir.smul_measure ENNReal.ofReal_ne_top
  rw [particleMeasure_def, measureEval_finset_sum Finset.univ _ hint]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [measureEval_smul, ENNReal.toReal_ofReal (hw ℓ), measureEval_dirac hh (x ℓ)]

/-- When the weight vector $w : \mathrm{Fin}\,N \to \mathbb{R}$ forms a probability distribution
(`ProbabilityTheory.IsProbDist w`), `particleMeasure w x` is a probability measure on $E$. -/
theorem isProbabilityMeasure_particleMeasure {N : ℕ} {E : Type*} [MeasurableSpace E]
    {w : Fin N → ℝ} (hw : IsProbDist w) (x : Fin N → E) :
    IsProbabilityMeasure (particleMeasure w x) := by
  constructor
  rw [particleMeasure_apply w x MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact hw.sum_ofReal

/-- For any positive ensemble size $N > 0$, `uniformParticleMeasure x` is a probability measure
on $E$. -/
theorem isProbabilityMeasure_uniformParticleMeasure {N : ℕ} {E : Type*} [MeasurableSpace E]
    (hN : 0 < N) (x : Fin N → E) :
    IsProbabilityMeasure (uniformParticleMeasure x) := by
  rw [uniformParticleMeasure_def]
  refine isProbabilityMeasure_particleMeasure (isProbDist_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩) x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Pushforward of `ProbabilityTheory.particleMeasure` along a measurable model evolution map
$M : E \to F$ transports each particle position $x^\ell$ to $M(x^\ell)$ while preserving weights:
$(\sum_\ell w^\ell \delta_{x^\ell}) \circ M^{-1} = \sum_\ell w^\ell \delta_{M(x^\ell)}$. -/
theorem map_particleMeasure {N : ℕ} {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (w : Fin N → ℝ) (x : Fin N → E) {M : E → F} (hM : Measurable M) :
    (particleMeasure w x).map M = particleMeasure w (M ∘ x) := by
  ext A hA
  rw [Measure.map_apply hM hA, particleMeasure_apply w x (hA.preimage hM),
    particleMeasure_apply w (M ∘ x) hA]
  rfl

/-- Applying `ProbabilityTheory.boltzmannGibbs` with a measurable likelihood $g : E \to \mathbb{R}$
that is strictly positive on an $N$-particle ensemble ($N > 0$) transforms the equal-weight prior
`uniformParticleMeasure x` into `particleMeasure (normalizeWeights (fun ℓ ↦ g (x ℓ))) x`. -/
theorem boltzmannGibbs_uniformParticleMeasure {N : ℕ} {E : Type*} [MeasurableSpace E]
    (hN : 0 < N) {g : E → ℝ} (hg_meas : Measurable g) {x : Fin N → E}
    (hg_pos : ∀ ℓ, 0 < g (x ℓ)) :
    boltzmannGibbs g (uniformParticleMeasure x) =
      particleMeasure (normalizeWeights (fun ℓ ↦ g (x ℓ))) x := by
  let S : ℝ := ∑ k : Fin N, g (x k)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ hg_pos k) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have heval : measureEval (uniformParticleMeasure x) g = (N : ℝ)⁻¹ * S := by
    rw [uniformParticleMeasure_def, measureEval_particleMeasure (fun _ ↦ by positivity) x hg_meas,
      ← Finset.mul_sum]
  have hZ_pos : 0 < measureEval (uniformParticleMeasure x) g := by
    rw [heval]
    exact mul_pos (inv_pos.mpr hN_pos) hS_pos
  rw [boltzmannGibbs_of_pos hZ_pos, heval]
  ext A hA
  rw [smul_apply, withDensity_apply _ hA, particleMeasure_apply _ x hA, smul_eq_mul]
  have hf_meas : Measurable (A.indicator fun y ↦ ENNReal.ofReal (g y)) :=
    hg_meas.ennreal_ofReal.indicator hA
  rw [← lintegral_indicator hA, uniformParticleMeasure_def, particleMeasure_def,
    lintegral_finsetSum_measure, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf_meas, smul_eq_mul, ← mul_assoc]
  have hind : A.indicator (fun y ↦ ENNReal.ofReal (g y)) (x ℓ) =
      ENNReal.ofReal (g (x ℓ)) * A.indicator 1 (x ℓ) := by
    by_cases hx : x ℓ ∈ A
    · simp only [hx, Set.indicator_of_mem, Pi.one_apply, mul_one]
    · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
  rw [hind, ← mul_assoc]
  congr 1
  have hnorm : normalizeWeights (fun k ↦ g (x k)) ℓ =
      ((N : ℝ)⁻¹ * S)⁻¹ * (N : ℝ)⁻¹ * g (x ℓ) := by
    rw [normalizeWeights_apply]
    change g (x ℓ) / S = ((N : ℝ)⁻¹ * S)⁻¹ * (N : ℝ)⁻¹ * g (x ℓ)
    field_simp [hN_pos.ne', hS_pos.ne']
  rw [← ENNReal.ofReal_inv_of_pos (mul_pos (inv_pos.mpr hN_pos) hS_pos),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← hnorm]

end ParticleApproximation

/-! ### Ensemble Mean, Spread (ES), and RMSE Diagnostics -/

section EnsembleDiagnostics

/-- Empirical Euclidean ensemble mean vector
$\bar{x} = \frac{1}{N} \sum_{\ell \in \mathrm{Fin}\,N} x^\ell \in \mathbb{R}^d$. -/
noncomputable def ensembleMeanVec {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ ℓ : Fin N, x ℓ

/-- Definitional unfolding of `ProbabilityTheory.ensembleMeanVec`. -/
lemma ensembleMeanVec_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ensembleMeanVec x = (N : ℝ)⁻¹ • ∑ ℓ : Fin N, x ℓ := rfl

/-- Euclidean ensemble root mean square error $\mathrm{RMSE}(x, x^{\mathrm{truth}}) =
\|\bar{x} - x^{\mathrm{truth}}\|$ measuring the $L^2$ norm of the ensemble-mean error relative
to a reference state $x^{\mathrm{truth}} \in \mathbb{R}^d$. -/
noncomputable def ensembleRMSE {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (truth : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖ensembleMeanVec x - truth‖

/-- Definitional unfolding of `ProbabilityTheory.ensembleRMSE`. -/
lemma ensembleRMSE_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ensembleRMSE x = fun truth ↦ ‖ensembleMeanVec x - truth‖ := rfl

@[simp, grind =]
lemma ensembleRMSE_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (truth : EuclideanSpace ℝ (Fin d)) :
    ensembleRMSE x truth = ‖ensembleMeanVec x - truth‖ := rfl

/-- Euclidean ensemble spread
$\mathrm{ES}(x) = \sqrt{\frac{1}{N} \sum_{\ell \in \mathrm{Fin}\,N} \|x^\ell - \bar{x}\|^2}$
measuring the empirical root-mean-square dispersion around `ensembleMeanVec x`. -/
noncomputable def ensembleSpread {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ ℓ : Fin N, ‖x ℓ - ensembleMeanVec x‖ ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.ensembleSpread`. -/
lemma ensembleSpread_def {N d : ℕ} :
    (ensembleSpread : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun x ↦ Real.sqrt ((N : ℝ)⁻¹ * ∑ ℓ : Fin N, ‖x ℓ - ensembleMeanVec x‖ ^ 2) := rfl

@[simp, grind =]
lemma ensembleSpread_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ensembleSpread x = Real.sqrt ((N : ℝ)⁻¹ * ∑ ℓ : Fin N, ‖x ℓ - ensembleMeanVec x‖ ^ 2) := rfl

/-- Coordinatewise bridge between `ProbabilityTheory.ensembleMeanVec` on
`EuclideanSpace ℝ (Fin d)` and `ProbabilityTheory.ensembleMean` from
`PaperLib.Probability.Filtering.EnsembleFilter`. -/
@[simp, grind =]
theorem ensembleMeanVec_apply_eq_ensembleMean {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ensembleMeanVec x i = ensembleMean (fun ℓ j ↦ x ℓ j) i := by
  rw [ensembleMeanVec_def, ensembleMean_apply]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]

/-- Nonnegativity of `ProbabilityTheory.ensembleRMSE`. -/
theorem ensembleRMSE_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (truth : EuclideanSpace ℝ (Fin d)) : 0 ≤ ensembleRMSE x truth :=
  norm_nonneg _

/-- Nonnegativity of `ProbabilityTheory.ensembleSpread`. -/
theorem ensembleSpread_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ensembleSpread x :=
  Real.sqrt_nonneg _

/-- Orthogonal decomposition of the mean squared particle error around a reference state for
any nonempty ensemble ($N > 0$):
$\frac{1}{N} \sum_{\ell=1}^N \|x^\ell - x^{\mathrm{truth}}\|^2 =
\mathrm{RMSE}(x, x^{\mathrm{truth}})^2 + \mathrm{ES}(x)^2$. -/
theorem mean_sq_dist_eq_ensembleRMSE_sq_add_ensembleSpread_sq {N d : ℕ} (hN : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (truth : EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ * ∑ ℓ : Fin N, ‖x ℓ - truth‖ ^ 2 =
      ensembleRMSE x truth ^ 2 + ensembleSpread x ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let μ := ensembleMeanVec x
  have hcenter : ∑ ℓ : Fin N, (x ℓ - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, show (N : ℝ) • μ = ∑ ℓ : Fin N, x ℓ by
        dsimp only [μ]
        rw [ensembleMeanVec_def, smul_inv_smul₀ hN_ne], sub_self]
  have hexpand : ∀ ℓ : Fin N, ‖x ℓ - truth‖ ^ 2 =
      ‖x ℓ - μ‖ ^ 2 + 2 * ⟪x ℓ - μ, μ - truth⟫ + ‖μ - truth‖ ^ 2 := fun ℓ ↦ by
    rw [show x ℓ - truth = (x ℓ - μ) + (μ - truth) by abel, norm_add_sq_real]
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hcenter,
    inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ensembleRMSE_apply, ensembleSpread_apply,
    Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  dsimp only [μ]
  field_simp [hN_ne]
  ring

end EnsembleDiagnostics

/-! ### Intended-domain 50-particle $\mathbb{R}^3$ non-vacuity verification -/

section NonVacuity

/-- Concrete non-vacuity instantiation on the 50-particle three-dimensional Euclidean state space
(`N = 50`, `EuclideanSpace ℝ (Fin 3)`) with the nonlinear quadratic observation operator
$\mathscr{H}(x_0, x_1, x_2) = (x_0^2, x_1^2, x_2^2)$ and state-dependent transition kernel:
verifies probability-measure preservation along the filtering recursion, exact Bayesian particle
reweighting with non-uniform normalized importance weights and Effective Sample Size bounds,
strictly positive ensemble spread, and the mean-squared error orthogonal decomposition. -/
theorem nonvacuous_filtering_and_particle_update_fin50_fin3 :
    ∃ (x₀ : Fin 50 → EuclideanSpace ℝ (Fin 3))
      (K : ℕ → Kernel (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (_ : ∀ t, IsMarkovKernel (K t))
      (H : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (z : ℕ → EuclideanSpace ℝ (Fin 3))
      (truth : EuclideanSpace ℝ (Fin 3)),
      (∀ t, Measurable (H t)) ∧
      IsProbabilityMeasure (uniformParticleMeasure x₀) ∧
      (∀ t, IsProbabilityMeasure
        (filteringPosteriorFlow (uniformParticleMeasure x₀) K
          (fun s ↦ obsLikelihood (H s) (z s)) t)) ∧
      boltzmannGibbs (obsLikelihood (H 0) (z 0)) (uniformParticleMeasure x₀) =
        particleMeasure (normalizeWeights (fun ℓ ↦ obsLikelihood (H 0) (z 0) (x₀ ℓ))) x₀ ∧
      IsProbDist (normalizeWeights (fun ℓ ↦ obsLikelihood (H 0) (z 0) (x₀ ℓ))) ∧
      1 ≤ effectiveSampleSize (normalizeWeights (fun ℓ ↦ obsLikelihood (H 0) (z 0) (x₀ ℓ))) ∧
      effectiveSampleSize (normalizeWeights (fun ℓ ↦ obsLikelihood (H 0) (z 0) (x₀ ℓ))) ≤ 50 ∧
      normalizeWeights (fun ℓ ↦ obsLikelihood (H 0) (z 0) (x₀ ℓ)) ⟨0, by omega⟩ ≠
        normalizeWeights (fun ℓ ↦ obsLikelihood (H 0) (z 0) (x₀ ℓ)) ⟨1, by omega⟩ ∧
      0 < ensembleSpread x₀ ∧
      (50 : ℝ)⁻¹ * ∑ ℓ : Fin 50, ‖x₀ ℓ - truth‖ ^ 2 =
        ensembleRMSE x₀ truth ^ 2 + ensembleSpread x₀ ^ 2 := by
  let x₀ : Fin 50 → EuclideanSpace ℝ (Fin 3) :=
    fun ℓ ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ (ℓ.1 : ℝ))
  let hshift : Measurable (fun u : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) • u) :=
    (continuous_const_smul (1 / 2 : ℝ)).measurable
  let K : ℕ → Kernel (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    fun _ ↦ Kernel.deterministic (fun u ↦ (1 / 2 : ℝ) • u) hshift
  let H₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ (u i) ^ 2)
  have hH₀_meas : Measurable H₀ :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ((EuclideanSpace.proj i).continuous.pow 2).measurable)
  let H : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ H₀
  let z : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let truth : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
  have hM : ∀ t, IsMarkovKernel (K t) := fun _ ↦ inferInstance
  have hH : ∀ t, Measurable (H t) := fun _ ↦ hH₀_meas
  have hN50 : 0 < 50 := by omega
  have hπ₀ : IsProbabilityMeasure (uniformParticleMeasure x₀) :=
    isProbabilityMeasure_uniformParticleMeasure hN50 x₀
  let wHat : Fin 50 → ℝ := fun ℓ ↦ obsLikelihood (H 0) (z 0) (x₀ ℓ)
  have hw_pos : ∀ ℓ : Fin 50, 0 < wHat ℓ := fun ℓ ↦ obsLikelihood_pos (H 0) (z 0) (x₀ ℓ)
  have hw_nonneg : ∀ ℓ : Fin 50, 0 ≤ wHat ℓ := fun ℓ ↦ (hw_pos ℓ).le
  have hw_ex : ∃ ℓ : Fin 50, 0 < wHat ℓ := ⟨⟨0, hN50⟩, hw_pos ⟨0, hN50⟩⟩
  refine ⟨x₀, K, hM, H, z, truth, hH, hπ₀,
    isProbabilityMeasure_filteringPosteriorFlow (uniformParticleMeasure x₀) K hH z,
    boltzmannGibbs_uniformParticleMeasure hN50 (measurable_obsLikelihood (hH 0) (z 0)) hw_pos,
    isProbDist_normalizeWeights hw_nonneg hw_ex,
    one_le_effectiveSampleSize_normalizeWeights hw_nonneg hw_ex,
    by
      have hcard := effectiveSampleSize_normalizeWeights_le_card hw_nonneg hw_ex
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using hcard,
    ?_, ?_, mean_sq_dist_eq_ensembleRMSE_sq_add_ensembleSpread_sq hN50 x₀ truth⟩
  · have hsum_pos : 0 < ∑ l : Fin 50, wHat l :=
      Finset.sum_pos (fun l _ ↦ hw_pos l) ⟨⟨0, hN50⟩, Finset.mem_univ _⟩
    rw [normalizeWeights_apply, normalizeWeights_apply, ne_eq,
      div_eq_div_iff hsum_pos.ne' hsum_pos.ne', mul_eq_mul_right_iff]
    push Not
    refine ⟨?_, hsum_pos.ne'⟩
    dsimp only [wHat, H, H₀, z, x₀]
    rw [obsLikelihood_apply, obsLikelihood_apply, stdGaussianObsDensity_apply,
      stdGaussianObsDensity_apply, ne_eq, mul_eq_mul_left_iff]
    push Not
    refine ⟨?_, (Real.rpow_pos_of_pos (by positivity) _).ne'⟩
    rw [ne_eq, Real.exp_eq_exp]
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 3)) - H₀ (x₀ ⟨0, by omega⟩)‖ ^ 2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [H₀, x₀, Fin.sum_univ_three]
    have h1 : ‖(0 : EuclideanSpace ℝ (Fin 3)) - H₀ (x₀ ⟨1, by omega⟩)‖ ^ 2 = 3 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [H₀, x₀, Fin.sum_univ_three]
    change -(1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 3)) - H₀ (x₀ ⟨0, by omega⟩)‖ ^ 2 ≠
      -(1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 3)) - H₀ (x₀ ⟨1, by omega⟩)‖ ^ 2
    rw [h0, h1]
    norm_num
  · rw [ensembleSpread_apply, Real.sqrt_pos]
    refine mul_pos (by norm_num) ?_
    have hne : x₀ ⟨0, by omega⟩ - ensembleMeanVec x₀ ≠ 0 ∨
        x₀ ⟨1, by omega⟩ - ensembleMeanVec x₀ ≠ 0 := by
      by_contra! hboth
      have heq : x₀ ⟨0, by omega⟩ = x₀ ⟨1, by omega⟩ := by
        rw [sub_eq_zero.mp hboth.1, sub_eq_zero.mp hboth.2]
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
      norm_num [x₀] at hcoord
    rcases hne with h0 | h1
    · exact Finset.sum_pos' (fun ℓ _ ↦ sq_nonneg _)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)⟩
    · exact Finset.sum_pos' (fun ℓ _ ↦ sq_nonneg _)
        ⟨⟨1, by omega⟩, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1)⟩

end NonVacuity

end Papers.arxiv_2112_15216
