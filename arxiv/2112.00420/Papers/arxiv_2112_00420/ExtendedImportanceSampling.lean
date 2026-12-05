module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian He, Shifeng Huo, and Tianhui Yang,
   "An adaptive mixture-population Monte Carlo method for likelihood-free inference",
   arXiv:2112.00420 (v1), https://arxiv.org/abs/2112.00420v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00420.LikelihoodFreePosterior
public import Papers.arxiv_2112_00420.MixtureEM

import Mathlib.Probability.StrongLaw

/-!
# Self-Normalized Importance Sampling, Extended Likelihood-Free Formulation, and MPMC-IL

Formalization of Section 3 (lines 347–360) and Section 3.1 (lines 375–446) of Zhijian He,
Shifeng Huo, and Tianhui Yang, *"An adaptive mixture-population Monte Carlo method for
likelihood-free inference"* (`arXiv:2112.00420v1`), covering:

1. **Standard self-normalized importance sampling**: `Papers.arxiv_2112_00420.importanceWeight`,
   population IS ratio identities, simplex and scale-invariance properties of
   `normalizedISWeight`, `selfNormalizedISEstimator`, and
   `Papers.arxiv_2112_00420.estimatedCrossEntropyObjective`.
2. **Extended-space intractable-likelihood formulation**: the augmented posterior density
   `Papers.arxiv_2112_00420.extendedPosteriorDensity` on $\Theta \times \mathcal{X}$ admitting the
   Bayesian posterior as its $\Theta$-marginal, `Papers.arxiv_2112_00420.extendedProposalDensity`,
   `Papers.arxiv_2112_00420.extendedLikelihoodRatio`, and the extended population IS ratio identity.
3. **Extended estimator, Algorithm 1, and strong law consistency**:
   `extendedNormalizedWeight`, `extendedRatioEstimator`,
   `Papers.arxiv_2112_00420.GaussianMixtureProposal` (instantiated by
   `Papers.arxiv_2112_00420.stdGaussianMixtureProposal`), the MPMC-IL update
   `mpmcilStep` (with simplex preservation, covariance symmetry/PSD, and M-step
   optimality via `MixtureEM`), and almost sure convergence via
   `ProbabilityTheory.strong_law_ae_real`.
4. **Subscript analysis for Eq. (22)**: counterexample
   `Papers.arxiv_2112_00420.counterexample_line394_literal_weights` on positive Gaussian/rational
   densities showing that the literal subscripts on line 394 violate unit normalization and
   disagree with the ratio estimator Eq. (21).

## Main declarations

- `importanceWeight`, `integral_importanceWeight_mul_eq`,
  `Papers.arxiv_2112_00420.integral_bayesPosterior_eq_importance_ratio`,
  `normalizedISWeight`, `isProbDist_normalizedISWeight`,
  `normalizedISWeight_const_mul`, `selfNormalizedISEstimator`,
  `Papers.arxiv_2112_00420.selfNormalizedISEstimator_eq_ratio`,
  `Papers.arxiv_2112_00420.estimatedCrossEntropyObjective`
- `extendedPosteriorDensity`, `extendedPosteriorDensity_nonneg`,
  `Papers.arxiv_2112_00420.integral_extendedPosteriorDensity_snd`,
  `Papers.arxiv_2112_00420.integral_extendedPosteriorDensity_eq_one`,
  `Papers.arxiv_2112_00420.integral_extendedPosteriorDensity_fst_eq`,
  `extendedProposalDensity`, `extendedProposalDensity_nonneg`,
  `Papers.arxiv_2112_00420.integral_extendedProposalDensity_eq_one`,
  `Papers.arxiv_2112_00420.extendedLikelihoodRatio`,
  `Papers.arxiv_2112_00420.extendedLikelihoodRatio_mul_extendedProposal`,
  `Papers.arxiv_2112_00420.extendedPosterior_div_extendedProposal_eq`,
  `Papers.arxiv_2112_00420.integral_bayesPosterior_eq_extended_importance_ratio`
- `Papers.arxiv_2112_00420.extendedNormalizedWeight`,
  `Papers.arxiv_2112_00420.extendedNormalizedWeight_mixture_eq`,
  `Papers.arxiv_2112_00420.isProbDist_extendedNormalizedWeight`,
  `Papers.arxiv_2112_00420.extendedRatioEstimator`,
  `Papers.arxiv_2112_00420.extendedRatioEstimator_eq_ratio`,
  `GaussianMixtureProposal`, `stdGaussianMixtureProposal`,
  `Papers.arxiv_2112_00420.GaussianMixtureProposal.density`, `Papers.arxiv_2112_00420.mpmcilStep`,
  `isProbDist_mpmcilStep_weights`, `mpmcilStep_weights_pos`,
  `isSymm_mpmcilStep_cov`, `posSemidef_mpmcilStep_cov`,
  `Papers.arxiv_2112_00420.mpmcilStep_component_maximizes_sampleMStep`,
  `Papers.arxiv_2112_00420.tendsto_ae_extendedRatioEstimator`,
  `Papers.arxiv_2112_00420.tendsto_ae_mpmcilWeightUpdate`
- `literalWeightLine394First`, `literalWeightLine394Second`,
  `Papers.arxiv_2112_00420.counterexample_line394_literal_weights`

## Source correspondence

`MPMC-IL-arXiv.tex`, Section 3 (`\label{sec:main}`,
lines 347–360) and Section 3.1 (lines 375–446), `arXiv:2112.00420v1`:
- Self-normalized IS and `\label{eq:alphaIS2}`–`\label{eq:objective}` (lines 347–360):
  `importanceWeight`, `integral_importanceWeight_mul_eq`,
  `integral_bayesPosterior_eq_importance_ratio`, `normalizedISWeight`,
  `isProbDist_normalizedISWeight`, `normalizedISWeight_const_mul`, `selfNormalizedISEstimator`,
  `selfNormalizedISEstimator_eq_ratio`, `estimatedCrossEntropyObjective`.
- Extended formulation (lines 376–387): `extendedPosteriorDensity`,
  `integral_extendedPosteriorDensity_snd`, `integral_extendedPosteriorDensity_eq_one`,
  `integral_extendedPosteriorDensity_fst_eq`, `extendedProposalDensity`,
  `integral_extendedProposalDensity_eq_one`, `extendedLikelihoodRatio`,
  `extendedLikelihoodRatio_mul_extendedProposal`, `extendedPosterior_div_extendedProposal_eq`,
  `integral_bayesPosterior_eq_extended_importance_ratio`.
- Extended ratio estimator `\label{eq:ratio}` and `\label{eq:newwei}` (lines 388–397):
  `extendedNormalizedWeight`, `extendedNormalizedWeight_mixture_eq`,
  `isProbDist_extendedNormalizedWeight`, `extendedRatioEstimator`,
  `extendedRatioEstimator_eq_ratio`, `tendsto_ae_extendedRatioEstimator`,
  `tendsto_ae_mpmcilWeightUpdate`.
- Algorithm `\label{alg:1}` (lines 406–446): `GaussianMixtureProposal`,
  `stdGaussianMixtureProposal`, `GaussianMixtureProposal.density`, `mpmcilStep`,
  `isProbDist_mpmcilStep_weights`, `mpmcilStep_weights_pos`, `isSymm_mpmcilStep_cov`,
  `posSemidef_mpmcilStep_cov`, `mpmcilStep_component_maximizes_sampleMStep`.

## Formalization Notes

- Eq. (22) (line 394 of `MPMC-IL-arXiv.tex`): in the first line of the display,
  the denominator prints $X_{i,t}$ in place of $X_{n,t}$ inside $w(\theta_{n,t}, \cdot)$; in the
  second line, the denominator prints $\theta_{i,t}$ in place of $\theta_{n,t}$ inside
  $\Psi(X_{n,t}; y_{\mathrm{obs}}, \cdot)$. Both literal forms are formalized as
  `Papers.arxiv_2112_00420.literalWeightLine394First` and
  `Papers.arxiv_2112_00420.literalWeightLine394Second`, and
  `counterexample_line394_literal_weights` demonstrates that neither sums to $1$
  or reproduces Eq. (21) on a regular positive-density model. Algorithm 1 (Lines 5 and 7,
  lines 426 and 431) and `extendedNormalizedWeight_mixture_eq` use the consistent
  $(n, n)$ sample index pair $(\theta_{n,t}, X_{n,t})$.
-/

@[expose] public section

namespace Papers.arxiv_2112_00420

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Real Topology BigOperators

/-! ### 1. Standard Self-Normalized Importance Sampling -/

section StandardIS

variable {Θ : Type*}

/-- Unnormalized importance weight $w(\theta) = \pi_u(\theta) / q(\theta)$ for an unnormalized
target density $\pi_u$ and proposal density $q$. -/
noncomputable def importanceWeight (πu q : Θ → ℝ) (θ : Θ) : ℝ := πu θ / q θ

/-- Definitional unfolding of `ProbabilityTheory.importanceWeight`. -/
theorem importanceWeight_def (πu q : Θ → ℝ) : importanceWeight πu q = fun θ ↦ πu θ / q θ := rfl

@[simp, grind =]
theorem importanceWeight_apply (πu q : Θ → ℝ) (θ : Θ) : importanceWeight πu q θ = πu θ / q θ := rfl

/-- Nonnegativity of `ProbabilityTheory.importanceWeight` when $\pi_u$ and $q$ are nonnegative. -/
theorem importanceWeight_nonneg {πu q : Θ → ℝ} (hπ : ∀ θ, 0 ≤ πu θ) (hq : ∀ θ, 0 ≤ q θ) (θ : Θ) :
    0 ≤ importanceWeight πu q θ := div_nonneg (hπ θ) (hq θ)

/-- Population importance sampling identity: $\int_\Theta w(\theta) q(\theta)\, \mathrm{d}\nu =
\int_\Theta \pi_u(\theta)\, \mathrm{d}\nu$ whenever $\pi_u(\theta) = 0$ or $q(\theta) \ne 0$. -/
theorem integral_importanceWeight_mul_eq [MeasurableSpace Θ] {ν : Measure Θ} (πu q : Θ → ℝ)
    (hsupp : ∀ θ, πu θ = 0 ∨ q θ ≠ 0) :
    ∫ θ, importanceWeight πu q θ * q θ ∂ν = ∫ θ, πu θ ∂ν := by
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [importanceWeight_apply]
  rcases hsupp θ with h0 | hq0
  · simp [h0]
  · exact div_mul_cancel₀ _ hq0

/-- Population self-normalized importance sampling identity for Bayesian posterior expectations:
$\mathbb{E}_\pi[\varphi(\theta)] = \mathbb{E}_q[w(\theta)\varphi(\theta)] /
\mathbb{E}_q[w(\theta)]$. -/
theorem integral_bayesPosterior_eq_importance_ratio [MeasurableSpace Θ] {ν : Measure Θ}
    {prior lik q φ : Θ → ℝ} (hq : ∀ θ, 0 < q θ)
    (hint_num : Integrable (fun θ ↦ φ θ * (prior θ * lik θ)) ν)
    (hev : 0 < marginalEvidence ν prior lik) :
    ∫ θ, φ θ * bayesPosteriorDensity ν prior lik θ ∂ν =
      (∫ θ, importanceWeight (fun θ' ↦ prior θ' * lik θ') q θ * φ θ * q θ ∂ν) /
        ∫ θ, importanceWeight (fun θ' ↦ prior θ' * lik θ') q θ * q θ ∂ν := by
  have hden : ∫ θ, importanceWeight (fun θ' ↦ prior θ' * lik θ') q θ * q θ ∂ν =
      marginalEvidence ν prior lik := by
    rw [integral_importanceWeight_mul_eq _ q (fun θ ↦ Or.inr (hq θ).ne'), marginalEvidence_def]
  have hnum : ∫ θ, importanceWeight (fun θ' ↦ prior θ' * lik θ') q θ * φ θ * q θ ∂ν =
      ∫ θ, φ θ * (prior θ * lik θ) ∂ν :=
    integral_congr_ae (ae_of_all _ fun θ ↦ by
      dsimp only
      rw [importanceWeight_apply, mul_assoc, mul_comm (φ θ) (q θ), ← mul_assoc,
        div_mul_cancel₀ _ (hq θ).ne', mul_comm])
  have heq_lhs : (fun θ ↦ φ θ * bayesPosteriorDensity ν prior lik θ) =
      fun θ ↦ (ContinuousLinearMap.mul ℝ ℝ (marginalEvidence ν prior lik)⁻¹)
        (φ θ * (prior θ * lik θ)) := funext fun θ ↦ by
    rw [bayesPosteriorDensity_apply, ContinuousLinearMap.mul_apply']; ring
  rw [hden, hnum, heq_lhs, ContinuousLinearMap.integral_comp_comm _ hint_num,
    ContinuousLinearMap.mul_apply', eq_div_iff hev.ne', mul_comm (marginalEvidence ν prior lik)⁻¹,
    mul_assoc, inv_mul_cancel₀ hev.ne', mul_one]

/-- Normalized importance weight $w_{i,t} = w(\theta_{i,t}) / \sum_{n=1}^N w(\theta_{n,t})$ for
an $N$-sample vector. -/
noncomputable def normalizedISWeight {N : ℕ} (πu q : Θ → ℝ) (θSample : Fin N → Θ) (i : Fin N) :
    ℝ :=
  importanceWeight πu q (θSample i) / ∑ n : Fin N, importanceWeight πu q (θSample n)

/-- Definitional unfolding of `ProbabilityTheory.normalizedISWeight`. -/
theorem normalizedISWeight_def {N : ℕ} (πu q : Θ → ℝ) (θSample : Fin N → Θ) :
    normalizedISWeight πu q θSample = fun i ↦
      importanceWeight πu q (θSample i) / ∑ n : Fin N, importanceWeight πu q (θSample n) := rfl

@[simp, grind =]
theorem normalizedISWeight_apply {N : ℕ} (πu q : Θ → ℝ) (θSample : Fin N → Θ) (i : Fin N) :
    normalizedISWeight πu q θSample i =
      importanceWeight πu q (θSample i) / ∑ n : Fin N, importanceWeight πu q (θSample n) := rfl

/-- Nonnegativity of `ProbabilityTheory.normalizedISWeight` when all sample importance weights are
nonnegative. -/
theorem normalizedISWeight_nonneg {N : ℕ} {πu q : Θ → ℝ} {θSample : Fin N → Θ}
    (hw : ∀ i, 0 ≤ importanceWeight πu q (θSample i)) (i : Fin N) :
    0 ≤ normalizedISWeight πu q θSample i :=
  div_nonneg (hw i) (Finset.sum_nonneg fun n _ ↦ hw n)

/-- The normalized importance weights form a `ProbabilityTheory.IsProbDist` on `Fin N` when all
unnormalized weights are nonnegative and their sum is strictly positive. -/
theorem isProbDist_normalizedISWeight {N : ℕ} {πu q : Θ → ℝ} {θSample : Fin N → Θ}
    (hw_nn : ∀ i, 0 ≤ importanceWeight πu q (θSample i))
    (hw_pos : 0 < ∑ n : Fin N, importanceWeight πu q (θSample n)) :
    IsProbDist (normalizedISWeight πu q θSample) := by
  rw [isProbDist_iff]
  refine ⟨normalizedISWeight_nonneg hw_nn, ?_⟩
  simp_rw [normalizedISWeight_apply]
  rw [← Finset.sum_div, div_self hw_pos.ne']

/-- Positive scalar rescaling of the unnormalized target density $\pi_u$ leaves
`ProbabilityTheory.normalizedISWeight` invariant. -/
theorem normalizedISWeight_const_mul {N : ℕ} {πu q : Θ → ℝ} {θSample : Fin N → Θ}
    {c : ℝ} (hc : 0 < c) :
    normalizedISWeight (fun θ ↦ c * πu θ) q θSample = normalizedISWeight πu q θSample := by
  ext i
  simp only [normalizedISWeight_apply, importanceWeight_apply]
  simp_rw [mul_div_assoc c (πu _) (q _)]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

/-- Self-normalized importance sampling ratio estimator $\hat{I}_N(\varphi) =
\sum_{i=1}^N w_{i,t} \varphi(\theta_{i,t})$. -/
noncomputable def selfNormalizedISEstimator {N : ℕ} (πu q : Θ → ℝ) (φ : Θ → ℝ)
    (θSample : Fin N → Θ) : ℝ :=
  ∑ i : Fin N, normalizedISWeight πu q θSample i * φ (θSample i)

/-- Definitional unfolding of `ProbabilityTheory.selfNormalizedISEstimator`. -/
theorem selfNormalizedISEstimator_def {N : ℕ} (πu q : Θ → ℝ) (φ : Θ → ℝ) (θSample : Fin N → Θ) :
    selfNormalizedISEstimator πu q φ θSample =
      ∑ i : Fin N, normalizedISWeight πu q θSample i * φ (θSample i) := rfl

/-- Ratio representation of `ProbabilityTheory.selfNormalizedISEstimator`:
$\hat{I}_N(\varphi) = (\sum_{i=1}^N w(\theta_{i,t})\varphi(\theta_{i,t})) /
\sum_{i=1}^N w(\theta_{i,t})$. -/
theorem selfNormalizedISEstimator_eq_ratio {N : ℕ} (πu q φ : Θ → ℝ) (θSample : Fin N → Θ) :
    selfNormalizedISEstimator πu q φ θSample =
      (∑ i : Fin N, importanceWeight πu q (θSample i) * φ (θSample i)) /
        ∑ i : Fin N, importanceWeight πu q (θSample i) := by
  simp only [selfNormalizedISEstimator_def, normalizedISWeight_apply, div_mul_eq_mul_div,
    Finset.sum_div]

/-- Self-normalized IS estimate of the cross-entropy objective
$\hat{L}(\hat\alpha^t, \hat\eta^t) = \sum_{i=1}^N w_{i,t} \log(\sum_{d=1}^D \hat\alpha_d^t
q_d(\theta_{i,t}; \hat\eta_d^t))$. -/
noncomputable def estimatedCrossEntropyObjective {D N : ℕ} (πu : Θ → ℝ) (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) (θSample : Fin N → Θ) : ℝ :=
  selfNormalizedISEstimator πu (mixtureDensity α q) (fun θ ↦ Real.log (mixtureDensity α q θ))
    θSample

/-- Definitional unfolding of `ProbabilityTheory.estimatedCrossEntropyObjective`. -/
theorem estimatedCrossEntropyObjective_def {D N : ℕ} (πu : Θ → ℝ) (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) (θSample : Fin N → Θ) :
    estimatedCrossEntropyObjective πu α q θSample =
      selfNormalizedISEstimator πu (mixtureDensity α q)
        (fun θ ↦ Real.log (mixtureDensity α q θ)) θSample := rfl

/-- Expanded weighted sum formula for `ProbabilityTheory.estimatedCrossEntropyObjective`. -/
theorem estimatedCrossEntropyObjective_eq_sum {D N : ℕ} (πu : Θ → ℝ) (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) (θSample : Fin N → Θ) :
    estimatedCrossEntropyObjective πu α q θSample =
      ∑ i : Fin N, normalizedISWeight πu (mixtureDensity α q) θSample i *
        Real.log (∑ d : Fin D, α d * q d (θSample i)) := by
  simp only [estimatedCrossEntropyObjective_def, selfNormalizedISEstimator_def,
    mixtureDensity_apply]

end StandardIS

/-! ### 2. Extended-Space Intractable-Likelihood Formulation (MPMC-IL) -/

section ExtendedSpace

variable {Θ X Y : Type*}

/-- Extended-space posterior density on $\Theta \times \mathcal{X}$:
$\pi_{\mathrm{ext}}(\theta, x) = p(\theta)\Psi(x; y_{\mathrm{obs}}, \theta) p(x \mid \theta) /
p(y_{\mathrm{obs}})$. -/
noncomputable def extendedPosteriorDensity [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) (μX : Measure X) (prior : Θ → ℝ) (condPdf : Θ → X → ℝ)
    (Ψ : X → Y → Θ → ℝ) (yobs : Y) (p : Θ × X) : ℝ :=
  prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 /
    marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs)

/-- Definitional unfolding of `ProbabilityTheory.extendedPosteriorDensity`. -/
theorem extendedPosteriorDensity_def [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) (μX : Measure X) (prior : Θ → ℝ) (condPdf : Θ → X → ℝ)
    (Ψ : X → Y → Θ → ℝ) (yobs : Y) :
    extendedPosteriorDensity ν μX prior condPdf Ψ yobs = fun p ↦
      prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 /
        marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) := rfl

@[simp, grind =]
theorem extendedPosteriorDensity_apply [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) (μX : Measure X) (prior : Θ → ℝ) (condPdf : Θ → X → ℝ)
    (Ψ : X → Y → Θ → ℝ) (yobs : Y) (p : Θ × X) :
    extendedPosteriorDensity ν μX prior condPdf Ψ yobs p =
      prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 /
        marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) := rfl

/-- Nonnegativity of `ProbabilityTheory.extendedPosteriorDensity` for nonnegative prior,
conditional latent density, and nonnegative likelihood estimator $\Psi \ge 0$. -/
theorem extendedPosteriorDensity_nonneg [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : Measure Θ} {μX : Measure X} {prior : Θ → ℝ} {condPdf : Θ → X → ℝ}
    {Ψ : X → Y → Θ → ℝ} {yobs : Y} (hprior : ∀ θ, 0 ≤ prior θ)
    (hcond : ∀ θ x, 0 ≤ condPdf θ x) (hΨ : ∀ x θ, 0 ≤ Ψ x yobs θ) (p : Θ × X) :
    0 ≤ extendedPosteriorDensity ν μX prior condPdf Ψ yobs p := by
  rw [extendedPosteriorDensity_apply]
  exact div_nonneg (mul_nonneg (mul_nonneg (hprior p.1) (hΨ p.2 p.1)) (hcond p.1 p.2))
    (marginalEvidence_nonneg hprior fun θ ↦ intractableLikelihood_nonneg (fun x ↦ hΨ x θ)
      (hcond θ))

private lemma integral_snd_prior_mul_psi_mul_condPdf [MeasurableSpace X]
    (μX : Measure X) (prior : Θ → ℝ) (condPdf : Θ → X → ℝ) (Ψ : X → Y → Θ → ℝ)
    (yobs : Y) (θ : Θ) :
    ∫ x, prior θ * Ψ x yobs θ * condPdf θ x ∂μX =
      prior θ * intractableLikelihood μX condPdf Ψ yobs θ := by
  have heq : (fun x ↦ prior θ * Ψ x yobs θ * condPdf θ x) =
      fun x ↦ prior θ * (Ψ x yobs θ * condPdf θ x) := funext fun x ↦ by ring
  rw [heq, integral_const_mul, ← intractableLikelihood_apply μX condPdf Ψ yobs θ]

private lemma integral_prod_prior_mul_psi_mul_condPdf [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : Measure Θ} [SigmaFinite ν] {μX : Measure X} [SigmaFinite μX]
    {prior : Θ → ℝ} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y}
    (hint : Integrable (fun p : Θ × X ↦ prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2)
      (ν.prod μX)) :
    ∫ p, prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 ∂(ν.prod μX) =
      marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) := by
  rw [integral_prod _ hint, marginalEvidence_def]
  exact integral_congr_ae (ae_of_all _ fun θ ↦
    integral_snd_prior_mul_psi_mul_condPdf μX prior condPdf Ψ yobs θ)

/-- Marginalizing `ProbabilityTheory.extendedPosteriorDensity` over the auxiliary variable
$x \in \mathcal{X}$ recovers the intractable Bayesian posterior `bayesPosteriorDensity`. -/
theorem integral_extendedPosteriorDensity_snd [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) (μX : Measure X) (prior : Θ → ℝ) (condPdf : Θ → X → ℝ)
    (Ψ : X → Y → Θ → ℝ) (yobs : Y) (θ : Θ) :
    ∫ x, extendedPosteriorDensity ν μX prior condPdf Ψ yobs (θ, x) ∂μX =
      bayesPosteriorDensity ν prior (intractableLikelihood μX condPdf Ψ yobs) θ := by
  have heq : (fun x ↦ extendedPosteriorDensity ν μX prior condPdf Ψ yobs (θ, x)) =
      fun x ↦ (prior θ / marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs)) *
        (Ψ x yobs θ * condPdf θ x) := funext fun x ↦ by rw [extendedPosteriorDensity_apply]; ring
  rw [heq, integral_const_mul, ← intractableLikelihood_apply μX condPdf Ψ yobs θ,
    bayesPosteriorDensity_apply]
  ring

/-- Equality of $\Theta$-expectations under `ProbabilityTheory.extendedPosteriorDensity` on
$\Theta \times \mathcal{X}$ and under `ProbabilityTheory.bayesPosteriorDensity` on $\Theta$. -/
theorem integral_extendedPosteriorDensity_fst_eq [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : Measure Θ} [SigmaFinite ν] {μX : Measure X} [SigmaFinite μX]
    {prior : Θ → ℝ} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y} {φ : Θ → ℝ}
    (hint : Integrable
      (fun p : Θ × X ↦ φ p.1 * (prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2)) (ν.prod μX)) :
    ∫ p, φ p.1 * extendedPosteriorDensity ν μX prior condPdf Ψ yobs p ∂(ν.prod μX) =
      ∫ θ, φ θ * bayesPosteriorDensity ν prior
        (intractableLikelihood μX condPdf Ψ yobs) θ ∂ν := by
  have hint_ext : Integrable
      (fun p : Θ × X ↦ φ p.1 * extendedPosteriorDensity ν μX prior condPdf Ψ yobs p)
      (ν.prod μX) := by
    have heq : (fun p : Θ × X ↦ φ p.1 * extendedPosteriorDensity ν μX prior condPdf Ψ yobs p) =
        fun p ↦ φ p.1 * (prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2) /
          marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) :=
      funext fun p ↦ by rw [extendedPosteriorDensity_apply, mul_div_assoc']
    rw [heq]
    exact hint.div_const _
  rw [integral_prod _ hint_ext]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [integral_const_mul, integral_extendedPosteriorDensity_snd]

/-- Unit normalization of `ProbabilityTheory.extendedPosteriorDensity` on `ν.prod μX` when the
unnormalized joint density is integrable and marginal evidence is nonzero. -/
theorem integral_extendedPosteriorDensity_eq_one [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : Measure Θ} [SigmaFinite ν] {μX : Measure X} [SigmaFinite μX]
    {prior : Θ → ℝ} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y}
    (hint : Integrable
      (fun p : Θ × X ↦ prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2) (ν.prod μX))
    (hev : marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) ≠ 0) :
    ∫ p, extendedPosteriorDensity ν μX prior condPdf Ψ yobs p ∂(ν.prod μX) = 1 := by
  have hint1 : Integrable
      (fun p : Θ × X ↦ (1 : ℝ) * (prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2)) (ν.prod μX) := by
    simpa only [one_mul] using hint
  have hfst := integral_extendedPosteriorDensity_fst_eq (φ := fun _ ↦ (1 : ℝ)) hint1
  simp only [one_mul] at hfst
  rw [hfst]
  have hint_prod : Integrable (fun θ ↦ prior θ * intractableLikelihood μX condPdf Ψ yobs θ) ν :=
    hint.integral_prod_left.congr (ae_of_all _ fun θ ↦
      integral_snd_prior_mul_psi_mul_condPdf μX prior condPdf Ψ yobs θ)
  exact integral_bayesPosteriorDensity_eq_one hint_prod hev

/-- Extended-space importance proposal density $\tilde{\pi}_{\mathrm{ext}}(\theta, x) =
q(\theta) p(x \mid \theta)$ on $\Theta \times \mathcal{X}$. -/
noncomputable def extendedProposalDensity (q : Θ → ℝ) (condPdf : Θ → X → ℝ) (p : Θ × X) : ℝ :=
  q p.1 * condPdf p.1 p.2

/-- Definitional unfolding of `ProbabilityTheory.extendedProposalDensity`. -/
theorem extendedProposalDensity_def (q : Θ → ℝ) (condPdf : Θ → X → ℝ) :
    extendedProposalDensity q condPdf = fun p ↦ q p.1 * condPdf p.1 p.2 := rfl

@[simp, grind =]
theorem extendedProposalDensity_apply (q : Θ → ℝ) (condPdf : Θ → X → ℝ) (p : Θ × X) :
    extendedProposalDensity q condPdf p = q p.1 * condPdf p.1 p.2 := rfl

/-- Nonnegativity of `ProbabilityTheory.extendedProposalDensity` from nonnegative marginal and
conditional densities. -/
theorem extendedProposalDensity_nonneg {q : Θ → ℝ} {condPdf : Θ → X → ℝ}
    (hq : ∀ θ, 0 ≤ q θ) (hcond : ∀ θ x, 0 ≤ condPdf θ x) (p : Θ × X) :
    0 ≤ extendedProposalDensity q condPdf p :=
  mul_nonneg (hq p.1) (hcond p.1 p.2)

/-- Unit normalization of `ProbabilityTheory.extendedProposalDensity` on `ν.prod μX` when `q`
integrates to $1$, each conditional fiber `condPdf θ` integrates to $1$, and the product is jointly
integrable. -/
theorem integral_extendedProposalDensity_eq_one [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : Measure Θ} [SigmaFinite ν] {μX : Measure X} [SigmaFinite μX]
    {q : Θ → ℝ} {condPdf : Θ → X → ℝ} (hq_one : ∫ θ, q θ ∂ν = 1)
    (hcond_one : ∀ θ, ∫ x, condPdf θ x ∂μX = 1)
    (hint : Integrable (extendedProposalDensity q condPdf) (ν.prod μX)) :
    ∫ p, extendedProposalDensity q condPdf p ∂(ν.prod μX) = 1 := by
  rw [integral_prod _ hint]
  simp_rw [extendedProposalDensity_apply, integral_const_mul, hcond_one, mul_one, hq_one]

/-- Unnormalized extended-space likelihood ratio $w(\theta, x) = p(\theta)\Psi(x; y_{\mathrm{obs}},
\theta) / q(\theta)$. -/
noncomputable def extendedLikelihoodRatio (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (p : Θ × X) : ℝ :=
  prior p.1 * Ψ p.2 yobs p.1 / q p.1

/-- Definitional unfolding of `ProbabilityTheory.extendedLikelihoodRatio`. -/
theorem extendedLikelihoodRatio_def (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y) :
    extendedLikelihoodRatio prior q Ψ yobs = fun p ↦ prior p.1 * Ψ p.2 yobs p.1 / q p.1 := rfl

@[simp, grind =]
theorem extendedLikelihoodRatio_apply (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (p : Θ × X) :
    extendedLikelihoodRatio prior q Ψ yobs p = prior p.1 * Ψ p.2 yobs p.1 / q p.1 := rfl

/-- Nonnegativity of `ProbabilityTheory.extendedLikelihoodRatio` when prior, $\Psi$, and proposal
are nonnegative. -/
theorem extendedLikelihoodRatio_nonneg {prior q : Θ → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y}
    (hprior : ∀ θ, 0 ≤ prior θ) (hq : ∀ θ, 0 ≤ q θ) (hΨ : ∀ x θ, 0 ≤ Ψ x yobs θ) (p : Θ × X) :
    0 ≤ extendedLikelihoodRatio prior q Ψ yobs p :=
  div_nonneg (mul_nonneg (hprior p.1) (hΨ p.2 p.1)) (hq p.1)

/-- Unnormalized cancellation identity: when $q(\theta) \ne 0$, multiplying
`ProbabilityTheory.extendedLikelihoodRatio` by `ProbabilityTheory.extendedProposalDensity` cancels
$q(\theta)$ and yields $p(\theta)\Psi(x; y_{\mathrm{obs}}, \theta) p(x \mid \theta)$. -/
theorem extendedLikelihoodRatio_mul_extendedProposal_eq {prior q : Θ → ℝ} {condPdf : Θ → X → ℝ}
    {Ψ : X → Y → Θ → ℝ} {yobs : Y} {p : Θ × X} (hq : q p.1 ≠ 0) :
    extendedLikelihoodRatio prior q Ψ yobs p * extendedProposalDensity q condPdf p =
      prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 := by
  rw [extendedLikelihoodRatio_apply, extendedProposalDensity_apply]
  calc
    prior p.1 * Ψ p.2 yobs p.1 / q p.1 * (q p.1 * condPdf p.1 p.2)
        = (prior p.1 * Ψ p.2 yobs p.1 / q p.1 * q p.1) * condPdf p.1 p.2 := by ring
    _ = prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 := by rw [div_mul_cancel₀ _ hq]

/-- Normalized density-weighting identity: when $q(\theta) \ne 0$ and the marginal evidence is
nonzero, $w(\theta, x)\tilde{\pi}_{\mathrm{ext}}(\theta, x) = p(y_{\mathrm{obs}})
\pi_{\mathrm{ext}}(\theta, x)$. -/
theorem extendedLikelihoodRatio_mul_extendedProposal [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) (μX : Measure X) {prior q : Θ → ℝ} {condPdf : Θ → X → ℝ}
    {Ψ : X → Y → Θ → ℝ} {yobs : Y} {p : Θ × X} (hq : q p.1 ≠ 0)
    (hev : marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) ≠ 0) :
    extendedLikelihoodRatio prior q Ψ yobs p * extendedProposalDensity q condPdf p =
      marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) *
        extendedPosteriorDensity ν μX prior condPdf Ψ yobs p := by
  rw [extendedLikelihoodRatio_mul_extendedProposal_eq hq, extendedPosteriorDensity_apply,
    mul_div_cancel₀ _ hev]

/-- Exact proportionality between the extended-space Radon–Nikodym ratio
$\pi_{\mathrm{ext}}(\theta, x) / \tilde{\pi}_{\mathrm{ext}}(\theta, x)$ and
`ProbabilityTheory.extendedLikelihoodRatio`: when $q(\theta) \ne 0$ and $p(x \mid \theta) \ne 0$,
their ratio equals $p(y_{\mathrm{obs}})^{-1} w(\theta, x)$. -/
theorem extendedPosterior_div_extendedProposal_eq [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : Measure Θ) (μX : Measure X) {prior q : Θ → ℝ} {condPdf : Θ → X → ℝ}
    {Ψ : X → Y → Θ → ℝ} {yobs : Y} {p : Θ × X} (hq : q p.1 ≠ 0) (hcond : condPdf p.1 p.2 ≠ 0) :
    extendedPosteriorDensity ν μX prior condPdf Ψ yobs p /
        extendedProposalDensity q condPdf p =
      (marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs))⁻¹ *
        extendedLikelihoodRatio prior q Ψ yobs p := by
  rw [extendedPosteriorDensity_apply, extendedProposalDensity_apply, extendedLikelihoodRatio_apply]
  field_simp [hq, hcond]

/-- **Extended population importance sampling ratio identity**: any posterior expectation
$\mathbb{E}_\pi[\varphi(\theta)]$ equals the ratio
$\mathbb{E}_{\tilde{\pi}_{\mathrm{ext}}}[w(\theta, X)\varphi(\theta)] /
\mathbb{E}_{\tilde{\pi}_{\mathrm{ext}}}[w(\theta, X)]$. -/
theorem integral_bayesPosterior_eq_extended_importance_ratio [MeasurableSpace Θ]
    [MeasurableSpace X] {ν : Measure Θ} [SigmaFinite ν] {μX : Measure X} [SigmaFinite μX]
    {prior q : Θ → ℝ} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y} {φ : Θ → ℝ}
    (hq : ∀ θ, 0 < q θ)
    (hint_num : Integrable
      (fun p : Θ × X ↦ φ p.1 * (prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2)) (ν.prod μX))
    (hint_den : Integrable
      (fun p : Θ × X ↦ prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2) (ν.prod μX))
    (hev : 0 < marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs)) :
    ∫ θ, φ θ * bayesPosteriorDensity ν prior (intractableLikelihood μX condPdf Ψ yobs) θ ∂ν =
      (∫ p, extendedLikelihoodRatio prior q Ψ yobs p * φ p.1 *
          extendedProposalDensity q condPdf p ∂(ν.prod μX)) /
        ∫ p, extendedLikelihoodRatio prior q Ψ yobs p *
          extendedProposalDensity q condPdf p ∂(ν.prod μX) := by
  have hnum_eq : (fun p : Θ × X ↦
      extendedLikelihoodRatio prior q Ψ yobs p * φ p.1 * extendedProposalDensity q condPdf p) =
      fun p ↦ φ p.1 * (prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2) := funext fun p ↦ by
    rw [mul_assoc, mul_comm (φ p.1) _, ← mul_assoc,
      extendedLikelihoodRatio_mul_extendedProposal_eq (hq p.1).ne', mul_comm]
  have hden_eq : (fun p : Θ × X ↦
      extendedLikelihoodRatio prior q Ψ yobs p * extendedProposalDensity q condPdf p) =
      fun p ↦ prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 := funext fun p ↦
    extendedLikelihoodRatio_mul_extendedProposal_eq (hq p.1).ne'
  have hnum_prod :
      ∫ p, φ p.1 * (prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2) ∂(ν.prod μX) =
        ∫ θ, φ θ * (prior θ * intractableLikelihood μX condPdf Ψ yobs θ) ∂ν := by
    rw [integral_prod _ hint_num]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by
      dsimp only
      rw [integral_const_mul, integral_snd_prior_mul_psi_mul_condPdf μX prior condPdf Ψ yobs θ])
  have hlhs :
      (∫ θ, φ θ * bayesPosteriorDensity ν prior
          (intractableLikelihood μX condPdf Ψ yobs) θ ∂ν) *
          marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) =
        ∫ θ, φ θ * (prior θ * intractableLikelihood μX condPdf Ψ yobs θ) ∂ν := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by
      dsimp only; rw [bayesPosteriorDensity_apply, mul_assoc, div_mul_cancel₀ _ hev.ne'])
  rw [hnum_eq, hden_eq, hnum_prod, integral_prod_prior_mul_psi_mul_condPdf hint_den,
    eq_div_iff hev.ne', hlhs]

end ExtendedSpace

/-! ### 3. Extended Ratio Estimator, Algorithm 1 (`mpmcilStep`), and SLLN Consistency -/

section ExtendedEstimatorAndAlg1

section ExtendedWeights

variable {Θ X Y : Type*} {N : ℕ}

/-- Extended-space self-normalized importance weight
$w_{i,t} = w(\theta_{i,t}, X_{i,t}) / \sum_{n=1}^N w(\theta_{n,t}, X_{n,t})$. -/
noncomputable def extendedNormalizedWeight (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) (i : Fin N) : ℝ :=
  extendedLikelihoodRatio prior q Ψ yobs (samples i) /
    ∑ n : Fin N, extendedLikelihoodRatio prior q Ψ yobs (samples n)

/-- Definitional unfolding of `ProbabilityTheory.extendedNormalizedWeight`. -/
theorem extendedNormalizedWeight_def (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) :
    extendedNormalizedWeight prior q Ψ yobs samples = fun i ↦
      extendedLikelihoodRatio prior q Ψ yobs (samples i) /
        ∑ n : Fin N, extendedLikelihoodRatio prior q Ψ yobs (samples n) := rfl

@[simp, grind =]
theorem extendedNormalizedWeight_apply (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) (i : Fin N) :
    extendedNormalizedWeight prior q Ψ yobs samples i =
      extendedLikelihoodRatio prior q Ψ yobs (samples i) /
        ∑ n : Fin N, extendedLikelihoodRatio prior q Ψ yobs (samples n) := rfl

/-- Expanded mixture proposal formula for `ProbabilityTheory.extendedNormalizedWeight` using the
consistent $(n, n)$ sample pair $(\theta_{n,t}, X_{n,t})$ in the denominator. -/
theorem extendedNormalizedWeight_mixture_eq {D : ℕ} (prior : Θ → ℝ) (α : Fin D → ℝ)
    (qComp : Fin D → Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y) (samples : Fin N → Θ × X)
    (i : Fin N) :
    extendedNormalizedWeight prior (mixtureDensity α qComp) Ψ yobs samples i =
      (prior (samples i).1 * Ψ (samples i).2 yobs (samples i).1 /
          ∑ d : Fin D, α d * qComp d (samples i).1) /
        ∑ n : Fin N,
          (prior (samples n).1 * Ψ (samples n).2 yobs (samples n).1 /
            ∑ d : Fin D, α d * qComp d (samples n).1) := by
  simp only [extendedNormalizedWeight_apply, extendedLikelihoodRatio_apply, mixtureDensity_apply]

/-- Nonnegativity of `ProbabilityTheory.extendedNormalizedWeight` when all sample likelihood ratios
are nonnegative. -/
theorem extendedNormalizedWeight_nonneg {prior q : Θ → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y}
    {samples : Fin N → Θ × X} (hw : ∀ i, 0 ≤ extendedLikelihoodRatio prior q Ψ yobs (samples i))
    (i : Fin N) : 0 ≤ extendedNormalizedWeight prior q Ψ yobs samples i :=
  div_nonneg (hw i) (Finset.sum_nonneg fun n _ ↦ hw n)

/-- The extended normalized importance weights form a `ProbabilityTheory.IsProbDist` on `Fin N`
when all likelihood ratios are nonnegative and their total sum is strictly positive. -/
theorem isProbDist_extendedNormalizedWeight {prior q : Θ → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y}
    {samples : Fin N → Θ × X} (hw_nn : ∀ i, 0 ≤ extendedLikelihoodRatio prior q Ψ yobs (samples i))
    (hw_pos : 0 < ∑ n : Fin N, extendedLikelihoodRatio prior q Ψ yobs (samples n)) :
    IsProbDist (extendedNormalizedWeight prior q Ψ yobs samples) := by
  rw [isProbDist_iff]
  refine ⟨extendedNormalizedWeight_nonneg hw_nn, ?_⟩
  simp_rw [extendedNormalizedWeight_apply]
  rw [← Finset.sum_div, div_self hw_pos.ne']

/-- Extended-space self-normalized ratio estimator
$\hat{I}_N(\varphi) = \sum_{i=1}^N w_{i,t} \varphi(\theta_{i,t})$. -/
noncomputable def extendedRatioEstimator (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (φ : Θ → ℝ) (samples : Fin N → Θ × X) : ℝ :=
  ∑ i : Fin N, extendedNormalizedWeight prior q Ψ yobs samples i * φ (samples i).1

/-- Definitional unfolding of `ProbabilityTheory.extendedRatioEstimator`. -/
theorem extendedRatioEstimator_def (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (φ : Θ → ℝ) (samples : Fin N → Θ × X) :
    extendedRatioEstimator prior q Ψ yobs φ samples =
      ∑ i : Fin N, extendedNormalizedWeight prior q Ψ yobs samples i * φ (samples i).1 := rfl

/-- Ratio identity for `ProbabilityTheory.extendedRatioEstimator`:
$\hat{I}_N(\varphi) = (\sum_{i=1}^N w(\theta_{i,t}, X_{i,t})\varphi(\theta_{i,t})) /
\sum_{i=1}^N w(\theta_{i,t}, X_{i,t})$. -/
theorem extendedRatioEstimator_eq_ratio (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (φ : Θ → ℝ) (samples : Fin N → Θ × X) :
    extendedRatioEstimator prior q Ψ yobs φ samples =
      (∑ i : Fin N, extendedLikelihoodRatio prior q Ψ yobs (samples i) * φ (samples i).1) /
        ∑ i : Fin N, extendedLikelihoodRatio prior q Ψ yobs (samples i) := by
  simp only [extendedRatioEstimator_def, extendedNormalizedWeight_apply, div_mul_eq_mul_div,
    Finset.sum_div]

end ExtendedWeights

/-- Parameters `(α, η)` of a `D`-component `p`-dimensional Gaussian mixture proposal. -/
@[ext]
structure GaussianMixtureProposal (p D : ℕ) where
  /-- Mixing weight vector `α : Fin D → ℝ`. -/
  weights : Fin D → ℝ
  /-- Component mean and covariance parameters `η : Fin D → GaussianComponent p`. -/
  components : Fin D → GaussianComponent p

/-- Single-component standard `p`-dimensional Gaussian initial proposal `N(0, I_p)`. -/
def stdGaussianMixtureProposal (p : ℕ) : GaussianMixtureProposal p 1 :=
  ⟨fun _ ↦ 1, fun _ ↦ stdGaussianComponent p⟩

lemma stdGaussianMixtureProposal_def (p : ℕ) :
    stdGaussianMixtureProposal p = ⟨fun _ ↦ 1, fun _ ↦ stdGaussianComponent p⟩ := rfl

@[simp]
theorem stdGaussianMixtureProposal_weights (p : ℕ) :
    (stdGaussianMixtureProposal p).weights = fun _ ↦ 1 := rfl

@[simp]
theorem stdGaussianMixtureProposal_components (p : ℕ) :
    (stdGaussianMixtureProposal p).components = fun _ ↦ stdGaussianComponent p := rfl

/-- The weight vector of `ProbabilityTheory.stdGaussianMixtureProposal p` is a probability
distribution on `Fin 1`. -/
theorem isProbDist_stdGaussianMixtureProposal_weights (p : ℕ) :
    IsProbDist (stdGaussianMixtureProposal p).weights := by
  rw [stdGaussianMixtureProposal_weights]; exact isProbDist_const_one

/-- Every component covariance of `ProbabilityTheory.stdGaussianMixtureProposal p` is positive
definite. -/
theorem stdGaussianMixtureProposal_cov_posDef (p : ℕ) (d : Fin 1) :
    ((stdGaussianMixtureProposal p).components d).cov.PosDef := by
  rw [stdGaussianMixtureProposal_components]; exact stdGaussianComponent_posDef p

/-- Lebesgue density of a `ProbabilityTheory.GaussianMixtureProposal` on
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def GaussianMixtureProposal.density {p D : ℕ} (M : GaussianMixtureProposal p D) :
    EuclideanSpace ℝ (Fin p) → ℝ := gaussianMixtureDensity M.weights M.components

/-- Definitional unfolding of `ProbabilityTheory.GaussianMixtureProposal.density`. -/
theorem GaussianMixtureProposal.density_def {p D : ℕ} (M : GaussianMixtureProposal p D) :
    M.density = gaussianMixtureDensity M.weights M.components := rfl

@[simp, grind =]
theorem GaussianMixtureProposal.density_apply {p D : ℕ} (M : GaussianMixtureProposal p D)
    (θ : EuclideanSpace ℝ (Fin p)) :
    M.density θ = gaussianMixtureDensity M.weights M.components θ := rfl

/-- Strict positivity of `ProbabilityTheory.GaussianMixtureProposal.density` for simplex weights
and positive-definite component covariances. -/
theorem GaussianMixtureProposal.density_pos {p D : ℕ} {M : GaussianMixtureProposal p D}
    (hα : IsProbDist M.weights) (hη : ∀ d, (M.components d).cov.PosDef)
    (θ : EuclideanSpace ℝ (Fin p)) : 0 < M.density θ := by
  rw [GaussianMixtureProposal.density_apply]; exact gaussianMixtureDensity_pos hα hη θ

/-- Measurability of `ProbabilityTheory.GaussianMixtureProposal.density`. -/
@[fun_prop]
theorem GaussianMixtureProposal.measurable_density {p D : ℕ} (M : GaussianMixtureProposal p D) :
    Measurable M.density := by
  have hfun : M.density = fun θ ↦ ∑ d : Fin D, M.weights d * (M.components d).density θ :=
    funext fun θ ↦ by
      rw [GaussianMixtureProposal.density_apply, gaussianMixtureDensity_apply, mixtureDensity_apply]
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun d _ ↦
    measurable_const.mul (M.components d).measurable_density

/-- Unit Lebesgue integral of `ProbabilityTheory.GaussianMixtureProposal.density` for simplex
weights and positive-definite component covariances. -/
theorem GaussianMixtureProposal.integral_density_eq_one {p D : ℕ} {M : GaussianMixtureProposal p D}
    (hα : IsProbDist M.weights) (hη : ∀ d, (M.components d).cov.PosDef) :
    ∫ θ, M.density θ ∂volume = 1 := by
  rw [GaussianMixtureProposal.density_def]; exact integral_gaussianMixtureDensity_eq_one hα hη

section Alg1Step

variable {p D N : ℕ} {X Y : Type*}

/-- One-step Gaussian mixture-population Monte Carlo parameter update with intractable likelihoods,
mapping a proposal `M : GaussianMixtureProposal p D` and extended sample vector `samples` to
responsibility-weighted mixing weights, means, and sample covariances. -/
noncomputable def mpmcilStep (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × X) : GaussianMixtureProposal p D where
  weights d :=
    ∑ i : Fin N, extendedNormalizedWeight prior M.density Ψ yobs samples i *
      mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d
  components d :=
    let γ : Fin N → ℝ := fun i ↦
      extendedNormalizedWeight prior M.density Ψ yobs samples i *
        mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d
    let θs : Fin N → EuclideanSpace ℝ (Fin p) := fun i ↦ (samples i).1
    let μ := sampleGaussianMean γ θs
    ⟨μ, sampleGaussianCov γ θs μ⟩

lemma mpmcilStep_def (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × X) :
    mpmcilStep prior Ψ yobs M samples =
      ⟨fun d ↦ ∑ i : Fin N, extendedNormalizedWeight prior M.density Ψ yobs samples i *
          mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d,
        fun d ↦
          let γ : Fin N → ℝ := fun i ↦
            extendedNormalizedWeight prior M.density Ψ yobs samples i *
              mixtureResponsibility M.weights (fun d' ↦ (M.components d').density)
                (samples i).1 d
          let θs : Fin N → EuclideanSpace ℝ (Fin p) := fun i ↦ (samples i).1
          let μ := sampleGaussianMean γ θs
          ⟨μ, sampleGaussianCov γ θs μ⟩⟩ := rfl

/-- Evaluating the updated weight vector of `ProbabilityTheory.mpmcilStep` as an
`ProbabilityTheory.extendedRatioEstimator` of component responsibilities. -/
theorem mpmcilStep_weights_apply (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × X) (d : Fin D) :
    (mpmcilStep prior Ψ yobs M samples).weights d =
      extendedRatioEstimator prior M.density Ψ yobs
        (fun θ ↦ mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) θ d)
        samples := rfl

private lemma mpmcilStep_weights_eq_sum_gamma (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × X) (d : Fin D) :
    (mpmcilStep prior Ψ yobs M samples).weights d =
      ∑ i : Fin N, extendedNormalizedWeight prior M.density Ψ yobs samples i *
        mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d := rfl

private lemma mpmcilStep_gamma_nonneg {prior : EuclideanSpace ℝ (Fin p) → ℝ}
    {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ} {yobs : Y} {M : GaussianMixtureProposal p D}
    {samples : Fin N → EuclideanSpace ℝ (Fin p) × X} (hα : IsProbDist M.weights)
    (hw_nn : ∀ i, 0 ≤ extendedLikelihoodRatio prior M.density Ψ yobs (samples i))
    (d : Fin D) (i : Fin N) :
    0 ≤ extendedNormalizedWeight prior M.density Ψ yobs samples i *
      mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d :=
  mul_nonneg (extendedNormalizedWeight_nonneg hw_nn i)
    (mixtureResponsibility_nonneg hα.nonneg fun d' ↦ (M.components d').density_nonneg _)

/-- The updated mixing weights produced by `ProbabilityTheory.mpmcilStep` form a
`ProbabilityTheory.IsProbDist` on `Fin D`. -/
theorem isProbDist_mpmcilStep_weights {prior : EuclideanSpace ℝ (Fin p) → ℝ}
    {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ} {yobs : Y} {M : GaussianMixtureProposal p D}
    {samples : Fin N → EuclideanSpace ℝ (Fin p) × X}
    (hα : IsProbDist M.weights) (hη : ∀ d, (M.components d).cov.PosDef)
    (hw_nn : ∀ i, 0 ≤ extendedLikelihoodRatio prior M.density Ψ yobs (samples i))
    (hw_pos : 0 < ∑ i : Fin N, extendedLikelihoodRatio prior M.density Ψ yobs (samples i)) :
    IsProbDist (mpmcilStep prior Ψ yobs M samples).weights := by
  rw [isProbDist_iff]
  refine ⟨fun d ↦ ?_, ?_⟩
  · rw [mpmcilStep_weights_eq_sum_gamma]
    exact Finset.sum_nonneg fun i _ ↦ mpmcilStep_gamma_nonneg hα hw_nn d i
  · simp_rw [mpmcilStep_weights_eq_sum_gamma]
    rw [Finset.sum_comm]
    have hresp_one : ∀ i : Fin N,
        ∑ d : Fin D, mixtureResponsibility M.weights
          (fun d' ↦ (M.components d').density) (samples i).1 d = 1 := fun i ↦ by
      refine sum_mixtureResponsibility_eq_one ?_
      rw [← gaussianMixtureDensity_apply, ← GaussianMixtureProposal.density_apply]
      exact (M.density_pos hα hη (samples i).1).ne'
    have hterm : ∀ i : Fin N,
        ∑ d : Fin D, extendedNormalizedWeight prior M.density Ψ yobs samples i *
            mixtureResponsibility M.weights
              (fun d' ↦ (M.components d').density) (samples i).1 d =
          extendedNormalizedWeight prior M.density Ψ yobs samples i := fun i ↦ by
      rw [← Finset.mul_sum, hresp_one i, mul_one]
    simp_rw [hterm]
    exact (isProbDist_extendedNormalizedWeight hw_nn hw_pos).sum_eq_one

/-- Every component updated by `ProbabilityTheory.mpmcilStep` receives strictly positive mixing
weight when all prior weights and component covariances are positive/positive definite and the
importance weight sum is strictly positive. -/
theorem mpmcilStep_weights_pos {prior : EuclideanSpace ℝ (Fin p) → ℝ}
    {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ} {yobs : Y} {M : GaussianMixtureProposal p D}
    {samples : Fin N → EuclideanSpace ℝ (Fin p) × X} (hα : IsProbDist M.weights)
    (hα_pos : ∀ d, 0 < M.weights d) (hη : ∀ d, (M.components d).cov.PosDef)
    (hw_nn : ∀ i, 0 ≤ extendedLikelihoodRatio prior M.density Ψ yobs (samples i))
    (hw_pos : 0 < ∑ i : Fin N, extendedLikelihoodRatio prior M.density Ψ yobs (samples i))
    (d : Fin D) : 0 < (mpmcilStep prior Ψ yobs M samples).weights d := by
  have hex : ∃ i₀ : Fin N, 0 < extendedLikelihoodRatio prior M.density Ψ yobs (samples i₀) := by
    by_contra! hle
    have hsum0 : ∑ i : Fin N, extendedLikelihoodRatio prior M.density Ψ yobs (samples i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hle i) (hw_nn i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hw_i0 : 0 < extendedNormalizedWeight prior M.density Ψ yobs samples i₀ := by
    rw [extendedNormalizedWeight_apply]; exact div_pos hi₀ hw_pos
  have hresp_i0 : 0 < mixtureResponsibility M.weights
      (fun d' ↦ (M.components d').density) (samples i₀).1 d :=
    mixtureResponsibility_pos hα.nonneg (fun d' ↦ (M.components d').density_nonneg _)
      (hα_pos d) ((M.components d).density_pos (hη d) _)
  rw [mpmcilStep_weights_eq_sum_gamma]
  exact Finset.sum_pos' (fun i _ ↦ mpmcilStep_gamma_nonneg hα hw_nn d i)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hw_i0 hresp_i0⟩

/-- Symmetry of every updated component covariance matrix produced by
`ProbabilityTheory.mpmcilStep`. -/
theorem isSymm_mpmcilStep_cov (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × X) (d : Fin D) :
    ((mpmcilStep prior Ψ yobs M samples).components d).cov.IsSymm :=
  isSymm_sampleGaussianCov _ _ _

/-- Positive semidefiniteness of every updated component covariance matrix produced by
`ProbabilityTheory.mpmcilStep` when importance weights and prior mixing weights are nonnegative. -/
theorem posSemidef_mpmcilStep_cov {prior : EuclideanSpace ℝ (Fin p) → ℝ}
    {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ} {yobs : Y} {M : GaussianMixtureProposal p D}
    {samples : Fin N → EuclideanSpace ℝ (Fin p) × X} (hα : IsProbDist M.weights)
    (hw_nn : ∀ i, 0 ≤ extendedLikelihoodRatio prior M.density Ψ yobs (samples i)) (d : Fin D) :
    ((mpmcilStep prior Ψ yobs M samples).components d).cov.PosSemidef :=
  posSemidef_sampleGaussianCov (mpmcilStep_gamma_nonneg hα hw_nn d) _ _

/-- **Component M-step optimality**: whenever the updated component covariance matrix of
`ProbabilityTheory.mpmcilStep` is positive definite, the updated pair `(μ_d^{t+1}, Σ_d^{t+1})`
uniquely maximizes the responsibility-weighted sample Gaussian log-likelihood over all
nondegenerate `p`-dimensional Gaussian components. -/
theorem mpmcilStep_component_maximizes_sampleMStep {prior : EuclideanSpace ℝ (Fin p) → ℝ}
    {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ} {yobs : Y} {M : GaussianMixtureProposal p D}
    {samples : Fin N → EuclideanSpace ℝ (Fin p) × X}
    (hα : IsProbDist M.weights) (hα_pos : ∀ d', 0 < M.weights d')
    (hη : ∀ d', (M.components d').cov.PosDef)
    (hw_nn : ∀ i, 0 ≤ extendedLikelihoodRatio prior M.density Ψ yobs (samples i))
    (hw_pos : 0 < ∑ i : Fin N, extendedLikelihoodRatio prior M.density Ψ yobs (samples i))
    (d : Fin D) (hcov_pos : ((mpmcilStep prior Ψ yobs M samples).components d).cov.PosDef)
    (c : GaussianComponent p) (hc : c.cov.PosDef) :
    (∑ i : Fin N,
        (extendedNormalizedWeight prior M.density Ψ yobs samples i *
          mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d) *
          Real.log (c.density (samples i).1) ≤
      ∑ i : Fin N,
        (extendedNormalizedWeight prior M.density Ψ yobs samples i *
          mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d) *
          Real.log (((mpmcilStep prior Ψ yobs M samples).components d).density (samples i).1)) ∧
    (∑ i : Fin N,
        (extendedNormalizedWeight prior M.density Ψ yobs samples i *
          mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d) *
          Real.log (c.density (samples i).1) =
      ∑ i : Fin N,
        (extendedNormalizedWeight prior M.density Ψ yobs samples i *
          mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d) *
          Real.log (((mpmcilStep prior Ψ yobs M samples).components d).density (samples i).1) ↔
      c = (mpmcilStep prior Ψ yobs M samples).components d) := by
  let γ : Fin N → ℝ := fun i ↦
    extendedNormalizedWeight prior M.density Ψ yobs samples i *
      mixtureResponsibility M.weights (fun d' ↦ (M.components d').density) (samples i).1 d
  let θs : Fin N → EuclideanSpace ℝ (Fin p) := fun i ↦ (samples i).1
  have hγ_nn : ∀ i, 0 ≤ γ i := mpmcilStep_gamma_nonneg hα hw_nn d
  have hγ_pos : 0 < ∑ i, γ i := mpmcilStep_weights_pos hα hα_pos hη hw_nn hw_pos d
  have hmean_eq : ((mpmcilStep prior Ψ yobs M samples).components d).mean =
      sampleGaussianMean γ θs := rfl
  have hcov_eq : ((mpmcilStep prior Ψ yobs M samples).components d).cov =
      sampleGaussianCov γ θs (sampleGaussianMean γ θs) := rfl
  have hcov_pos' : (sampleGaussianCov γ θs (sampleGaussianMean γ θs)).PosDef := by
    rwa [← hcov_eq]
  have hc_ext : (c.mean = ((mpmcilStep prior Ψ yobs M samples).components d).mean ∧
      c.cov = ((mpmcilStep prior Ψ yobs M samples).components d).cov) ↔
      c = (mpmcilStep prior Ψ yobs M samples).components d := GaussianComponent.ext_iff.symm
  refine ⟨?_, ?_⟩
  · simpa only [γ, θs, GaussianComponent.density_apply, hmean_eq, hcov_eq] using
      sampleGaussianMStep_le hγ_nn hγ_pos θs hcov_pos' c.mean hc
  · have heq := sampleGaussianMStep_eq_iff hγ_nn hγ_pos θs hcov_pos' c.mean hc
    rw [← hcov_eq, ← hmean_eq, hc_ext] at heq
    simpa only [γ, θs, GaussianComponent.density_apply] using heq

end Alg1Step

private lemma strong_law_ae_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Z : ℕ → Ω → E} {u : E → ℝ}
    (hZ_indep : Pairwise (Function.onFun (IndepFun · · P) Z))
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) (hu_int : Integrable u (P.map (Z 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, u (Z i ω)) / n)
      atTop (𝓝 (∫ ω, u (Z 0 ω) ∂P)) := by
  have hu_comp_int : Integrable (fun ω ↦ u (Z 0 ω)) P :=
    (integrable_map_measure hu_int.aestronglyMeasurable (hZ_ident 0).aemeasurable_fst).mp hu_int
  have hu_indep : Pairwise (Function.onFun (IndepFun · · P) (fun n ω ↦ u (Z n ω))) := by
    intro i j hij
    have ha : ∀ k, AEMeasurable u (P.map (Z k)) := fun k ↦ by
      rw [(hZ_ident k).map_eq]; exact hu_int.aestronglyMeasurable.aemeasurable
    exact (hZ_indep hij).comp₀ (hZ_ident i).aemeasurable_fst (hZ_ident j).aemeasurable_fst
      (ha i) (ha j)
  have hu_ident : ∀ n, IdentDistrib (fun ω ↦ u (Z n ω)) (fun ω ↦ u (Z 0 ω)) P P := fun n ↦
    (hZ_ident n).comp_of_aemeasurable (by
      rw [(hZ_ident n).map_eq]; exact hu_int.aestronglyMeasurable.aemeasurable)
  exact strong_law_ae_real (fun n ω ↦ u (Z n ω)) hu_comp_int hu_indep hu_ident

/-- **Strong law consistency of MPMC-IL self-normalized IS**: for pairwise independent, identically
distributed draws `Z n` from the extended proposal distribution
`(ν.prod μX).withDensity (ENNReal.ofReal ∘ extendedProposalDensity q condPdf)`, the ratio
estimator `ProbabilityTheory.extendedRatioEstimator` converges almost surely as $N \to \infty$ to
the target posterior expectation $\mathbb{E}_\pi[\varphi(\theta)]$. -/
theorem tendsto_ae_extendedRatioEstimator {Ω Θ X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure Ω} {ν : Measure Θ} [SigmaFinite ν]
    {μX : Measure X} [SigmaFinite μX] {prior q : Θ → ℝ} {condPdf : Θ → X → ℝ}
    {Ψ : X → Y → Θ → ℝ} {yobs : Y} {φ : Θ → ℝ} {Z : ℕ → Ω → Θ × X}
    (hZ_indep : Pairwise (Function.onFun (IndepFun · · P) Z))
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P)
    (hZ_law : P.map (Z 0) =
      (ν.prod μX).withDensity fun p ↦ ENNReal.ofReal (extendedProposalDensity q condPdf p))
    (hq_meas : AEMeasurable q ν) (hq_pos : ∀ θ, 0 < q θ)
    (hcond_meas : AEMeasurable (Function.uncurry condPdf) (ν.prod μX))
    (hcond_nn : ∀ θ x, 0 ≤ condPdf θ x)
    (hw_int : Integrable (extendedLikelihoodRatio prior q Ψ yobs) (P.map (Z 0)))
    (hwφ_int : Integrable
      (fun p : Θ × X ↦ extendedLikelihoodRatio prior q Ψ yobs p * φ p.1) (P.map (Z 0)))
    (hev : 0 < marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ extendedRatioEstimator prior q Ψ yobs φ (fun i : Fin (N + 1) ↦ Z i ω)) atTop
      (𝓝 (∫ θ, φ θ * bayesPosteriorDensity ν prior
        (intractableLikelihood μX condPdf Ψ yobs) θ ∂ν)) := by
  let w : Θ × X → ℝ := extendedLikelihoodRatio prior q Ψ yobs
  let wf : Θ × X → ℝ := fun p ↦ w p * φ p.1
  let ρ : Θ × X → ℝ := extendedProposalDensity q condPdf
  have hρ_aem : AEMeasurable ρ (ν.prod μX) := by
    rw [show ρ = fun p : Θ × X ↦ q p.1 * condPdf p.1 p.2 from rfl]
    exact (hq_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul hcond_meas
  have hρ_nn : 0 ≤ᵐ[ν.prod μX] ρ :=
    ae_of_all _ (extendedProposalDensity_nonneg (fun θ ↦ (hq_pos θ).le) hcond_nn)
  have hint_den : Integrable
      (fun p : Θ × X ↦ prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2) (ν.prod μX) := by
    have hw_wd : Integrable w ((ν.prod μX).withDensity fun p ↦ ENNReal.ofReal (ρ p)) := by
      rwa [← hZ_law]
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_aem hρ_nn] at hw_wd
    exact hw_wd.congr (ae_of_all _ fun p ↦ by
      dsimp only; rw [smul_eq_mul, mul_comm]
      exact extendedLikelihoodRatio_mul_extendedProposal_eq (hq_pos p.1).ne')
  have hint_num : Integrable
      (fun p : Θ × X ↦ φ p.1 * (prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2)) (ν.prod μX) := by
    have hwf_wd : Integrable wf ((ν.prod μX).withDensity fun p ↦ ENNReal.ofReal (ρ p)) := by
      rwa [← hZ_law]
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_aem hρ_nn] at hwf_wd
    exact hwf_wd.congr (ae_of_all _ fun p ↦ by
      dsimp only [wf, w, ρ]
      rw [smul_eq_mul, mul_comm (extendedProposalDensity q condPdf p) _, mul_assoc,
        mul_comm (φ p.1) _, ← mul_assoc,
        extendedLikelihoodRatio_mul_extendedProposal_eq (hq_pos p.1).ne', mul_comm])
  have hslln_den := strong_law_ae_comp hZ_indep hZ_ident hw_int
  have hslln_num := strong_law_ae_comp hZ_indep hZ_ident hwφ_int
  have hZ0_aem : AEMeasurable (Z 0) P := (hZ_ident 0).aemeasurable_fst
  have hEw : ∫ ω, w (Z 0 ω) ∂P =
      ∫ p, extendedLikelihoodRatio prior q Ψ yobs p *
        extendedProposalDensity q condPdf p ∂(ν.prod μX) := by
    rw [← integral_map hZ0_aem hw_int.aestronglyMeasurable, hZ_law,
      TauCeti.Probability.integral_withDensity_ofReal hρ_aem hρ_nn]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hEwf : ∫ ω, wf (Z 0 ω) ∂P =
      ∫ p, extendedLikelihoodRatio prior q Ψ yobs p * φ p.1 *
        extendedProposalDensity q condPdf p ∂(ν.prod μX) := by
    rw [← integral_map hZ0_aem hwφ_int.aestronglyMeasurable, hZ_law,
      TauCeti.Probability.integral_withDensity_ofReal hρ_aem hρ_nn]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only [wf, w, ρ]; rw [smul_eq_mul, mul_comm (extendedProposalDensity q condPdf p)])
  have hden_eq_ev :
      ∫ p, extendedLikelihoodRatio prior q Ψ yobs p *
          extendedProposalDensity q condPdf p ∂(ν.prod μX) =
        marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs) := by
    rw [show (fun p : Θ × X ↦
        extendedLikelihoodRatio prior q Ψ yobs p * extendedProposalDensity q condPdf p) =
        fun p ↦ prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2 from
      funext fun p ↦ extendedLikelihoodRatio_mul_extendedProposal_eq (hq_pos p.1).ne']
    exact integral_prod_prior_mul_psi_mul_condPdf hint_den
  have hratio_eq :=
    integral_bayesPosterior_eq_extended_importance_ratio hq_pos hint_num hint_den hev
  have hEw_ne : ∫ ω, w (Z 0 ω) ∂P ≠ 0 := by rw [hEw, hden_eq_ev]; exact hev.ne'
  filter_upwards [hslln_num, hslln_den] with ω hnum hden
  have hdiv : Tendsto
      (fun N ↦
        ((∑ i ∈ Finset.range (N + 1), wf (Z i ω)) / ((N + 1 : ℕ) : ℝ)) /
          ((∑ i ∈ Finset.range (N + 1), w (Z i ω)) / ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 ((∫ ω, wf (Z 0 ω) ∂P) / ∫ ω, w (Z 0 ω) ∂P)) :=
    (hnum.div hden hEw_ne).comp (tendsto_add_atTop_nat 1)
  rw [hEwf, hEw, ← hratio_eq] at hdiv
  refine hdiv.congr fun N ↦ ?_
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hN0,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ wf (Z i ω)) (N + 1),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ w (Z i ω)) (N + 1)]
  exact (extendedRatioEstimator_eq_ratio prior q Ψ yobs φ (fun i : Fin (N + 1) ↦ Z i ω)).symm

/-- **Strong law consistency of the MPMC-IL mixture weight update**: specializing
`ProbabilityTheory.tendsto_ae_extendedRatioEstimator` to the component responsibility
$\varphi(\theta) = f(d \mid \theta, \alpha, q)$, the empirical weight update $\hat\alpha_d^{t+1}$
converges almost surely as $N \to \infty$ to `ProbabilityTheory.emWeightUpdate` under the target
intractable posterior. -/
theorem tendsto_ae_mpmcilWeightUpdate {Ω Θ X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure Ω} {ν : Measure Θ} [SigmaFinite ν]
    {μX : Measure X} [SigmaFinite μX] {D : ℕ} {prior : Θ → ℝ} {α : Fin D → ℝ}
    {qComp : Fin D → Θ → ℝ} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y}
    {Z : ℕ → Ω → Θ × X} (hZ_indep : Pairwise (Function.onFun (IndepFun · · P) Z))
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P)
    (hZ_law : P.map (Z 0) =
      (ν.prod μX).withDensity fun p ↦
        ENNReal.ofReal (extendedProposalDensity (mixtureDensity α qComp) condPdf p))
    (hα : IsProbDist α) (hq_meas : ∀ d', AEMeasurable (qComp d') ν)
    (hq_pos : ∀ d' θ, 0 < qComp d' θ)
    (hcond_meas : AEMeasurable (Function.uncurry condPdf) (ν.prod μX))
    (hcond_nn : ∀ θ x, 0 ≤ condPdf θ x)
    (hw_int : Integrable
      (extendedLikelihoodRatio prior (mixtureDensity α qComp) Ψ yobs) (P.map (Z 0)))
    (hev : 0 < marginalEvidence ν prior (intractableLikelihood μX condPdf Ψ yobs)) (d : Fin D) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ extendedRatioEstimator prior (mixtureDensity α qComp) Ψ yobs
        (fun θ ↦ mixtureResponsibility α qComp θ d) (fun i : Fin (N + 1) ↦ Z i ω))
      atTop
      (𝓝 (emWeightUpdate ν
        (bayesPosteriorDensity ν prior (intractableLikelihood μX condPdf Ψ yobs)) α qComp d)) := by
  have hmix_meas : AEMeasurable (mixtureDensity α qComp) ν := by
    rw [show mixtureDensity α qComp = fun θ ↦ ∑ d' : Fin D, α d' * qComp d' θ from
      funext fun θ ↦ mixtureDensity_apply α qComp θ]
    exact Finset.aemeasurable_fun_sum Finset.univ fun d' _ ↦ aemeasurable_const.mul (hq_meas d')
  have hmix_pos : ∀ θ, 0 < mixtureDensity α qComp θ := fun θ ↦
    mixtureDensity_pos hα fun d' ↦ hq_pos d' θ
  have hresp_aem_ν : AEMeasurable (fun θ ↦ mixtureResponsibility α qComp θ d) ν := by
    rw [show (fun θ ↦ mixtureResponsibility α qComp θ d) =
        fun θ ↦ (α d * qComp d θ) / mixtureDensity α qComp θ from
      funext fun θ ↦ mixtureResponsibility_apply α qComp θ d]
    exact (aemeasurable_const.mul (hq_meas d)).div hmix_meas
  have hresp_aem_law :
      AEMeasurable (fun p : Θ × X ↦ mixtureResponsibility α qComp p.1 d) (P.map (Z 0)) := by
    rw [hZ_law]
    exact (hresp_aem_ν.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hwφ_int : Integrable
      (fun p : Θ × X ↦
        extendedLikelihoodRatio prior (mixtureDensity α qComp) Ψ yobs p *
          mixtureResponsibility α qComp p.1 d) (P.map (Z 0)) := by
    refine hw_int.norm.mono'
      (hw_int.aestronglyMeasurable.mul hresp_aem_law.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (mixtureResponsibility_nonneg hα.nonneg
      fun d' ↦ (hq_pos d' p.1).le)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (mixtureResponsibility_le_one hα.nonneg fun d' ↦ (hq_pos d' p.1).le)
  have hlim := tendsto_ae_extendedRatioEstimator
    (φ := fun θ ↦ mixtureResponsibility α qComp θ d)
    hZ_indep hZ_ident hZ_law hmix_meas hmix_pos hcond_meas hcond_nn hw_int hwφ_int hev
  have hem_eq :
      (∫ θ, mixtureResponsibility α qComp θ d *
          bayesPosteriorDensity ν prior (intractableLikelihood μX condPdf Ψ yobs) θ ∂ν) =
        emWeightUpdate ν
          (bayesPosteriorDensity ν prior (intractableLikelihood μX condPdf Ψ yobs)) α qComp d := by
    rw [emWeightUpdate_apply]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by dsimp only; rw [mul_comm])
  simpa only [hem_eq] using hlim

/-- Almost sure convergence of the Gaussian `ProbabilityTheory.mpmcilStep` weight update
$(mpmcilStep \ldots).weights\, d$ as $N \to \infty$ to `ProbabilityTheory.emWeightUpdate`. -/
theorem tendsto_ae_mpmcilStep_weights {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μX : Measure X} [SigmaFinite μX]
    {p D : ℕ} {prior : EuclideanSpace ℝ (Fin p) → ℝ}
    {condPdf : EuclideanSpace ℝ (Fin p) → X → ℝ} {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ}
    {yobs : Y} {M : GaussianMixtureProposal p D} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin p) × X}
    (hZ_indep : Pairwise (Function.onFun (IndepFun · · P) Z))
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P)
    (hZ_law : P.map (Z 0) =
      (volume.prod μX).withDensity fun q ↦
        ENNReal.ofReal (extendedProposalDensity M.density condPdf q))
    (hα : IsProbDist M.weights) (hη : ∀ d', (M.components d').cov.PosDef)
    (hcond_meas : AEMeasurable (Function.uncurry condPdf) (volume.prod μX))
    (hcond_nn : ∀ θ x, 0 ≤ condPdf θ x)
    (hw_int : Integrable (extendedLikelihoodRatio prior M.density Ψ yobs) (P.map (Z 0)))
    (hev : 0 < marginalEvidence volume prior (intractableLikelihood μX condPdf Ψ yobs))
    (d : Fin D) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (mpmcilStep prior Ψ yobs M (fun i : Fin (N + 1) ↦ Z i ω)).weights d) atTop
      (𝓝 (emWeightUpdate volume
        (bayesPosteriorDensity volume prior (intractableLikelihood μX condPdf Ψ yobs))
        M.weights (fun d' ↦ (M.components d').density) d)) := by
  have hM_eq : M.density = mixtureDensity M.weights (fun d' ↦ (M.components d').density) := by
    rw [GaussianMixtureProposal.density_def, gaussianMixtureDensity_def]
  have hlaw' : P.map (Z 0) =
      (volume.prod μX).withDensity fun q ↦ ENNReal.ofReal
        (extendedProposalDensity (mixtureDensity M.weights fun d' ↦ (M.components d').density)
          condPdf q) := by simpa only [← hM_eq] using hZ_law
  have hw_int' : Integrable
      (extendedLikelihoodRatio prior
        (mixtureDensity M.weights fun d' ↦ (M.components d').density) Ψ yobs)
      (P.map (Z 0)) := by simpa only [← hM_eq] using hw_int
  have hlim := tendsto_ae_mpmcilWeightUpdate hZ_indep hZ_ident hlaw' hα
    (fun d' ↦ (M.components d').measurable_density.aemeasurable)
    (fun d' θ ↦ (M.components d').density_pos (hη d') θ) hcond_meas hcond_nn hw_int' hev d
  simpa only [← hM_eq, ← mpmcilStep_weights_apply] using hlim

end ExtendedEstimatorAndAlg1

/-! ### 4. Compiling Counterexample for Display `\eqref{eq:newwei}` (Line 394) -/

section Line394Counterexample

section LiteralDefs

variable {Θ X Y : Type*} {N : ℕ}

/-- Normalized-weight expression whose denominator summation holds the auxiliary sample $X_{i,t}$
fixed across $n$, evaluating $w(\theta_{n,t}, X_{i,t})$ instead of $w(\theta_{n,t}, X_{n,t})$. -/
noncomputable def literalWeightLine394First (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) (i : Fin N) : ℝ :=
  extendedLikelihoodRatio prior q Ψ yobs (samples i) /
    ∑ n : Fin N, extendedLikelihoodRatio prior q Ψ yobs ((samples n).1, (samples i).2)

/-- Definitional unfolding of `ProbabilityTheory.literalWeightLine394First`. -/
theorem literalWeightLine394First_def (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) :
    literalWeightLine394First prior q Ψ yobs samples = fun i ↦
      extendedLikelihoodRatio prior q Ψ yobs (samples i) /
        ∑ n : Fin N, extendedLikelihoodRatio prior q Ψ yobs ((samples n).1, (samples i).2) := rfl

@[simp, grind =]
theorem literalWeightLine394First_apply (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) (i : Fin N) :
    literalWeightLine394First prior q Ψ yobs samples i =
      extendedLikelihoodRatio prior q Ψ yobs (samples i) /
        ∑ n : Fin N, extendedLikelihoodRatio prior q Ψ yobs ((samples n).1, (samples i).2) := rfl

/-- Normalized-weight expression whose denominator summation evaluates
$\Psi(X_{n,t}; y_{\mathrm{obs}}, \theta_{i,t})$ with the parameter $\theta_{i,t}$ held fixed
across $n$ in place of $\theta_{n,t}$. -/
noncomputable def literalWeightLine394Second (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) (i : Fin N) : ℝ :=
  extendedLikelihoodRatio prior q Ψ yobs (samples i) /
    ∑ n : Fin N, (prior (samples n).1 * Ψ (samples n).2 yobs (samples i).1 / q (samples n).1)

/-- Definitional unfolding of `ProbabilityTheory.literalWeightLine394Second`. -/
theorem literalWeightLine394Second_def (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) :
    literalWeightLine394Second prior q Ψ yobs samples = fun i ↦
      extendedLikelihoodRatio prior q Ψ yobs (samples i) /
        ∑ n : Fin N,
          (prior (samples n).1 * Ψ (samples n).2 yobs (samples i).1 / q (samples n).1) := rfl

@[simp, grind =]
theorem literalWeightLine394Second_apply (prior q : Θ → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y)
    (samples : Fin N → Θ × X) (i : Fin N) :
    literalWeightLine394Second prior q Ψ yobs samples i =
      extendedLikelihoodRatio prior q Ψ yobs (samples i) /
        ∑ n : Fin N,
          (prior (samples n).1 * Ψ (samples n).2 yobs (samples i).1 / q (samples n).1) := rfl

end LiteralDefs

/-- Explicit positive-density witness showing that both mismatched-subscript normalized weight
formulas (`literalWeightLine394First` and `literalWeightLine394Second`) satisfy all positivity and
unit-integral assumptions on densities yet fail to sum to $1$, differ from each other, and yield
distinct weighted averages from the self-normalized ratio estimator. -/
theorem counterexample_line394_literal_weights :
    ∃ (prior q : ℝ → ℝ) (condPdf : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ) (yobs : ℝ)
      (samples : Fin 2 → ℝ × ℝ) (φ : ℝ → ℝ),
      Measurable prior ∧ (∀ θ, 0 < prior θ) ∧ (∫ θ, prior θ = 1) ∧
      Measurable q ∧ (∀ θ, 0 < q θ) ∧ (∫ θ, q θ = 1) ∧
      Measurable (Function.uncurry condPdf) ∧
      (∀ θ x, 0 < condPdf θ x) ∧ (∀ θ, ∫ x, condPdf θ x = 1) ∧
      (∀ x y θ, 0 < Ψ x y θ) ∧
      0 < marginalEvidence volume prior (intractableLikelihood volume condPdf Ψ yobs) ∧
      (∑ i : Fin 2, literalWeightLine394First prior q Ψ yobs samples i ≠ 1) ∧
      (∑ i : Fin 2, literalWeightLine394Second prior q Ψ yobs samples i ≠ 1) ∧
      (literalWeightLine394First prior q Ψ yobs samples ≠
        literalWeightLine394Second prior q Ψ yobs samples) ∧
      (∑ i : Fin 2, literalWeightLine394First prior q Ψ yobs samples i * φ (samples i).1 ≠
        (∑ i : Fin 2, extendedLikelihoodRatio prior q Ψ yobs (samples i) * φ (samples i).1) /
          ∑ i : Fin 2, extendedLikelihoodRatio prior q Ψ yobs (samples i)) ∧
      (∑ i : Fin 2, literalWeightLine394Second prior q Ψ yobs samples i * φ (samples i).1 ≠
        (∑ i : Fin 2, extendedLikelihoodRatio prior q Ψ yobs (samples i) * φ (samples i).1) /
          ∑ i : Fin 2, extendedLikelihoodRatio prior q Ψ yobs (samples i)) := by
  let prior : ℝ → ℝ := gaussianPDFReal 0 1
  let q : ℝ → ℝ := gaussianPDFReal 0 1
  let condPdf : ℝ → ℝ → ℝ := fun _ x ↦ gaussianPDFReal 0 1 x
  let Ψ : ℝ → ℝ → ℝ → ℝ := fun x y θ ↦ (1 + x ^ 2 + 2 * (θ - y) ^ 2)⁻¹
  let yobs : ℝ := 0
  let samples : Fin 2 → ℝ × ℝ :=
    fun i ↦ if i = 0 then ((0 : ℝ), (0 : ℝ)) else ((1 : ℝ), (1 : ℝ))
  let φ : ℝ → ℝ := id
  have hprior_meas : Measurable prior := measurable_gaussianPDFReal 0 1
  have hprior_pos : ∀ θ, 0 < prior θ := fun θ ↦ gaussianPDFReal_pos 0 1 θ one_ne_zero
  have hprior_one : ∫ θ, prior θ = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hcond_meas : Measurable (Function.uncurry condPdf) :=
    (measurable_gaussianPDFReal 0 1).comp measurable_snd
  have hcond_pos : ∀ θ x, 0 < condPdf θ x := fun _ x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hcond_one : ∀ θ, ∫ x, condPdf θ x = 1 :=
    fun _ ↦ integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hΨ_pos : ∀ x y θ, 0 < Ψ x y θ := fun x y θ ↦ by dsimp only [Ψ]; positivity
  have hΨ_le_one : ∀ x y θ, Ψ x y θ ≤ 1 := fun x y θ ↦ by
    dsimp only [Ψ]; refine inv_le_one_of_one_le₀ ?_
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hθ2 : 0 ≤ 2 * (θ - y) ^ 2 := by positivity
    linarith
  let F : ℝ × ℝ → ℝ := fun p ↦ prior p.1 * Ψ p.2 yobs p.1 * condPdf p.1 p.2
  have hF_pos : ∀ p, 0 < F p := fun p ↦
    mul_pos (mul_pos (hprior_pos p.1) (hΨ_pos p.2 yobs p.1)) (hcond_pos p.1 p.2)
  have hΨ_cont : Continuous (fun p : ℝ × ℝ ↦ Ψ p.2 yobs p.1) := by
    refine Continuous.inv₀ ?_ (fun p ↦ by positivity)
    exact (continuous_const.add (continuous_snd.pow 2)).add
      (continuous_const.mul ((continuous_fst.sub continuous_const).pow 2))
  have hF_meas : Measurable F :=
    ((hprior_meas.comp measurable_fst).mul hΨ_cont.measurable).mul (hcond_meas.comp measurable_id)
  have hprod_int :
      Integrable (fun p : ℝ × ℝ ↦ prior p.1 * condPdf p.1 p.2) (volume.prod volume) :=
    (integrable_of_integral_eq_one hprior_one).mul_prod
      (integrable_of_integral_eq_one (hcond_one 0))
  have hF_int : Integrable F (volume.prod volume) := by
    refine hprod_int.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hF_pos p).le]
    calc
      F p = (prior p.1 * condPdf p.1 p.2) * Ψ p.2 yobs p.1 := by dsimp only [F]; ring
      _ ≤ (prior p.1 * condPdf p.1 p.2) * 1 :=
        mul_le_mul_of_nonneg_left (hΨ_le_one p.2 yobs p.1)
          (mul_nonneg (hprior_pos p.1).le (hcond_pos p.1 p.2).le)
      _ = prior p.1 * condPdf p.1 p.2 := mul_one _
  have hF_int_pos : 0 < ∫ p, F p ∂(volume.prod volume) := by
    refine lt_of_le_of_ne (integral_nonneg fun p ↦ (hF_pos p).le) (fun h0 ↦ ?_)
    have hae : F =ᵐ[volume.prod volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun p ↦ (hF_pos p).le) hF_int).mp h0.symm
    have hzero_set : (volume.prod volume) {p : ℝ × ℝ | ¬ F p = 0} = 0 := ae_iff.mp hae
    have huniv : {p : ℝ × ℝ | ¬ F p = 0} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun p ↦ (hF_pos p).ne'
    have hne : (volume.prod volume : Measure (ℝ × ℝ)) Set.univ ≠ 0 := by simp
    rw [huniv] at hzero_set
    exact hne hzero_set
  have hev_pos :
      0 < marginalEvidence volume prior (intractableLikelihood volume condPdf Ψ yobs) := by
    rwa [integral_prod_prior_mul_psi_mul_condPdf hF_int] at hF_int_pos
  have hratio_div : ∀ a b : ℝ, prior a * b / q a = b := fun a b ↦ by
    dsimp only [prior, q]; rw [mul_div_cancel_left₀ _ (hprior_pos a).ne']
  have hratio_pt : ∀ p : ℝ × ℝ, extendedLikelihoodRatio prior q Ψ yobs p = Ψ p.2 yobs p.1 :=
    fun p ↦ by rw [extendedLikelihoodRatio_apply, hratio_div]
  refine ⟨prior, q, condPdf, Ψ, yobs, samples, φ,
    hprior_meas, hprior_pos, hprior_one, hprior_meas, hprior_pos, hprior_one,
    hcond_meas, hcond_pos, hcond_one, hΨ_pos, hev_pos, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [literalWeightLine394First_apply, hratio_pt, Fin.sum_univ_two, samples, Ψ, yobs]
    norm_num
  · simp only [literalWeightLine394Second_apply, hratio_pt, hratio_div, Fin.sum_univ_two, samples,
      Ψ, yobs]
    norm_num
  · intro hfun
    have h0 := congrFun hfun 0
    simp only [literalWeightLine394First_apply, literalWeightLine394Second_apply, hratio_pt,
      hratio_div, Fin.sum_univ_two, samples, Ψ, yobs] at h0
    norm_num at h0
  · simp only [literalWeightLine394First_apply, hratio_pt, Fin.sum_univ_two, samples, φ, id_eq,
      Ψ, yobs]
    norm_num
  · simp only [literalWeightLine394Second_apply, hratio_pt, hratio_div, Fin.sum_univ_two, samples,
      φ, id_eq, Ψ, yobs]
    norm_num

end Line394Counterexample

end Papers.arxiv_2112_00420
