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

public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2112_15216.BayesianFiltering

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Adaptive Sequential Tempering, Particle Resampling, and Jittering Metropolis–Hastings

Adaptive sequential tempering, multinomial resampling, orthogonal Gaussian noise jittering,
Metropolis–Hastings sample regeneration, and partial spatial subgrid observation projections for
nonlinear Bayesian data assimilation in `arXiv:2112.15216v1`:

1. **Sequential tempering bridges and incremental Boltzmann–Gibbs flows**: boundary identities at
   $\phi = 0$ and $\phi = 1$ (and along any `IsTemperingSchedule`), probability-measure preservation
   and setwise ratio formula for `temperedPosterior`, the incremental step identity tilting
   $\pi^{\phi_1}$ by `intermediateLikelihoodFactor` into $\pi^{\phi_2}$, and the recursive flow
   `temperedBridgeFlow` recovering `boltzmannGibbs g p` and `assimilationStep K g π`.
2. **Normalized tempered particle weights, adaptive Effective Sample Size selection, and
   multinomial resampling**: incremental weights `temperedParticleWeights`, empirical
   Boltzmann–Gibbs reweighting of `uniformParticleMeasure`, Euclidean $\ell^2$-norm identities and
   continuity for `effectiveSampleSize`, Intermediate Value Theorem existence of an adaptive
   intermediate temperature $\phi' \in (1 - \phi, 1)$ achieving $N_{\mathrm{thresh}} \in
   (\mathrm{ESS}(\phi), N)$, and the product resampling law `particleResamplingLaw` with its
   unbiased expectation identity.
3. **Orthogonal Gaussian noise jittering and Metropolis–Hastings sample regeneration**: noise
   perturbation `jitterNoise` and trajectory step `jitteredTrajectoryStep`, bridges to
   `pcnProposalMap`, Banach-space proposal kernel `jitterProposalKernel` with centered Gaussian
   reversibility, invariance, and law preservation for independent Gaussian pairs, and the tempered
   Metropolis–Hastings kernel `jitterMHKernel` with detailed balance, stationarity on
   `temperedPosterior`, and pushforward posterior invariance in state space.
4. **Partial subgrid observation projections and 50-particle $\mathbb{R}^3$ verification**:
   coordinate-extracting continuous linear observation operators `subgridObsOp` with 1D Gaussian
   likelihood factorization, quadratic innovation monotonicity, and likelihood concentration under
   subgrid refinement, followed by a joint 50-particle $\mathbb{R}^3$ instantiation at
   $\rho = 99 / 100$.

## Main declarations

In `ProbabilityTheory`:
- Tempering bridges: `temperedPosterior_zero`, `temperedPosterior_one`,
  `temperedPosterior_schedule_zero`, `temperedPosterior_schedule_last`,
  `isProbabilityMeasure_temperedPosterior`, `temperedPosterior_measureReal_apply`,
  `boltzmannGibbs_intermediateLikelihoodFactor_temperedPosterior`, `temperedBridgeFlow`,
  `temperedBridgeFlow_eq_temperedPosterior`, `temperedBridgeFlow_schedule_eq_temperedPosterior`,
  `temperedBridgeFlow_schedule_last`, `temperedBridgeFlow_forecastPrior_schedule_last`.
- Tempered weights, ESS, and resampling: `temperedParticleWeights`,
  `isProbDist_temperedParticleWeights`, `temperedParticleWeights_zero`,
  `boltzmannGibbs_intermediateLikelihoodFactor_uniformParticleMeasure`,
  `effectiveSampleSize_eq_inv_norm_sq`, `inv_norm_toLp_eq_sqrt_effectiveSampleSize`,
  `effectiveSampleSize_temperedParticleWeights_zero`,
  `continuous_effectiveSampleSize_temperedParticleWeights`, `exists_adaptive_tempering_step`,
  `particleResamplingLaw`, `isProbabilityMeasure_particleResamplingLaw`,
  `integral_measureEval_uniformParticleMeasure_resamplingLaw`.
- Jittering and Metropolis–Hastings regeneration: `jitterNoise`, `jitteredTrajectoryStep`,
  `jitterNoise_eq_pcnProposalMap_swap`, `jitterNoise_eq_pcnProposalMap_of_mem_Icc`,
  `jitterProposalKernel`, `instIsMarkovKernelJitterProposalKernel`,
  `isReversible_jitterProposalKernel`, `invariant_jitterProposalKernel`, `hasLaw_jitterNoise`,
  `hasLaw_jitteredTrajectoryStep`, `jitterMHKernel`, `isMarkovKernel_jitterMHKernel`,
  `isReversible_jitterMHKernel_temperedPosterior`, `invariant_jitterMHKernel_temperedPosterior`,
  `map_temperedPosterior_noise_eq`, `map_jitterMHKernel_comp_temperedPosterior_eq`.
- Subgrid projections and intended-domain verification: `subgridObsOp`,
  `obsLikelihood_subgridObsOp_eq_prod`, `norm_sq_subgridObsOp_mono`,
  `obsLikelihood_subgridObsOp_anti`, `nonvacuous_tempering_jittering_fin50_fin3`.

## Source correspondence

- `arXiv:2112.15216v1`, Section 2 ("The Algorithm") and `\label{recursionformula}`:
  `temperedPosterior_zero`, `temperedPosterior_one`, `temperedPosterior_schedule_zero`,
  `temperedPosterior_schedule_last`, `isProbabilityMeasure_temperedPosterior`,
  `temperedPosterior_measureReal_apply`,
  `boltzmannGibbs_intermediateLikelihoodFactor_temperedPosterior`, `temperedBridgeFlow`,
  `temperedBridgeFlow_eq_temperedPosterior`, `temperedBridgeFlow_schedule_last`,
  `temperedBridgeFlow_forecastPrior_schedule_last`, `temperedParticleWeights`,
  `boltzmannGibbs_intermediateLikelihoodFactor_uniformParticleMeasure`,
  `effectiveSampleSize_eq_inv_norm_sq`, `inv_norm_toLp_eq_sqrt_effectiveSampleSize`,
  `continuous_effectiveSampleSize_temperedParticleWeights`, `exists_adaptive_tempering_step`,
  `particleResamplingLaw`, `integral_measureEval_uniformParticleMeasure_resamplingLaw`.
- `arXiv:2112.15216v1`, Section 2 (`\label{rhoeqn}`) and Section 3.1 ($\rho = 0.99$):
  `jitterNoise`, `jitteredTrajectoryStep`, `jitterNoise_eq_pcnProposalMap_swap`,
  `jitterNoise_eq_pcnProposalMap_of_mem_Icc`, `jitterProposalKernel`,
  `isReversible_jitterProposalKernel`, `invariant_jitterProposalKernel`, `hasLaw_jitterNoise`,
  `hasLaw_jitteredTrajectoryStep`, `jitterMHKernel`, `isMarkovKernel_jitterMHKernel`,
  `isReversible_jitterMHKernel_temperedPosterior`, `invariant_jitterMHKernel_temperedPosterior`,
  `map_temperedPosterior_noise_eq`, `map_jitterMHKernel_comp_temperedPosterior_eq`.
- `arXiv:2112.15216v1`, Section 4.2 and Section 5 (partial grid-point observations and 50-particle
  ensemble experiments): `subgridObsOp`, `obsLikelihood_subgridObsOp_eq_prod`,
  `norm_sq_subgridObsOp_mono`, `obsLikelihood_subgridObsOp_anti`,
  `nonvacuous_tempering_jittering_fin50_fin3`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_15216

/-! ### Part 1: Sequential tempering bridge and incremental Boltzmann–Gibbs semigroup -/

section TemperingBridge

variable {E : Type*} [MeasurableSpace E]

/-- At inverse temperature $\phi = 0$, `ProbabilityTheory.temperedPosterior` leaves any prior
probability measure $p$ unchanged. -/
theorem temperedPosterior_zero (g : E → ℝ) (p : Measure E)
    [IsProbabilityMeasure p] : temperedPosterior g 0 p = p := by
  rw [temperedPosterior_apply, show (fun x : E ↦ (g x) ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) from
    funext fun x ↦ Real.rpow_zero (g x)]
  exact boltzmannGibbs_const zero_lt_one p

/-- At unit inverse temperature $\phi = 1$, `ProbabilityTheory.temperedPosterior` recovers the
full Boltzmann–Gibbs posterior `boltzmannGibbs g p`. -/
theorem temperedPosterior_one (g : E → ℝ) (p : Measure E) :
    temperedPosterior g 1 p = boltzmannGibbs g p := by
  rw [temperedPosterior_apply, show (fun x : E ↦ (g x) ^ (1 : ℝ)) = g from
    funext fun x ↦ Real.rpow_one (g x)]

/-- Initial boundary identity along any $R$-step tempering schedule (`IsTemperingSchedule R φ`). -/
theorem temperedPosterior_schedule_zero {R : ℕ} {φ : Fin (R + 1) → ℝ}
    (hφ : IsTemperingSchedule R φ) (g : E → ℝ) (p : Measure E) [IsProbabilityMeasure p] :
    temperedPosterior g (φ 0) p = p := by
  rw [(isTemperingSchedule_iff R φ).mp hφ |>.1, temperedPosterior_zero]

/-- Terminal boundary identity along any $R$-step tempering schedule (`IsTemperingSchedule R φ`). -/
theorem temperedPosterior_schedule_last {R : ℕ} {φ : Fin (R + 1) → ℝ}
    (hφ : IsTemperingSchedule R φ) (g : E → ℝ) (p : Measure E) :
    temperedPosterior g (φ (Fin.last R)) p = boltzmannGibbs g p := by
  rw [(isTemperingSchedule_iff R φ).mp hφ |>.2.1, temperedPosterior_one]

private lemma isBoundedMeasurable_rpow_of_le_one {g : E → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1) {φ : ℝ} (hφ : 0 ≤ φ) :
    IsBoundedMeasurable (fun x ↦ (g x) ^ φ) :=
  ⟨hg_meas.pow_const φ, 1, fun x ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hg_pos x) φ)]
    exact Real.rpow_le_one (hg_pos x).le (hg_le x) hφ⟩

private lemma measureEval_rpow_pos {g : E → ℝ} (p : Measure E) [IsProbabilityMeasure p]
    (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1) {φ : ℝ}
    (hφ : 0 ≤ φ) : 0 < measureEval p (fun x ↦ (g x) ^ φ) := by
  have hbm := isBoundedMeasurable_rpow_of_le_one hg_meas hg_pos hg_le hφ
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg
    (fun x ↦ (Real.rpow_pos_of_pos (hg_pos x) φ).le) hbm.integrable_finite).mpr ?_
  rw [show Function.support (fun x ↦ (g x) ^ φ) = Set.univ from
    Set.eq_univ_of_forall fun x ↦ (Real.rpow_pos_of_pos (hg_pos x) φ).ne', measure_univ]
  exact zero_lt_one

/-- For any probability measure $p$, measurable likelihood $g : E \to (0, 1]$, and $\phi \ge 0$,
`temperedPosterior g φ p` is a probability measure. -/
theorem isProbabilityMeasure_temperedPosterior (p : Measure E) [IsProbabilityMeasure p]
    {g : E → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1)
    {φ : ℝ} (hφ : 0 ≤ φ) : IsProbabilityMeasure (temperedPosterior g φ p) := by
  rw [temperedPosterior_apply]
  exact isProbabilityMeasure_boltzmannGibbs (fun x ↦ (Real.rpow_pos_of_pos (hg_pos x) φ).le)
    (isBoundedMeasurable_rpow_of_le_one hg_meas hg_pos hg_le hφ).integrable_finite
    (measureEval_rpow_pos p hg_meas hg_pos hg_le hφ)

/-- Setwise integral-ratio representation of `ProbabilityTheory.temperedPosterior`: for any
probability measure $p$, measurable likelihood $g : E \to (0, 1]$, $\phi \ge 0$, and measurable
$B \subseteq E$, $(\pi^\phi)(B) = \bigl(\int_B g(x)^\phi\,p(\mathrm{d}x)\bigr) \big/
\bigl(\int_E g(x)^\phi\,p(\mathrm{d}x)\bigr)$. -/
theorem temperedPosterior_measureReal_apply (p : Measure E) [IsProbabilityMeasure p]
    {g : E → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1)
    {φ : ℝ} (hφ : 0 ≤ φ) {B : Set E} (hB : MeasurableSet B) :
    (temperedPosterior g φ p).real B = (∫ x in B, (g x) ^ φ ∂p) / ∫ x, (g x) ^ φ ∂p := by
  rw [temperedPosterior_apply, ← measureEval_apply]
  exact boltzmannGibbs_measureReal_apply (fun x ↦ (Real.rpow_pos_of_pos (hg_pos x) φ).le)
    (isBoundedMeasurable_rpow_of_le_one hg_meas hg_pos hg_le hφ).integrable_finite
    (measureEval_rpow_pos p hg_meas hg_pos hg_le hφ) hB

private lemma boltzmannGibbs_comp_of_pos {G₁ G₂ : E → ℝ} {p : Measure E}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_nn : ∀ x, 0 ≤ G₁ x) (hpos₁ : 0 < measureEval p G₁)
    (hpos₁₂ : 0 < measureEval p (fun x ↦ G₁ x * G₂ x)) :
    boltzmannGibbs G₂ (boltzmannGibbs G₁ p) = boltzmannGibbs (fun x ↦ G₁ x * G₂ x) p := by
  have heval₂ : measureEval (boltzmannGibbs G₁ p) G₂ =
      measureEval p (fun x ↦ G₁ x * G₂ x) / measureEval p G₁ :=
    measureEval_boltzmannGibbs hG₁_meas hG₁_nn hpos₁ G₂
  have hpos₂ : 0 < measureEval (boltzmannGibbs G₁ p) G₂ := heval₂ ▸ div_pos hpos₁₂ hpos₁
  rw [boltzmannGibbs_of_pos hpos₂, heval₂, boltzmannGibbs_of_pos hpos₁,
    boltzmannGibbs_of_pos hpos₁₂]
  ext B hB
  rw [smul_apply, smul_apply, withDensity_apply _ hB, withDensity_apply _ hB,
    Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_withDensity_eq_setLIntegral_mul p hG₁_meas.ennreal_ofReal
      hG₂_meas.ennreal_ofReal hB,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  · rw [ENNReal.ofReal_div_of_pos hpos₁,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.mpr hpos₁).ne'),
      div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos₁).ne' ENNReal.ofReal_ne_top, one_mul]
  · exact setLIntegral_congr_fun hB fun x _ ↦ by rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hG₁_nn x)]

/-- **Incremental Tempering Semigroup Identity**: tilting `temperedPosterior g φ₁ p` by
`intermediateLikelihoodFactor g φ₁ φ₂` ($x \mapsto g(x)^{\phi_2 - \phi_1}$) for
$0 \le \phi_1 \le \phi_2$ produces `temperedPosterior g φ₂ p`. -/
theorem boltzmannGibbs_intermediateLikelihoodFactor_temperedPosterior
    (p : Measure E) [IsProbabilityMeasure p] {g : E → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1) {φ₁ φ₂ : ℝ} (hφ₁ : 0 ≤ φ₁)
    (hφ₁₂ : φ₁ ≤ φ₂) :
    boltzmannGibbs (intermediateLikelihoodFactor g φ₁ φ₂) (temperedPosterior g φ₁ p) =
      temperedPosterior g φ₂ p := by
  have hprod : (fun x ↦ (g x) ^ φ₁ * intermediateLikelihoodFactor g φ₁ φ₂ x) =
      fun x ↦ (g x) ^ φ₂ := funext fun x ↦ by
    rw [intermediateLikelihoodFactor_apply, ← Real.rpow_add (hg_pos x), add_sub_cancel]
  rw [temperedPosterior_apply, temperedPosterior_apply, intermediateLikelihoodFactor_def]
  have hcomp := boltzmannGibbs_comp_of_pos (p := p)
    (G₁ := fun x ↦ (g x) ^ φ₁) (G₂ := fun x ↦ (g x) ^ (φ₂ - φ₁))
    (hg_meas.pow_const φ₁) (hg_meas.pow_const (φ₂ - φ₁))
    (fun x ↦ (Real.rpow_pos_of_pos (hg_pos x) φ₁).le)
    (measureEval_rpow_pos p hg_meas hg_pos hg_le hφ₁)
    (by change 0 < measureEval p (fun x ↦ (g x) ^ φ₁ * intermediateLikelihoodFactor g φ₁ φ₂ x)
        rw [hprod]; exact measureEval_rpow_pos p hg_meas hg_pos hg_le (hφ₁.trans hφ₁₂))
  change boltzmannGibbs (fun x ↦ (g x) ^ (φ₂ - φ₁)) (boltzmannGibbs (fun x ↦ (g x) ^ φ₁) p) = _
  rw [hcomp]
  change boltzmannGibbs (fun x ↦ (g x) ^ φ₁ * intermediateLikelihoodFactor g φ₁ φ₂ x) p = _
  rw [hprod]

/-- Multi-step sequential tempering bridge flow starting at prior measure $p$ and iteratively
applying `boltzmannGibbs (intermediateLikelihoodFactor g (φ k) (φ (k + 1)))` along
$\phi : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def temperedBridgeFlow (g : E → ℝ) (φ : ℕ → ℝ) (p : Measure E) : ℕ → Measure E
  | 0 => p
  | k + 1 => boltzmannGibbs (intermediateLikelihoodFactor g (φ k) (φ (k + 1)))
      (temperedBridgeFlow g φ p k)
@[simp, grind =] lemma temperedBridgeFlow_zero (g : E → ℝ) (φ : ℕ → ℝ) (p : Measure E) :
    temperedBridgeFlow g φ p 0 = p := rfl
@[simp, grind =] lemma temperedBridgeFlow_succ (g : E → ℝ) (φ : ℕ → ℝ) (p : Measure E) (k : ℕ) :
    temperedBridgeFlow g φ p (k + 1) =
      boltzmannGibbs (intermediateLikelihoodFactor g (φ k) (φ (k + 1)))
        (temperedBridgeFlow g φ p k) := rfl

/-- Along any monotone inverse-temperature sequence $\phi : \mathbb{N} \to \mathbb{R}$ starting at
$\phi_0 = 0$, step $k$ of `temperedBridgeFlow` equals `temperedPosterior g (φ k) p`. -/
theorem temperedBridgeFlow_eq_temperedPosterior (p : Measure E) [IsProbabilityMeasure p]
    {g : E → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1)
    {φ : ℕ → ℝ} (hφ₀ : φ 0 = 0) (hφ_mono : Monotone φ) (k : ℕ) :
    temperedBridgeFlow g φ p k = temperedPosterior g (φ k) p := by
  induction k with
  | zero => rw [temperedBridgeFlow_zero, hφ₀, temperedPosterior_zero]
  | succ n ih =>
    rw [temperedBridgeFlow_succ, ih]
    exact boltzmannGibbs_intermediateLikelihoodFactor_temperedPosterior p hg_meas hg_pos hg_le
      (hφ₀ ▸ hφ_mono (Nat.zero_le n)) (hφ_mono (Nat.le_succ n))

/-- Along any $R$-step schedule $\phi : \mathrm{Fin}(R + 1) \to \mathbb{R}$
(`IsTemperingSchedule R φ`), extending $\phi$ by clamping at $R$ makes step $r$ of
`temperedBridgeFlow` equal to `temperedPosterior g (φ r) p`. -/
theorem temperedBridgeFlow_schedule_eq_temperedPosterior {R : ℕ} {φ : Fin (R + 1) → ℝ}
    (hφ : IsTemperingSchedule R φ) (p : Measure E) [IsProbabilityMeasure p]
    {g : E → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1)
    (r : Fin (R + 1)) :
    temperedBridgeFlow g (fun k ↦ φ ⟨min k R, Nat.lt_succ_of_le (Nat.min_le_right k R)⟩) p r.1 =
      temperedPosterior g (φ r) p := by
  rcases (isTemperingSchedule_iff R φ).mp hφ with ⟨h0, _, hstrict⟩
  have hmono : Monotone (fun k ↦ φ ⟨min k R, Nat.lt_succ_of_le (Nat.min_le_right k R)⟩) :=
    fun _ _ hab ↦ hstrict.monotone (Fin.le_iff_val_le_val.mpr (min_le_min_right R hab))
  have hzero : φ ⟨min 0 R, Nat.lt_succ_of_le (Nat.min_le_right 0 R)⟩ = 0 := by
    simpa only [Nat.zero_min, Fin.mk_zero] using h0
  rw [temperedBridgeFlow_eq_temperedPosterior p hg_meas hg_pos hg_le hzero hmono r.1,
    show (⟨min r.1 R, Nat.lt_succ_of_le (Nat.min_le_right r.1 R)⟩ : Fin (R + 1)) = r from
      Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ r.2))]

/-- Terminal posterior recovery along any $R$-step tempering schedule: after $R$ incremental
Boltzmann–Gibbs steps, `temperedBridgeFlow` recovers `boltzmannGibbs g p`. -/
theorem temperedBridgeFlow_schedule_last {R : ℕ} {φ : Fin (R + 1) → ℝ}
    (hφ : IsTemperingSchedule R φ) (p : Measure E) [IsProbabilityMeasure p]
    {g : E → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1) :
    temperedBridgeFlow g (fun k ↦ φ ⟨min k R, Nat.lt_succ_of_le (Nat.min_le_right k R)⟩) p R =
      boltzmannGibbs g p := by
  simpa only [Fin.val_last, temperedPosterior_schedule_last hφ g p] using
    temperedBridgeFlow_schedule_eq_temperedPosterior hφ p hg_meas hg_pos hg_le (Fin.last R)

/-- Starting from `forecastPrior K π`, running $R$ steps of `temperedBridgeFlow` along any $R$-step
schedule recovers `assimilationStep K g π`. -/
theorem temperedBridgeFlow_forecastPrior_schedule_last {R : ℕ} {φ : Fin (R + 1) → ℝ}
    (hφ : IsTemperingSchedule R φ) (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π]
    {g : E → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (hg_le : ∀ x, g x ≤ 1) :
    temperedBridgeFlow g (fun k ↦ φ ⟨min k R, Nat.lt_succ_of_le (Nat.min_le_right k R)⟩)
        (forecastPrior K π) R = assimilationStep K g π := by
  have : IsProbabilityMeasure (forecastPrior K π) := by rw [forecastPrior_apply]; infer_instance
  rw [temperedBridgeFlow_schedule_last hφ (forecastPrior K π) hg_meas hg_pos hg_le,
    assimilationStep_apply, forecastPrior_apply]

end TemperingBridge

/-! ### Part 2: Tempered particle weights, adaptive ESS selection, and multinomial resampling -/

section TemperedWeightsAndResampling

/-- Normalized incremental tempered importance weights
$w^\ell(\Delta\phi, \mathbf{x}) = g(x^\ell)^{\Delta\phi} \big/
\sum_{k \in \mathrm{Fin}\,N} g(x^k)^{\Delta\phi}$. -/
noncomputable def temperedParticleWeights {N : ℕ} {E : Type*} (g : E → ℝ) (Δφ : ℝ)
    (x : Fin N → E) : Fin N → ℝ :=
  normalizeWeights (fun ℓ ↦ (g (x ℓ)) ^ Δφ)
/-- Definitional unfolding of `ProbabilityTheory.temperedParticleWeights`. -/
lemma temperedParticleWeights_def {N : ℕ} {E : Type*} (g : E → ℝ) (Δφ : ℝ) (x : Fin N → E) :
    temperedParticleWeights g Δφ x = normalizeWeights (fun ℓ ↦ (g (x ℓ)) ^ Δφ) := rfl
@[simp, grind =]
lemma temperedParticleWeights_apply {N : ℕ} {E : Type*} (g : E → ℝ) (Δφ : ℝ) (x : Fin N → E)
    (ℓ : Fin N) :
    temperedParticleWeights g Δφ x ℓ = (g (x ℓ)) ^ Δφ / ∑ k : Fin N, (g (x k)) ^ Δφ :=
  normalizeWeights_apply _ ℓ

/-- Whenever $N > 0$ and $g(x^\ell) > 0$ for every $\ell$, `temperedParticleWeights g Δφ x` forms a
probability distribution on `Fin N` (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_temperedParticleWeights {N : ℕ} {E : Type*} (hN : 0 < N) {g : E → ℝ}
    {x : Fin N → E} (hg_pos : ∀ ℓ, 0 < g (x ℓ)) (Δφ : ℝ) :
    IsProbDist (temperedParticleWeights g Δφ x) := by
  rw [temperedParticleWeights_def]
  exact isProbDist_normalizeWeights (fun ℓ ↦ (Real.rpow_pos_of_pos (hg_pos ℓ) Δφ).le)
    ⟨⟨0, hN⟩, Real.rpow_pos_of_pos (hg_pos ⟨0, hN⟩) Δφ⟩

/-- At $\Delta\phi = 0$, `temperedParticleWeights g 0 x` reduces to equal weights $1 / N$. -/
@[simp, grind =]
theorem temperedParticleWeights_zero {N : ℕ} {E : Type*} (g : E → ℝ) (x : Fin N → E) :
    temperedParticleWeights g 0 x = fun _ ↦ (N : ℝ)⁻¹ := by
  ext ℓ; rw [temperedParticleWeights_apply]
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_div]

/-- Empirical incremental tempering identity: applying `boltzmannGibbs` with
`intermediateLikelihoodFactor g φ₁ φ₂` to `uniformParticleMeasure x` ($N > 0$) produces
`particleMeasure (temperedParticleWeights g (φ₂ - φ₁) x) x`. -/
theorem boltzmannGibbs_intermediateLikelihoodFactor_uniformParticleMeasure {N : ℕ} {E : Type*}
    [MeasurableSpace E] (hN : 0 < N) {g : E → ℝ} (hg_meas : Measurable g) {x : Fin N → E}
    (hg_pos : ∀ ℓ, 0 < g (x ℓ)) (φ₁ φ₂ : ℝ) :
    boltzmannGibbs (intermediateLikelihoodFactor g φ₁ φ₂) (uniformParticleMeasure x) =
      particleMeasure (temperedParticleWeights g (φ₂ - φ₁) x) x := by
  have hmeas_inc : Measurable (intermediateLikelihoodFactor g φ₁ φ₂) := by
    rw [intermediateLikelihoodFactor_def]; exact hg_meas.pow_const (φ₂ - φ₁)
  have hpos_inc : ∀ ℓ, 0 < intermediateLikelihoodFactor g φ₁ φ₂ (x ℓ) := fun ℓ ↦ by
    rw [intermediateLikelihoodFactor_apply]; exact Real.rpow_pos_of_pos (hg_pos ℓ) (φ₂ - φ₁)
  rw [boltzmannGibbs_uniformParticleMeasure hN hmeas_inc hpos_inc, temperedParticleWeights_def]
  rfl

/-- Euclidean $\ell^2$-norm squared representation of Kong's Effective Sample Size:
$\mathrm{ESS}(w) = \bigl(\|w\|_{\ell^2}^2\bigr)^{-1}$. -/
theorem effectiveSampleSize_eq_inv_norm_sq {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    effectiveSampleSize w = (‖WithLp.toLp 2 w‖ ^ 2)⁻¹ := by
  rw [effectiveSampleSize_apply, EuclideanSpace.real_norm_sq_eq]

/-- Relation between the reciprocal Euclidean $\ell^2$-norm $\|w\|_{\ell^2}^{-1}$ and Kong's
`effectiveSampleSize`: $\|w\|_{\ell^2}^{-1} = \sqrt{\mathrm{ESS}(w)}$. -/
theorem inv_norm_toLp_eq_sqrt_effectiveSampleSize {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    (‖WithLp.toLp 2 w‖)⁻¹ = Real.sqrt (effectiveSampleSize w) := by
  rw [effectiveSampleSize_eq_inv_norm_sq, Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)]

/-- At $\Delta\phi = 0$, the Effective Sample Size of an $N$-particle ensemble ($N > 0$) equals
$N$. -/
theorem effectiveSampleSize_temperedParticleWeights_zero {N : ℕ} {E : Type*} (hN : 0 < N)
    (g : E → ℝ) (x : Fin N → E) :
    effectiveSampleSize (temperedParticleWeights g 0 x) = (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [temperedParticleWeights_zero, effectiveSampleSize_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Continuity of $\Delta\phi \mapsto
\mathrm{ESS}(\mathrm{temperedParticleWeights}\,g\,\Delta\phi\,x)$ on $\mathbb{R}$ when $N > 0$ and
$g(x^\ell) > 0$ for all $\ell \in \mathrm{Fin}\,N$. -/
theorem continuous_effectiveSampleSize_temperedParticleWeights {N : ℕ} {E : Type*} (hN : 0 < N)
    {g : E → ℝ} {x : Fin N → E} (hg_pos : ∀ ℓ, 0 < g (x ℓ)) :
    Continuous (fun Δφ : ℝ ↦ effectiveSampleSize (temperedParticleWeights g Δφ x)) := by
  have hrpow_cont : ∀ k : Fin N, Continuous (fun Δφ : ℝ ↦ (g (x k)) ^ Δφ) :=
    fun k ↦ Real.continuous_const_rpow (hg_pos k).ne'
  have hS_cont : Continuous (fun Δφ : ℝ ↦ ∑ k : Fin N, (g (x k)) ^ Δφ) := by fun_prop
  have hS_ne : ∀ Δφ : ℝ, ∑ k : Fin N, (g (x k)) ^ Δφ ≠ 0 := fun Δφ ↦
    (Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hg_pos k) Δφ)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩).ne'
  have hw_cont : ∀ ℓ : Fin N, Continuous (fun Δφ : ℝ ↦ temperedParticleWeights g Δφ x ℓ) :=
    fun ℓ ↦ by simp_rw [temperedParticleWeights_apply]; exact (hrpow_cont ℓ).div hS_cont hS_ne
  have hQ_cont : Continuous (fun Δφ : ℝ ↦ ∑ ℓ : Fin N, (temperedParticleWeights g Δφ x ℓ) ^ 2) := by
    fun_prop
  have hQ_ne : ∀ Δφ : ℝ, ∑ ℓ : Fin N, (temperedParticleWeights g Δφ x ℓ) ^ 2 ≠ 0 := fun Δφ ↦ by
    have hw0_pos : 0 < temperedParticleWeights g Δφ x ⟨0, hN⟩ := by
      rw [temperedParticleWeights_def]
      exact normalizeWeights_pos (fun k ↦ Real.rpow_pos_of_pos (hg_pos k) Δφ) ⟨0, hN⟩
    have hle := Finset.single_le_sum (f := fun ℓ ↦ (temperedParticleWeights g Δφ x ℓ) ^ 2)
      (fun ℓ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, hN⟩)
    exact ((sq_pos_of_pos hw0_pos).trans_le hle).ne'
  simp_rw [effectiveSampleSize_apply]; exact hQ_cont.inv₀ hQ_ne

/-- **Adaptive Tempering Step Existence**: if $N > 0$, $g(x^\ell) > 0$ for all $\ell$, remaining
temperature budget $\phi > 0$, and the Effective Sample Size at increment $\phi$ falls strictly
below $N_{\mathrm{thresh}} < N$, then there exists $\phi' \in (1 - \phi, 1)$ achieving
$\mathrm{ESS}\bigl(\mathrm{temperedParticleWeights}\,g\,(\phi' - (1 - \phi))\,x\bigr) =
N_{\mathrm{thresh}}$, with $0 < 1 - \phi' < \phi$. -/
theorem exists_adaptive_tempering_step {N : ℕ} {E : Type*} (hN : 0 < N) {g : E → ℝ}
    {x : Fin N → E} (hg_pos : ∀ ℓ, 0 < g (x ℓ)) {φ N_thresh : ℝ} (hφ : 0 < φ)
    (hlow : effectiveSampleSize (temperedParticleWeights g φ x) < N_thresh)
    (hhigh : N_thresh < (N : ℝ)) :
    ∃ φ' ∈ Set.Ioo (1 - φ) 1,
      effectiveSampleSize (temperedParticleWeights g (φ' - (1 - φ)) x) = N_thresh ∧
        0 < 1 - φ' ∧ 1 - φ' < φ := by
  let F : ℝ → ℝ := fun φ' ↦ effectiveSampleSize (temperedParticleWeights g (φ' - (1 - φ)) x)
  have hF_cont : Continuous F :=
    (continuous_effectiveSampleSize_temperedParticleWeights hN hg_pos).comp
      (continuous_id.sub continuous_const)
  have hmem : N_thresh ∈ Set.Ioo (F 1) (F (1 - φ)) := by
    dsimp only [F]
    rw [sub_sub_cancel, sub_self, effectiveSampleSize_temperedParticleWeights_zero hN g x]
    exact ⟨hlow, hhigh⟩
  rcases intermediate_value_Ioo' (by linarith : 1 - φ ≤ 1) hF_cont.continuousOn hmem with
    ⟨φ', hφ'_mem, hF_eq⟩
  exact ⟨φ', hφ'_mem, hF_eq, by linarith [hφ'_mem.2], by linarith [hφ'_mem.1]⟩

/-- Multinomial particle resampling law on $E^N = (\mathrm{Fin}\,N \to E)$, drawing $N$ independent
identically distributed resampled particles from `particleMeasure w x`. -/
noncomputable def particleResamplingLaw {N : ℕ} {E : Type*} [MeasurableSpace E] (w : Fin N → ℝ)
    (x : Fin N → E) : Measure (Fin N → E) :=
  Measure.pi (fun _ : Fin N ↦ particleMeasure w x)
/-- Definitional unfolding of `ProbabilityTheory.particleResamplingLaw`. -/
lemma particleResamplingLaw_def {N : ℕ} {E : Type*} [MeasurableSpace E] (w : Fin N → ℝ)
    (x : Fin N → E) :
    particleResamplingLaw w x = Measure.pi (fun _ : Fin N ↦ particleMeasure w x) := rfl

/-- When `IsProbDist w` holds, `particleResamplingLaw w x` is a probability measure on
`Fin N → E`. -/
theorem isProbabilityMeasure_particleResamplingLaw {N : ℕ} {E : Type*} [MeasurableSpace E]
    {w : Fin N → ℝ} (hw : IsProbDist w) (x : Fin N → E) :
    IsProbabilityMeasure (particleResamplingLaw w x) := by
  have : IsProbabilityMeasure (particleMeasure w x) := isProbabilityMeasure_particleMeasure hw x
  rw [particleResamplingLaw_def]; infer_instance

/-- **Unbiasedness of Multinomial Particle Resampling**: for any $N > 0$, `IsProbDist w`, ensemble
$x : \mathrm{Fin}\,N \to E$, and bounded measurable $h : E \to \mathbb{R}$, the expected empirical
pairing of `uniformParticleMeasure xTilde` under `particleResamplingLaw w x` equals
`measureEval (particleMeasure w x) h`. -/
theorem integral_measureEval_uniformParticleMeasure_resamplingLaw {N : ℕ} {E : Type*}
    [MeasurableSpace E] (hN : 0 < N) {w : Fin N → ℝ} (hw : IsProbDist w) (x : Fin N → E)
    {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ xTilde, measureEval (uniformParticleMeasure xTilde) h ∂(particleResamplingLaw w x) =
      measureEval (particleMeasure w x) h := by
  let μ : Measure E := particleMeasure w x
  have : IsProbabilityMeasure μ := isProbabilityMeasure_particleMeasure hw x
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpt : ∀ xTilde : Fin N → E, measureEval (uniformParticleMeasure xTilde) h =
      ∑ k : Fin N, (N : ℝ)⁻¹ * h (xTilde k) := fun xTilde ↦ by
    rw [uniformParticleMeasure_def, measureEval_particleMeasure (fun _ ↦ by positivity) xTilde hh.1]
  have hlaw : ∀ k : Fin N, HasLaw (Function.eval k) μ (Measure.pi fun _ : Fin N ↦ μ) :=
    fun k ↦ (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin N ↦ μ) k).hasLaw
  have hint_coord : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun xTilde : Fin N → E ↦ (N : ℝ)⁻¹ * h (xTilde k))
        (Measure.pi fun _ : Fin N ↦ μ) := fun k _ ↦
    ((hlaw k).integrable_comp hh.integrable_finite).const_mul (N : ℝ)⁻¹
  simp_rw [hpt, particleResamplingLaw_def]
  change ∫ xTilde, (∑ k : Fin N, (N : ℝ)⁻¹ * h (xTilde k)) ∂(Measure.pi fun _ : Fin N ↦ μ) =
    measureEval μ h
  rw [integral_finsetSum Finset.univ hint_coord]
  have heval_coord : ∀ k : Fin N,
      (∫ xTilde, (N : ℝ)⁻¹ * h (xTilde k) ∂(Measure.pi fun _ : Fin N ↦ μ)) =
        (N : ℝ)⁻¹ * measureEval μ h := fun k ↦ by
    rw [integral_const_mul, measureEval_apply]
    congr 1; exact (hlaw k).integral_comp hh.1.aestronglyMeasurable
  simp_rw [heval_coord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hN_ne, one_mul]

end TemperedWeightsAndResampling

/-! ### Part 3: Gaussian noise jittering and Metropolis–Hastings sample regeneration -/

section JitteringAndMCMC

section JitterDefs

/-- Orthogonal Gaussian noise jittering perturbation
$(w, z) \mapsto \rho w + \sqrt{1 - \rho^2}\,z$ with correlation parameter $\rho \in \mathbb{R}$. -/
noncomputable def jitterNoise {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : ℝ) (w z : W) : W :=
  ρ • w + Real.sqrt (1 - ρ ^ 2) • z
/-- Definitional unfolding of `ProbabilityTheory.jitterNoise`. -/
lemma jitterNoise_def {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : ℝ) :
    (jitterNoise ρ : W → W → W) = fun w z ↦ ρ • w + Real.sqrt (1 - ρ ^ 2) • z := rfl
@[simp, grind =] lemma jitterNoise_apply {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : ℝ)
    (w z : W) : jitterNoise ρ w z = ρ • w + Real.sqrt (1 - ρ ^ 2) • z := rfl
/-- At $\rho = 1$, `jitterNoise` retains the original noise trajectory $w$. -/
theorem jitterNoise_one {W : Type*} [AddCommGroup W] [Module ℝ W] (w z : W) :
    jitterNoise 1 w z = w := by simp [jitterNoise_apply]
/-- At $\rho = 0$, `jitterNoise` replaces $w$ completely by the independent draw $z$. -/
theorem jitterNoise_zero {W : Type*} [AddCommGroup W] [Module ℝ W] (w z : W) :
    jitterNoise 0 w z = z := by simp [jitterNoise_apply]

/-- Jittered trajectory update $\tilde{x}_{t_2}^\ell = \mathcal{M}_{t_2}\bigl(x_{t_1}^\ell,
\rho W(t_1 : t_2) + \sqrt{1 - \rho^2}\,Z(t_1 : t_2)\bigr)$ propagating $x \in X$ through
$M : X \to W \to Y$ driven by `jitterNoise ρ w z`. -/
noncomputable def jitteredTrajectoryStep {X W Y : Type*} [AddCommGroup W] [Module ℝ W]
    (M : X → W → Y) (ρ : ℝ) (x : X) (w z : W) : Y := M x (jitterNoise ρ w z)
/-- Definitional unfolding of `ProbabilityTheory.jitteredTrajectoryStep`. -/
lemma jitteredTrajectoryStep_def {X W Y : Type*} [AddCommGroup W] [Module ℝ W]
    (M : X → W → Y) (ρ : ℝ) (x : X) :
    jitteredTrajectoryStep M ρ x = fun w z ↦ M x (jitterNoise ρ w z) := rfl
@[simp, grind =] lemma jitteredTrajectoryStep_apply {X W Y : Type*} [AddCommGroup W] [Module ℝ W]
    (M : X → W → Y) (ρ : ℝ) (x : X) (w z : W) :
    jitteredTrajectoryStep M ρ x w z = M x (jitterNoise ρ w z) := rfl

/-- Bridge to centered `ProbabilityTheory.pcnProposalMap` with swapped noise arguments. -/
theorem jitterNoise_eq_pcnProposalMap_swap {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : ℝ)
    (w z : W) : jitterNoise ρ w z = pcnProposalMap ρ 0 z w := by
  rw [jitterNoise_apply, pcnProposalMap_zero_mean, add_comm]

/-- For $\rho \in [0, 1]$, `jitterNoise ρ w z` coincides directly with centered
`pcnProposalMap (Real.sqrt (1 - ρ ^ 2)) 0 w z`. -/
theorem jitterNoise_eq_pcnProposalMap_of_mem_Icc {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (w z : W) :
    jitterNoise ρ w z = pcnProposalMap (Real.sqrt (1 - ρ ^ 2)) 0 w z := by
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  rw [jitterNoise_apply, pcnProposalMap_zero_mean, Real.sq_sqrt (sub_nonneg.mpr hsq),
    sub_sub_cancel, Real.sqrt_sq hρ.1]

/-- Markov proposal kernel on noise space $W$ drawing $z \sim \mu_0$ and proposing
`jitterNoise ρ w z`. -/
noncomputable def jitterProposalKernel {W : Type*} [AddCommGroup W] [Module ℝ W]
    [MeasurableSpace W] (μ₀ : Measure W) (ρ : ℝ) : Kernel W W :=
  Kernel.map (Kernel.id ×ₖ Kernel.const W μ₀) (fun p ↦ jitterNoise ρ p.1 p.2)
/-- Definitional unfolding of `ProbabilityTheory.jitterProposalKernel`. -/
lemma jitterProposalKernel_def {W : Type*} [AddCommGroup W] [Module ℝ W] [MeasurableSpace W]
    (μ₀ : Measure W) (ρ : ℝ) : jitterProposalKernel μ₀ ρ =
      Kernel.map (Kernel.id ×ₖ Kernel.const W μ₀) (fun p ↦ jitterNoise ρ p.1 p.2) := rfl

/-- Metropolis–Hastings sample regeneration kernel on noise space $W$ targeting the tempered
observation likelihood $w \mapsto g(M(x, w))^\phi$ via `jitterProposalKernel μ₀ ρ` and
`targetRatioAcceptProb`. -/
noncomputable def jitterMHKernel {X W Y : Type*} [AddCommGroup W] [Module ℝ W]
    [MeasurableSpace W] (μ₀ : Measure W) (ρ : ℝ) (M : X → W → Y) (x : X) (g : Y → ℝ)
    (φ : ℝ) : Kernel W W :=
  acceptRejectKernel (jitterProposalKernel μ₀ ρ)
    (targetRatioAcceptProb (fun w ↦ ENNReal.ofReal ((g (M x w)) ^ φ)))
/-- Definitional unfolding of `ProbabilityTheory.jitterMHKernel`. -/
lemma jitterMHKernel_def {X W Y : Type*} [AddCommGroup W] [Module ℝ W] [MeasurableSpace W]
    (μ₀ : Measure W) (ρ : ℝ) (M : X → W → Y) (x : X) (g : Y → ℝ) (φ : ℝ) :
    jitterMHKernel μ₀ ρ M x g φ = acceptRejectKernel (jitterProposalKernel μ₀ ρ)
      (targetRatioAcceptProb (fun w ↦ ENNReal.ofReal ((g (M x w)) ^ φ))) := rfl

end JitterDefs

@[fun_prop] private lemma continuous_jitterNoise {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (ρ : ℝ) : Continuous (fun p : W × W ↦ jitterNoise ρ p.1 p.2) := by
  simp_rw [jitterNoise_apply]; fun_prop

section JitterGaussianTheory

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]

@[fun_prop]
private lemma measurable_jitterNoise [SecondCountableTopology W] (ρ : ℝ) :
    Measurable (fun p : W × W ↦ jitterNoise ρ p.1 p.2) :=
  (continuous_jitterNoise ρ).measurable

@[simp, grind =]
theorem jitterProposalKernel_apply [SecondCountableTopology W] (μ₀ : Measure W) [SFinite μ₀]
    (ρ : ℝ) (w : W) : jitterProposalKernel μ₀ ρ w = μ₀.map (jitterNoise ρ w) := by
  have hm := measurable_jitterNoise (W := W) ρ
  rw [jitterProposalKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]; rfl

/-- `ProbabilityTheory.jitterProposalKernel` is s-finite on any real normed Borel space. -/
instance instIsSFiniteKernelJitterProposalKernel (μ₀ : Measure W) (ρ : ℝ) :
    IsSFiniteKernel (jitterProposalKernel μ₀ ρ) :=
  inferInstanceAs (IsSFiniteKernel
    (Kernel.map (Kernel.id ×ₖ Kernel.const W μ₀) (fun p ↦ jitterNoise ρ p.1 p.2)))

/-- For any probability measure $\mu_0$ on a second-countable real normed space $W$,
`jitterProposalKernel μ₀ ρ` is a Markov kernel. -/
instance instIsMarkovKernelJitterProposalKernel [SecondCountableTopology W] (μ₀ : Measure W)
    [IsProbabilityMeasure μ₀] (ρ : ℝ) :
    IsMarkovKernel (jitterProposalKernel μ₀ ρ) :=
  Kernel.IsMarkovKernel.map _ (measurable_jitterNoise ρ)

private lemma compProd_jitterProposalKernel_eq_map [SecondCountableTopology W] (μ₀ : Measure W)
    [SFinite μ₀] (ρ : ℝ) :
    μ₀ ⊗ₘ jitterProposalKernel μ₀ ρ =
      (μ₀.prod μ₀).map (fun p : W × W ↦ (p.1, jitterNoise ρ p.1 p.2)) := by
  have hT : Measurable (fun p : W × W ↦ (p.1, jitterNoise ρ p.1 p.2)) :=
    measurable_fst.prodMk (measurable_jitterNoise ρ)
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hT hs, Measure.prod_apply (hT hs)]
  refine lintegral_congr fun w ↦ ?_
  have hmw : Measurable (jitterNoise ρ w) :=
    (measurable_jitterNoise ρ).comp measurable_prodMk_left
  rw [jitterProposalKernel_apply, Measure.map_apply hmw (measurable_prodMk_left hs)]; rfl

private lemma charFunDual_map_linear_prod_zero [SecondCountableTopology W] [CompleteSpace W]
    {μ₀ : Measure W} [IsGaussian μ₀] (hmean : ∫ w, w ∂μ₀ = 0)
    (A : (W × W) →L[ℝ] (W × W)) (L : StrongDual ℝ (W × W)) :
    charFunDual ((μ₀.prod μ₀).map A) L = Complex.exp
      (-((Var[(L.comp A).comp (.inl ℝ W W); μ₀] +
          Var[(L.comp A).comp (.inr ℝ W W); μ₀] : ℝ) : ℂ) / 2) := by
  rw [charFunDual_map, charFunDual_prod, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq,
    ← Complex.exp_add, integral_complex_ofReal, integral_complex_ofReal,
    IsGaussian.integral_dual, IsGaussian.integral_dual, hmean, map_zero, map_zero]
  congr 1; simp only [Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_add]; ring

/-- **Reversibility of the Gaussian Jittering Proposal Kernel**: on any second-countable real
Banach space $W$ equipped with a centered Gaussian measure $\mu_0$ ($\int_W w\,\mathrm{d}\mu_0(w) =
0$) and $|\rho| \le 1$, `jitterProposalKernel μ₀ ρ` satisfies detailed balance with respect to
$\mu_0$. -/
theorem isReversible_jitterProposalKernel [SecondCountableTopology W] [CompleteSpace W]
    {μ₀ : Measure W} [IsGaussian μ₀] (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (jitterProposalKernel μ₀ ρ).IsReversible μ₀ := by
  set c : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hρ_sq : ρ ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
  have hc_sq : ρ ^ 2 + c ^ 2 = 1 := by
    dsimp only [c]; rw [Real.sq_sqrt (sub_nonneg.mpr hρ_sq)]; ring
  let A₁ : (W × W) →L[ℝ] (W × W) := (ContinuousLinearMap.fst ℝ W W).prod
    (ρ • ContinuousLinearMap.fst ℝ W W + c • ContinuousLinearMap.snd ℝ W W)
  let A₂ : (W × W) →L[ℝ] (W × W) :=
    (ρ • ContinuousLinearMap.fst ℝ W W + c • ContinuousLinearMap.snd ℝ W W).prod
      (ContinuousLinearMap.fst ℝ W W)
  have hT₁ : (fun p : W × W ↦ (p.1, jitterNoise ρ p.1 p.2)) = A₁ := funext fun ⟨_, _⟩ ↦ rfl
  have hT₂ : Prod.swap ∘ (fun p : W × W ↦ (p.1, jitterNoise ρ p.1 p.2)) = A₂ :=
    funext fun ⟨_, _⟩ ↦ rfl
  refine isReversible_of_map_swap_compProd ?_
  rw [compProd_jitterProposalKernel_eq_map,
    Measure.map_map measurable_swap (measurable_fst.prodMk (measurable_jitterNoise ρ)), hT₂, hT₁]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map_linear_prod_zero hmean A₂ L, charFunDual_map_linear_prod_zero hmean A₁ L]
  let L₁ : StrongDual ℝ W := L.comp (.inl ℝ W W)
  let L₂ : StrongDual ℝ W := L.comp (.inr ℝ W W)
  have hA₁_l : (L.comp A₁).comp (.inl ℝ W W) = L₁ + ρ • L₂ := by
    ext w; change L (w, ρ • w + c • (0 : W)) = L (w, 0) + ρ * L (0, w)
    have hsplit : (w, ρ • w + c • (0 : W)) = (w, (0 : W)) + ρ • ((0 : W), w) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hA₁_r : (L.comp A₁).comp (.inr ℝ W W) = c • L₂ := by
    ext z; change L (0, ρ • (0 : W) + c • z) = c * L (0, z)
    have hsplit : ((0 : W), ρ • (0 : W) + c • z) = c • ((0 : W), z) := by ext <;> simp
    rw [hsplit, map_smul, smul_eq_mul]
  have hA₂_l : (L.comp A₂).comp (.inl ℝ W W) = ρ • L₁ + L₂ := by
    ext w; change L (ρ • w + c • (0 : W), w) = ρ * L (w, 0) + L (0, w)
    have hsplit : (ρ • w + c • (0 : W), w) = ρ • (w, (0 : W)) + ((0 : W), w) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hA₂_r : (L.comp A₂).comp (.inr ℝ W W) = c • L₁ := by
    ext z; change L (ρ • (0 : W) + c • z, 0) = c * L (z, 0)
    have hsplit : (ρ • (0 : W) + c • z, (0 : W)) = c • (z, (0 : W)) := by ext <;> simp
    rw [hsplit, map_smul, smul_eq_mul]
  have hmem₁ : MemLp L₁ 2 μ₀ := IsGaussian.memLp_dual μ₀ L₁ 2 (by simp)
  have hmem₂ : MemLp L₂ 2 μ₀ := IsGaussian.memLp_dual μ₀ L₂ 2 (by simp)
  have hvar_eq : Var[(L.comp A₂).comp (.inl ℝ W W); μ₀] + Var[(L.comp A₂).comp (.inr ℝ W W); μ₀] =
      Var[(L.comp A₁).comp (.inl ℝ W W); μ₀] + Var[(L.comp A₁).comp (.inr ℝ W W); μ₀] := by
    rw [hA₁_l, hA₁_r, hA₂_l, hA₂_r]; simp only [FunLike.coe_add, FunLike.coe_smul]
    rw [variance_add (hmem₁.const_smul ρ) hmem₂, variance_add hmem₁ (hmem₂.const_smul ρ),
      variance_smul, variance_smul, variance_smul, variance_smul, covariance_smul_left,
      covariance_smul_right]; grind
  rw [hvar_eq]

/-- Stationarity (`Kernel.Invariant`) of a centered Gaussian measure $\mu_0$ on a second-countable
real Banach space $W$ under `jitterProposalKernel μ₀ ρ` for $|\rho| \le 1$. -/
theorem invariant_jitterProposalKernel [SecondCountableTopology W] [CompleteSpace W]
    {μ₀ : Measure W} [IsGaussian μ₀] (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (jitterProposalKernel μ₀ ρ).Invariant μ₀ :=
  (isReversible_jitterProposalKernel hmean hρ).invariant

private lemma map_jitterNoise_prod_self [SecondCountableTopology W] [CompleteSpace W]
    {μ₀ : Measure W} [IsGaussian μ₀] (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (μ₀.prod μ₀).map (fun p : W × W ↦ jitterNoise ρ p.1 p.2) = μ₀ := by
  have hinv : jitterProposalKernel μ₀ ρ ∘ₘ μ₀ = μ₀ := invariant_jitterProposalKernel hmean hρ
  have hbind : jitterProposalKernel μ₀ ρ ∘ₘ μ₀ =
      (μ₀.prod μ₀).map (fun p : W × W ↦ jitterNoise ρ p.1 p.2) := by
    have hm := measurable_jitterNoise (W := W) ρ
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hm hs,
      Measure.prod_apply (hm hs)]
    refine lintegral_congr fun w ↦ ?_
    have hmw : Measurable (jitterNoise ρ w) := hm.comp measurable_prodMk_left
    rw [jitterProposalKernel_apply, Measure.map_apply hmw hs]; rfl
  exact hbind.symm.trans hinv

/-- **Orthogonal Gaussian Pair Law Preservation**: if $W_{\mathrm{rv}}, Z_{\mathrm{rv}} : \Omega \to
W$ satisfy `IndepFun W_rv Z_rv P` and share a centered Gaussian law $\mu_0$ on a second-countable
real Banach space $W$ and $|\rho| \le 1$, then $\omega \mapsto \rho W_{\mathrm{rv}}(\omega) +
\sqrt{1 - \rho^2}\,Z_{\mathrm{rv}}(\omega)$ also has law $\mu_0$ under $P$. -/
theorem hasLaw_jitterNoise [SecondCountableTopology W] [CompleteSpace W]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ : Measure W} [IsGaussian μ₀] (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {W_rv Z_rv : Ω → W} (hIndep : IndepFun W_rv Z_rv P)
    (hW : HasLaw W_rv μ₀ P) (hZ : HasLaw Z_rv μ₀ P) :
    HasLaw (fun ω ↦ jitterNoise ρ (W_rv ω) (Z_rv ω)) μ₀ P := by
  have : IsFiniteMeasure P := hW.isFiniteMeasure
  have hprod_law : HasLaw (fun ω ↦ (W_rv ω, Z_rv ω)) (μ₀.prod μ₀) P :=
    ⟨hW.aemeasurable.prodMk hZ.aemeasurable, by
      rw [hIndep.map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable, hW.map_eq, hZ.map_eq]⟩
  exact HasLaw.fun_comp
    ⟨(measurable_jitterNoise ρ).aemeasurable, map_jitterNoise_prod_self hmean hρ⟩ hprod_law

/-- **Jittered Trajectory Prior Law Preservation**: if $W_{\mathrm{rv}}, Z_{\mathrm{rv}} : \Omega
\to W$ are independent centered Gaussian random variables with law $\mu_0$, $|\rho| \le 1$, and
$M(x, \cdot) : W \to Y$ is measurable, then $\omega \mapsto M\bigl(x, \rho W_{\mathrm{rv}}(\omega) +
\sqrt{1 - \rho^2}\,Z_{\mathrm{rv}}(\omega)\bigr)$ has law $\mu_0.\mathrm{map}(M(x, \cdot))$. -/
theorem hasLaw_jitteredTrajectoryStep [SecondCountableTopology W] [CompleteSpace W]
    {X Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ : Measure W} [IsGaussian μ₀] (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {M : X → W → Y} {x : X} (hMx : Measurable (M x))
    {W_rv Z_rv : Ω → W} (hIndep : IndepFun W_rv Z_rv P)
    (hW : HasLaw W_rv μ₀ P) (hZ : HasLaw Z_rv μ₀ P) :
    HasLaw (fun ω ↦ jitteredTrajectoryStep M ρ x (W_rv ω) (Z_rv ω)) (μ₀.map (M x)) P :=
  (hasLaw_map hMx.aemeasurable).fun_comp (hasLaw_jitterNoise hmean hρ hIndep hW hZ)

/-- For any probability measure $\mu_0$ on a second-countable real normed space $W$, measurable
$M(x, \cdot) : W \to Y$, and measurable $g : Y \to \mathbb{R}$, `jitterMHKernel μ₀ ρ M x g φ` is a
Markov kernel. -/
theorem isMarkovKernel_jitterMHKernel [SecondCountableTopology W] {X Y : Type*} [MeasurableSpace Y]
    (μ₀ : Measure W) [IsProbabilityMeasure μ₀] (ρ : ℝ) {M : X → W → Y} {x : X}
    (hMx : Measurable (M x)) {g : Y → ℝ} (hg : Measurable g) (φ : ℝ) :
    IsMarkovKernel (jitterMHKernel μ₀ ρ M x g φ) := by
  let L : W → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((g (M x w)) ^ φ)
  rw [jitterMHKernel_def]
  exact isMarkovKernel_acceptRejectKernel (jitterProposalKernel μ₀ ρ)
    (measurable_uncurry_targetRatioAcceptProb (((hg.comp hMx).pow_const φ).ennreal_ofReal))
    (targetRatioAcceptProb_le_one L)

/-- **Detailed Balance of Tempered Jittering Metropolis–Hastings**: on any second-countable real
Banach space $W$ with centered Gaussian prior $\mu_0$, $|\rho| \le 1$, measurable
$M(x, \cdot) : W \to Y$, measurable $g : Y \to (0, 1]$, and $\phi \ge 0$,
`jitterMHKernel μ₀ ρ M x g φ` is reversible with respect to
`temperedPosterior (fun w ↦ g (M x w)) φ μ₀`. -/
theorem isReversible_jitterMHKernel_temperedPosterior [SecondCountableTopology W] [CompleteSpace W]
    {X Y : Type*} [MeasurableSpace Y] {μ₀ : Measure W} [IsGaussian μ₀]
    (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {M : X → W → Y} {x : X} (hMx : Measurable (M x))
    {g : Y → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y) (hg_le : ∀ y, g y ≤ 1)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    (jitterMHKernel μ₀ ρ M x g φ).IsReversible (temperedPosterior (fun w ↦ g (M x w)) φ μ₀) := by
  let gW : W → ℝ := fun w ↦ g (M x w)
  have hgW_meas : Measurable gW := hg_meas.comp hMx
  have hZ_pos : 0 < measureEval μ₀ (fun w ↦ (gW w) ^ φ) :=
    measureEval_rpow_pos μ₀ hgW_meas (fun w ↦ hg_pos (M x w)) (fun w ↦ hg_le (M x w)) hφ
  rw [jitterMHKernel_def, temperedPosterior_apply, boltzmannGibbs_of_pos hZ_pos]
  exact isReversible_smul_measure
    (isReversible_acceptRejectKernel_withDensity (isReversible_jitterProposalKernel hmean hρ)
      ((hgW_meas.pow_const φ).ennreal_ofReal) fun _ ↦ ENNReal.ofReal_ne_top) _

/-- **Stationarity of Tempered Jittering Metropolis–Hastings**: under the assumptions of
`isReversible_jitterMHKernel_temperedPosterior`, `temperedPosterior (fun w ↦ g (M x w)) φ μ₀` is
invariant under `jitterMHKernel μ₀ ρ M x g φ`. -/
theorem invariant_jitterMHKernel_temperedPosterior [SecondCountableTopology W] [CompleteSpace W]
    {X Y : Type*} [MeasurableSpace Y] {μ₀ : Measure W} [IsGaussian μ₀]
    (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {M : X → W → Y} {x : X} (hMx : Measurable (M x))
    {g : Y → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y) (hg_le : ∀ y, g y ≤ 1)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    (jitterMHKernel μ₀ ρ M x g φ).Invariant (temperedPosterior (fun w ↦ g (M x w)) φ μ₀) := by
  have : IsMarkovKernel (jitterMHKernel μ₀ ρ M x g φ) :=
    isMarkovKernel_jitterMHKernel μ₀ ρ hMx hg_meas φ
  exact (isReversible_jitterMHKernel_temperedPosterior hmean hρ hMx hg_meas hg_pos hg_le
    hφ).invariant

end JitterGaussianTheory

section PushforwardTemperedPosterior

/-- Pushing forward `temperedPosterior (fun w ↦ g (M x w)) φ μ₀` along any measurable propagator
$M(x, \cdot) : W \to Y$ yields `temperedPosterior g φ (μ₀.map (M x))`. -/
theorem map_temperedPosterior_noise_eq {X W Y : Type*} [MeasurableSpace W] [MeasurableSpace Y]
    (μ₀ : Measure W) {M : X → W → Y} {x : X} (hMx : Measurable (M x)) {g : Y → ℝ}
    (hg : Measurable g) (φ : ℝ) :
    (temperedPosterior (fun w ↦ g (M x w)) φ μ₀).map (M x) =
      temperedPosterior g φ (μ₀.map (M x)) := by
  let G : Y → ℝ := fun y ↦ (g y) ^ φ
  have hG : Measurable G := hg.pow_const φ
  have heval : measureEval μ₀ (fun w ↦ G (M x w)) = measureEval (μ₀.map (M x)) G := by
    rw [measureEval_apply, measureEval_apply,
      integral_map hMx.aemeasurable hG.aestronglyMeasurable]
  rw [temperedPosterior_apply, temperedPosterior_apply]
  change (boltzmannGibbs (fun w ↦ G (M x w)) μ₀).map (M x) = boltzmannGibbs G (μ₀.map (M x))
  by_cases hpos : 0 < measureEval (μ₀.map (M x)) G
  · rw [boltzmannGibbs_of_pos (heval.symm ▸ hpos), boltzmannGibbs_of_pos hpos, heval]
    ext B hB
    rw [Measure.map_apply hMx hB, smul_apply, smul_apply,
      withDensity_apply _ (hB.preimage hMx), withDensity_apply _ hB, smul_eq_mul, smul_eq_mul,
      setLIntegral_map hB hG.ennreal_ofReal hMx]
  · rw [boltzmannGibbs_of_nonpos (heval.symm ▸ not_lt.mp hpos),
      boltzmannGibbs_of_nonpos (not_lt.mp hpos), Measure.map_zero]

/-- Evolving the noise-space tempered posterior by `jitterMHKernel μ₀ ρ M x g φ` and pushing
forward along $M(x, \cdot)$ leaves `temperedPosterior g φ (μ₀.map (M x))` strictly invariant. -/
theorem map_jitterMHKernel_comp_temperedPosterior_eq
    {X W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] [MeasurableSpace Y]
    {μ₀ : Measure W} [IsGaussian μ₀] (hmean : ∫ w, w ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {M : X → W → Y} {x : X} (hMx : Measurable (M x))
    {g : Y → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y) (hg_le : ∀ y, g y ≤ 1)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    (jitterMHKernel μ₀ ρ M x g φ ∘ₘ temperedPosterior (fun w ↦ g (M x w)) φ μ₀).map (M x) =
      temperedPosterior g φ (μ₀.map (M x)) := by
  have hinv : jitterMHKernel μ₀ ρ M x g φ ∘ₘ temperedPosterior (fun w ↦ g (M x w)) φ μ₀ =
      temperedPosterior (fun w ↦ g (M x w)) φ μ₀ :=
    invariant_jitterMHKernel_temperedPosterior hmean hρ hMx hg_meas hg_pos hg_le hφ
  rw [hinv, map_temperedPosterior_noise_eq μ₀ hMx hg_meas φ]

end PushforwardTemperedPosterior

end JitteringAndMCMC

/-! ### Part 4: Partial spatial subgrid observation projections -/

section SubgridObservation

/-- Continuous linear subgrid observation operator
$\mathscr{H}_{\mathrm{idx}} : \mathbb{R}^{d_X} \to \mathbb{R}^{d_Z}$ extracting selected spatial
grid coordinates $(u_i)_{i \in \mathrm{Fin}\,d_X} \mapsto (u_{\mathrm{idx}(m)})_{m \in
\mathrm{Fin}\,d_Z}$. -/
noncomputable def subgridObsOp {dX dZ : ℕ} (idx : Fin dZ → Fin dX) :
    EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dZ) :=
  (EuclideanSpace.equiv (Fin dZ) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun m : Fin dZ ↦ EuclideanSpace.proj (idx m))
/-- Definitional unfolding of `ProbabilityTheory.subgridObsOp`. -/
lemma subgridObsOp_def {dX dZ : ℕ} (idx : Fin dZ → Fin dX) :
    subgridObsOp idx = (EuclideanSpace.equiv (Fin dZ) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun m : Fin dZ ↦ EuclideanSpace.proj (idx m)) := rfl
@[simp, grind =]
lemma subgridObsOp_apply {dX dZ : ℕ} (idx : Fin dZ → Fin dX) (u : EuclideanSpace ℝ (Fin dX)) :
    subgridObsOp idx u = WithLp.toLp 2 (fun m : Fin dZ ↦ u (idx m)) := rfl

/-- Factorization of `obsLikelihood (subgridObsOp idx) z u` into the product of 1D standard
Gaussian densities `gaussianPDFReal 0 1 (z m - u (idx m))` across the $d_Z$ observed sites. -/
theorem obsLikelihood_subgridObsOp_eq_prod {dX dZ : ℕ} (idx : Fin dZ → Fin dX)
    (z : EuclideanSpace ℝ (Fin dZ)) (u : EuclideanSpace ℝ (Fin dX)) :
    obsLikelihood (subgridObsOp idx) z u =
      ∏ m : Fin dZ, gaussianPDFReal 0 1 (z m - u (idx m)) := by
  have h1d : ∀ r : ℝ, gaussianPDFReal 0 1 r =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := fun r ↦ by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    · congr 1; ring
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_sum,
    obsLikelihood_apply, stdGaussianObsDensity_apply, EuclideanSpace.real_norm_sq_eq]
  congr 1
  · congr 1; ring
  · congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [PiLp.sub_apply, subgridObsOp_apply]

/-- **Quadratic Observation Mismatch Monotonicity under Subgrid Refinement**: if an observation
subgrid $\mathrm{idx}_1 : \mathrm{Fin}\,d_{Z,1} \to \mathrm{Fin}\,d_X$ embeds injectively via
$\iota : \mathrm{Fin}\,d_{Z,1} \hookrightarrow \mathrm{Fin}\,d_{Z,2}$ into $\mathrm{idx}_2$ with
compatible observations $z_2(\iota(m)) = z_1(m)$, then
$\|z_1 - \mathscr{H}_{\mathrm{idx}_1}(u)\|^2 \le \|z_2 - \mathscr{H}_{\mathrm{idx}_2}(u)\|^2$. -/
theorem norm_sq_subgridObsOp_mono {dX dZ₁ dZ₂ : ℕ} {idx₁ : Fin dZ₁ → Fin dX}
    {idx₂ : Fin dZ₂ → Fin dX} {ι : Fin dZ₁ → Fin dZ₂} (hι : Function.Injective ι)
    (hidx : ∀ m, idx₂ (ι m) = idx₁ m) {z₁ : EuclideanSpace ℝ (Fin dZ₁)}
    {z₂ : EuclideanSpace ℝ (Fin dZ₂)} (hz : ∀ m, z₂ (ι m) = z₁ m)
    (u : EuclideanSpace ℝ (Fin dX)) :
    ‖z₁ - subgridObsOp idx₁ u‖ ^ 2 ≤ ‖z₂ - subgridObsOp idx₂ u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hterm : (∑ m : Fin dZ₁, (z₁ - subgridObsOp idx₁ u).ofLp m ^ 2) =
      ∑ m : Fin dZ₁, (z₂ - subgridObsOp idx₂ u).ofLp (ι m) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by
      simp only [PiLp.sub_apply, subgridObsOp_apply, hz m, hidx m]
  rw [hterm, ← Finset.sum_image (f := fun k ↦ (z₂ - subgridObsOp idx₂ u).ofLp k ^ 2)
    (fun _ _ _ _ h ↦ hι h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **Likelihood Concentration under Subgrid Refinement**: expanding observed grid locations via an
injective subgrid embedding $\iota : \mathrm{Fin}\,d_{Z,1} \hookrightarrow \mathrm{Fin}\,d_{Z,2}$
monotonically decreases `obsLikelihood` at every state $u \in \mathbb{R}^{d_X}$. -/
theorem obsLikelihood_subgridObsOp_anti {dX dZ₁ dZ₂ : ℕ} {idx₁ : Fin dZ₁ → Fin dX}
    {idx₂ : Fin dZ₂ → Fin dX} {ι : Fin dZ₁ → Fin dZ₂} (hι : Function.Injective ι)
    (hidx : ∀ m, idx₂ (ι m) = idx₁ m) {z₁ : EuclideanSpace ℝ (Fin dZ₁)}
    {z₂ : EuclideanSpace ℝ (Fin dZ₂)} (hz : ∀ m, z₂ (ι m) = z₁ m)
    (u : EuclideanSpace ℝ (Fin dX)) :
    obsLikelihood (subgridObsOp idx₂) z₂ u ≤ obsLikelihood (subgridObsOp idx₁) z₁ u := by
  have hcard : (dZ₁ : ℝ) ≤ (dZ₂ : ℝ) :=
    Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ι hι)
  have hpref : (2 * Real.pi) ^ (-(dZ₂ : ℝ) / 2) ≤ (2 * Real.pi) ^ (-(dZ₁ : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  have hquad := norm_sq_subgridObsOp_mono hι hidx hz u
  have hexp : Real.exp (-(1 / 2 : ℝ) * ‖z₂ - subgridObsOp idx₂ u‖ ^ 2) ≤
      Real.exp (-(1 / 2 : ℝ) * ‖z₁ - subgridObsOp idx₁ u‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [obsLikelihood_apply, obsLikelihood_apply, stdGaussianObsDensity_apply,
    stdGaussianObsDensity_apply]
  exact mul_le_mul hpref hexp (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)

end SubgridObservation

/-! ### Part 5: Intended-domain 50-particle $\mathbb{R}^3$ non-vacuity verification -/

section NonVacuity

/-- Concrete intended-domain instantiation on the 50-particle three-dimensional Euclidean state
space (`N = 50`, `EuclideanSpace ℝ (Fin 3)`) with partial subgrid observation (`dZ = 1`),
jittering correlation $\rho = 99 / 100$, `stdGaussian (EuclideanSpace ℝ (Fin 3))`, ESS threshold
$N_{\mathrm{thresh}} = 25$, and 4-step uniform tempering schedule: verifies full-likelihood weight
degeneracy ($\mathrm{ESS} < 25 < 50$), existence of an adaptive intermediate temperature
$\phi' \in (0, 1)$ achieving $\mathrm{ESS}(\phi') = 25$, detailed balance and stationarity of
`jitterMHKernel`, state-space pushforward posterior invariance, and exact multi-step
`temperedBridgeFlow` posterior recovery. -/
theorem nonvacuous_tempering_jittering_fin50_fin3 :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 3)) := stdGaussian (EuclideanSpace ℝ (Fin 3))
    let idx₁ : Fin 1 → Fin 3 := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := obsLikelihood (subgridObsOp idx₁) 0
    let M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun u w ↦ u + (1 / 10 : ℝ) • w
    ∃ (x : Fin 50 → EuclideanSpace ℝ (Fin 3)) (φ' : ℝ),
      φ' ∈ Set.Ioo (0 : ℝ) 1 ∧
      effectiveSampleSize (temperedParticleWeights g 1 x) < 25 ∧
      effectiveSampleSize (temperedParticleWeights g φ' x) = 25 ∧
      (jitterProposalKernel μ₀ (99 / 100)).IsReversible μ₀ ∧
      (jitterMHKernel μ₀ (99 / 100) M 0 g φ').IsReversible
        (temperedPosterior (fun w ↦ g (M 0 w)) φ' μ₀) ∧
      (jitterMHKernel μ₀ (99 / 100) M 0 g φ').Invariant
        (temperedPosterior (fun w ↦ g (M 0 w)) φ' μ₀) ∧
      (jitterMHKernel μ₀ (99 / 100) M 0 g φ' ∘ₘ
          temperedPosterior (fun w ↦ g (M 0 w)) φ' μ₀).map (M 0) =
        temperedPosterior g φ' (μ₀.map (M 0)) ∧
      temperedBridgeFlow g
          (fun k ↦ uniformTemperingSchedule 4
            ⟨min k 4, Nat.lt_succ_of_le (Nat.min_le_right k 4)⟩) μ₀ 4 =
        boltzmannGibbs g μ₀ := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 3)) := stdGaussian (EuclideanSpace ℝ (Fin 3))
  let idx₁ : Fin 1 → Fin 3 := fun _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := obsLikelihood (subgridObsOp idx₁) 0
  let M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u w ↦ u + (1 / 10 : ℝ) • w
  let x : Fin 50 → EuclideanSpace ℝ (Fin 3) :=
    fun ℓ ↦ if ℓ.1 = 0 then 0 else WithLp.toLp 2 (fun _ : Fin 3 ↦ (10 : ℝ))
  have hN50 : 0 < 50 := by omega
  have hg_meas : Measurable g :=
    measurable_obsLikelihood (subgridObsOp idx₁).continuous.measurable 0
  have hg_pos : ∀ y, 0 < g y := obsLikelihood_pos (subgridObsOp idx₁) 0
  have hg_le : ∀ y, g y ≤ 1 := obsLikelihood_le_one (subgridObsOp idx₁) 0
  have hess_low : effectiveSampleSize (temperedParticleWeights g 1 x) < 25 := by
    let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    let i₀ : Fin 50 := ⟨0, hN50⟩
    have hg0 : g (x i₀) = c := by
      rw [show x i₀ = 0 from rfl]; dsimp only [g, idx₁, c]
      rw [obsLikelihood_apply, stdGaussianObsDensity_apply, map_zero, sub_zero, norm_zero, sq,
        mul_zero, mul_zero, Real.exp_zero, mul_one, Nat.cast_one]
    have hg_other : ∀ ℓ ∈ (Finset.univ : Finset (Fin 50)).erase i₀,
        g (x ℓ) = c * Real.exp (-50) := fun ℓ hℓ ↦ by
      have hne : ℓ.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hℓ) (Fin.ext h0)
      rw [show x ℓ = WithLp.toLp 2 (fun _ : Fin 3 ↦ (10 : ℝ)) from
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; dsimp only [g, idx₁, c]
      rw [obsLikelihood_apply, stdGaussianObsDensity_apply, Nat.cast_one]; congr 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, PiLp.zero_apply, subgridObsOp_apply]; norm_num
    have hsum_eq : ∑ k : Fin 50, (g (x k)) ^ (1 : ℝ) = c * (1 + 49 * Real.exp (-50)) := by
      simp_rw [Real.rpow_one]
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ g (x k)) (Finset.mem_univ i₀), hg0,
        Finset.sum_congr rfl hg_other, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      push_cast; ring
    have hexp_bound : 49 * Real.exp (-50) < 1 := by
      have h51 : (51 : ℝ) < Real.exp 50 := by
        linarith [Real.add_one_lt_exp (by norm_num : (50 : ℝ) ≠ 0)]
      rw [Real.exp_neg]; linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 51) h51]
    have hsum_pos : 0 < ∑ k : Fin 50, (g (x k)) ^ (1 : ℝ) :=
      hsum_eq ▸ mul_pos hc_pos (by positivity)
    have hw0_gt : (1 / 2 : ℝ) < temperedParticleWeights g 1 x i₀ := by
      rw [temperedParticleWeights_apply, Real.rpow_one, hg0, div_lt_div_iff₀ (by norm_num) hsum_pos]
      rw [hsum_eq]; nlinarith
    have hsq_gt : (1 / 4 : ℝ) < ∑ ℓ : Fin 50, (temperedParticleWeights g 1 x ℓ) ^ 2 :=
      (by nlinarith : (1 / 4 : ℝ) < (temperedParticleWeights g 1 x i₀) ^ 2).trans_le
        (Finset.single_le_sum (f := fun ℓ ↦ (temperedParticleWeights g 1 x ℓ) ^ 2)
          (fun ℓ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    rw [effectiveSampleSize_apply]
    linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq_gt]
  rcases exists_adaptive_tempering_step hN50 (fun ℓ ↦ hg_pos (x ℓ)) zero_lt_one hess_low
      (by norm_num : (25 : ℝ) < (50 : ℝ)) with ⟨φ', hφ'_mem, hess_eq, _, _⟩
  rw [sub_self] at hφ'_mem; rw [sub_self, sub_zero] at hess_eq
  have hmean : ∫ w, w ∂μ₀ = 0 := integral_id_stdGaussian
  have hρ : |(99 / 100 : ℝ)| ≤ 1 := by norm_num
  have hM0 : Measurable (M 0) := (continuous_const.add (continuous_const_smul _)).measurable
  exact ⟨x, φ', hφ'_mem, hess_low, hess_eq, isReversible_jitterProposalKernel hmean hρ,
    isReversible_jitterMHKernel_temperedPosterior hmean hρ hM0 hg_meas hg_pos hg_le hφ'_mem.1.le,
    invariant_jitterMHKernel_temperedPosterior hmean hρ hM0 hg_meas hg_pos hg_le hφ'_mem.1.le,
    map_jitterMHKernel_comp_temperedPosterior_eq hmean hρ hM0 hg_meas hg_pos hg_le hφ'_mem.1.le,
    temperedBridgeFlow_schedule_last (isTemperingSchedule_uniformTemperingSchedule (by omega))
      μ₀ hg_meas hg_pos hg_le⟩
end NonVacuity
end Papers.arxiv_2112_15216
