module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İlker Bayram, "Time-Series Estimation from
   Randomly Time-Warped Observations", arXiv:2112.01464 (v1), https://arxiv.org/abs/2112.01464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Warped Observation Model and Ensemble Average Asymptotics

This module formalizes the random time-warping observation model and ensemble-average analysis of
Section 2 (`sec:setup`) of İlker Bayram, *Time-Series Estimation from Randomly Time-Warped
Observations* (`arXiv:2112.01464v1`).

## Main declarations

- `Papers.arxiv_2112_01464.sqExpKernel`: squared-exponential stationary covariance kernel
  $h(t) = \alpha \exp(-t^2 / (2\sigma^2))$.
- `Papers.arxiv_2112_01464.warpedObservation`: warped noisy observation model
  $f_k(t) = f(g_k(t)) + n_k(t)$.
- `Papers.arxiv_2112_01464.additiveWarp`: additive time-warping map $g_k(t) = t + u_k(t)$.
- `Papers.arxiv_2112_01464.ensembleAverage`: finite-sample ensemble average
  $\bar{f}_N(t) = N^{-1} \sum_{k=0}^{N-1} f_k(t)$.
- `Papers.arxiv_2112_01464.integral_comp_add_gaussianReal`: identity
  $\mathbb{E}_{u \sim \mathcal{N}(0, v)}[f(t + u)] = (f \star q_v)(t)$ for $v \ne 0$.
- `Papers.arxiv_2112_01464.ensembleAverage_tendsto_ae_convolution`: strong law of large numbers
  showing $\bar{f}_N(t) \to (f \star q_v)(t)$ almost surely as $N \to \infty$ under i.i.d.
  Gaussian time shifts with variance $v = h(0) = \alpha$ and zero-mean noise.
- `Papers.arxiv_2112_01464.norm_convolution_gaussianPDFReal_sub_le_of_lipschitz`: Lipschitz
  blurring bound $|(f \star q_v)(t) - f(t)| \le L \int |u|\,q_v(u)\,du$.
- `Papers.arxiv_2112_01464.normFeasibleEvent`,
  `Papers.arxiv_2112_01464.singularityWarpEvent`,
  `Papers.arxiv_2112_01464.uniformWarpEvent`: feasibility events $E_{N,\varepsilon}$,
  $\tilde{E}_{N,\delta}$, and $E'_{N,\delta}$ together with event-inclusion and probability
  monotonicity bounds.

## Source correspondence

- `main.tex`:
  - `eqn:f` (`main.tex:60-62`): `warpedObservation`
  - `eqn:gk` (`main.tex:120-122`): `additiveWarp`
  - `eqn:kernel` (`main.tex:128-130`): `sqExpKernel`
  - `prop:average` (`main.tex:137-154`): `ensembleAverage`, `integral_comp_add_gaussianReal`,
    `expectation_warpedObservation_eq_convolution`, `ensembleAverage_tendsto_ae_convolution`
  - Blurring discussion (`main.tex:156`):
    `norm_convolution_gaussianPDFReal_sub_le_of_lipschitz`
  - Subsection 2.1 (`main.tex:173-187`, `eqn:Etilde`): `normFeasibleEvent`,
    `singularityWarpEvent`, `uniformWarpEvent`,
    `uniformWarpEvent_subset_singularityWarpEvent`,
    `prob_uniformWarpEvent_le_singularityWarpEvent`,
    `uniformWarpEvent_subset_normFeasibleEvent`

## Formalization Notes

- In `prop:average` (`main.tex:146`), the variance of the Gaussian kernel $q(t)$ is printed as
  $1/h(0) = 1/\alpha$, whereas a zero-mean stationary process with covariance
  $\mathbb{E}[U(t_0)U(t_1)] = h(t_0 - t_1)$ has marginal variance $\mathrm{Var}(U(t)) = h(0) =
  \alpha$. We formalize the exact statement with variance parameter $v$ (equal to $h(0) = \alpha$).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Function NNReal Real Topology

namespace Papers.arxiv_2112_01464

section ObservationModel

/-- Squared-exponential covariance kernel $h(t) = \alpha \exp(-t^2 / (2 \sigma^2))$. -/
@[expose]
noncomputable def sqExpKernel (α σ t : ℝ) : ℝ :=
  α * Real.exp (-t ^ 2 / (2 * σ ^ 2))

/-- Unfolded formula for `sqExpKernel`. -/
theorem sqExpKernel_def (α σ t : ℝ) :
    sqExpKernel α σ t = α * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- At lag `0`, the squared-exponential kernel evaluates to `α`. -/
@[simp]
theorem sqExpKernel_zero (α σ : ℝ) : sqExpKernel α σ 0 = α := by
  simp [sqExpKernel]

/-- The squared-exponential kernel is symmetric in `t`. -/
theorem sqExpKernel_symm (α σ t : ℝ) : sqExpKernel α σ (-t) = sqExpKernel α σ t := by
  simp [sqExpKernel]

/-- When `0 ≤ α`, the squared-exponential kernel is everywhere non-negative. -/
theorem sqExpKernel_nonneg {α : ℝ} (hα : 0 ≤ α) (σ t : ℝ) : 0 ≤ sqExpKernel α σ t := by
  rw [sqExpKernel_def]
  exact mul_nonneg hα (Real.exp_nonneg _)

/-- Time-warped noisy observation $f_k(t) = f(g_k(t)) + n_k(t)$ of a prototype signal `f`
under warping function `g` and additive noise `n`. -/
@[expose]
def warpedObservation (f g n : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (g t) + n t

/-- Unfolded formula for `warpedObservation`. -/
theorem warpedObservation_def (f g n : ℝ → ℝ) :
    warpedObservation f g n = fun t ↦ f (g t) + n t :=
  rfl

/-- Pointwise evaluation of `warpedObservation`. -/
@[simp]
theorem warpedObservation_apply (f g n : ℝ → ℝ) (t : ℝ) :
    warpedObservation f g n t = f (g t) + n t :=
  rfl

/-- Additive time-warping map $g(t) = t + u(t)$ perturbing the identity map by `u`. -/
@[expose]
def additiveWarp (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  t + u t

/-- Unfolded formula for `additiveWarp`. -/
theorem additiveWarp_def (u : ℝ → ℝ) :
    additiveWarp u = fun t ↦ t + u t :=
  rfl

/-- Pointwise evaluation of `additiveWarp`. -/
@[simp]
theorem additiveWarp_apply (u : ℝ → ℝ) (t : ℝ) :
    additiveWarp u t = t + u t :=
  rfl

/-- Finite-sample ensemble average $\bar{f}_N(t) = N^{-1} \sum_{k=0}^{N-1} f_k(t)$. -/
@[expose]
noncomputable def ensembleAverage (obs : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, obs k t

/-- Unfolded formula for `ensembleAverage`. -/
theorem ensembleAverage_def (obs : ℕ → ℝ → ℝ) (N : ℕ) :
    ensembleAverage obs N = fun t ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, obs k t :=
  rfl

/-- Pointwise evaluation of `ensembleAverage`. -/
@[simp]
theorem ensembleAverage_apply (obs : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :
    ensembleAverage obs N t = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, obs k t :=
  rfl

end ObservationModel

section ConvolutionLimit

private lemma gaussianPDFReal_zero_neg (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  simp [gaussianPDFReal]

/-- Expectation of `u ↦ f (t + u)` under a centered Gaussian law `gaussianReal 0 v` (`v ≠ 0`)
equals the convolution `(f ⋆ q_v)(t)` with the centered Gaussian density `q_v` of variance `v`. -/
theorem integral_comp_add_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    ∫ u, f (t + u) ∂(gaussianReal 0 v) =
      convolution f (gaussianPDFReal 0 v) (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [smul_eq_mul, add_comm t]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun s : ℝ ↦ gaussianPDFReal 0 v (s - t) * f s) t
  simp_rw [add_sub_cancel_right] at hshift
  rw [hshift, convolution]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hsymm : gaussianPDFReal 0 v (s - t) = gaussianPDFReal 0 v (t - s) := by
    rw [← neg_sub t s, gaussianPDFReal_zero_neg]
  simp only [ContinuousLinearMap.mul_apply', hsymm, mul_comm]

/-- Expected value at time `t` of a warped observation `f(t + u(t)) + n(t)` where `u(t)` has law
`gaussianReal 0 v` (`v ≠ 0`) and `n(t)` has mean zero. -/
theorem expectation_warpedObservation_eq_convolution
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : Integrable f volume)
    {u n : Ω → ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ)
    (hu_meas : AEMeasurable (fun ω ↦ u ω t) μ)
    (hu_law : Measure.map (fun ω ↦ u ω t) μ = gaussianReal 0 v)
    (hf_int : Integrable (fun ω ↦ f (additiveWarp (u ω) t)) μ)
    (hn_int : Integrable (fun ω ↦ n ω t) μ)
    (hn_mean : ∫ ω, n ω t ∂μ = 0) :
    ∫ ω, warpedObservation f (additiveWarp (u ω)) (n ω) t ∂μ =
      convolution f (gaussianPDFReal 0 v) (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  simp only [warpedObservation_apply, additiveWarp_apply] at hf_int ⊢
  rw [integral_add hf_int hn_int, hn_mean, add_zero]
  have hmeas_shift : AEStronglyMeasurable (fun x : ℝ ↦ f (t + x)) (gaussianReal 0 v) := by
    rw [gaussianReal_of_var_ne_zero 0 hv]
    have hcomp : Integrable (fun x : ℝ ↦ f (t + x)) volume := hf.comp_add_left t
    exact hcomp.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← hu_law] at hmeas_shift
  have hmap : ∫ ω, f (t + u ω t) ∂μ = ∫ x, f (t + x) ∂(Measure.map (fun ω ↦ u ω t) μ) :=
    (integral_map hu_meas hmeas_shift).symm
  rw [hmap, hu_law, integral_comp_add_gaussianReal hv f t]

/-- Almost-sure convergence of the ensemble average $\bar{f}_N(t)$ to the Gaussian-smoothed
signal $(f \star q_v)(t)$ as $N \to \infty$ (Proposition 1 of `arXiv:2112.01464v1`, with the
corrected marginal variance $v = h(0) = \alpha$). -/
theorem ensembleAverage_tendsto_ae_convolution
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : Integrable f volume)
    {u n : ℕ → Ω → ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on
      fun k ω ↦ warpedObservation f (additiveWarp (u k ω)) (n k ω) t))
    (hident : ∀ k, IdentDistrib
      (fun ω ↦ warpedObservation f (additiveWarp (u k ω)) (n k ω) t)
      (fun ω ↦ warpedObservation f (additiveWarp (u 0 ω)) (n 0 ω) t) μ μ)
    (hu0_meas : AEMeasurable (fun ω ↦ u 0 ω t) μ)
    (hu0_law : Measure.map (fun ω ↦ u 0 ω t) μ = gaussianReal 0 v)
    (hf0_int : Integrable (fun ω ↦ f (additiveWarp (u 0 ω) t)) μ)
    (hn0_int : Integrable (fun ω ↦ n 0 ω t) μ)
    (hn0_mean : ∫ ω, n 0 ω t ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦ ensembleAverage
        (fun k ↦ warpedObservation f (additiveWarp (u k ω)) (n k ω)) N t)
      atTop
      (𝓝 (convolution f (gaussianPDFReal 0 v) (ContinuousLinearMap.mul ℝ ℝ) volume t)) := by
  have hint0 : Integrable (fun ω ↦ warpedObservation f (additiveWarp (u 0 ω)) (n 0 ω) t) μ :=
    hf0_int.add hn0_int
  have hmean := expectation_warpedObservation_eq_convolution hf hv t
    hu0_meas hu0_law hf0_int hn0_int hn0_mean
  have hslln := ProbabilityTheory.strong_law_ae
    (fun k ω ↦ warpedObservation f (additiveWarp (u k ω)) (n k ω) t) hint0 hindep hident
  filter_upwards [hslln] with ω hω
  rw [← hmean]
  simpa [ensembleAverage_apply, smul_eq_mul] using hω

/-- If `f` is `K`-Lipschitz on `ℝ`, then convolution with the centered Gaussian kernel `q_v`
(`v ≠ 0`) distorts `f(t)` by at most `K * ∫ u, |u| * q_v(u)`. -/
theorem norm_convolution_gaussianPDFReal_sub_le_of_lipschitz
    {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ)
    (hint_conv : ConvolutionExistsAt f (gaussianPDFReal 0 v) t
      (ContinuousLinearMap.mul ℝ ℝ) volume)
    (hint_mom : Integrable (fun u : ℝ ↦ (K : ℝ) * |u| * gaussianPDFReal 0 v u) volume) :
    |convolution f (gaussianPDFReal 0 v) (ContinuousLinearMap.mul ℝ ℝ) volume t - f t| ≤
      (K : ℝ) * ∫ u : ℝ, |u| * gaussianPDFReal 0 v u := by
  have hq_int : ∫ u : ℝ, gaussianPDFReal 0 v u = 1 := integral_gaussianPDFReal_eq_one 0 hv
  have hft : f t = ∫ u : ℝ, f t * gaussianPDFReal 0 v u := by
    rw [integral_const_mul, hq_int, mul_one]
  have hint_ft : Integrable (fun u : ℝ ↦ f t * gaussianPDFReal 0 v u) volume :=
    (integrable_gaussianPDFReal 0 v).const_mul (f t)
  have hconv_eq : convolution f (gaussianPDFReal 0 v) (ContinuousLinearMap.mul ℝ ℝ) volume t =
      ∫ u : ℝ, f (t - u) * gaussianPDFReal 0 v u := by
    rw [convolution]
    simpa [ContinuousLinearMap.mul_apply'] using
      integral_sub_left_eq_self (fun u : ℝ ↦ f (t - u) * gaussianPDFReal 0 v u) volume t
  have hint_shift : Integrable (fun u : ℝ ↦ f (t - u) * gaussianPDFReal 0 v u) volume := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ t - u) volume volume :=
      ⟨by fun_prop, Measure.map_sub_left_eq_self volume t⟩
    have hcomp := hmp.integrable_comp_emb (Homeomorph.subLeft t).measurableEmbedding
      (g := fun s : ℝ ↦ f s * gaussianPDFReal 0 v (t - s))
    have hconv' : Integrable (fun s : ℝ ↦ f s * gaussianPDFReal 0 v (t - s)) volume := by
      simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hint_conv
    simpa [Function.comp_def] using hcomp.mpr hconv'
  rw [hconv_eq, hft, ← integral_sub hint_shift hint_ft]
  calc
    |∫ u : ℝ, (f (t - u) * gaussianPDFReal 0 v u - f t * gaussianPDFReal 0 v u)|
      ≤ ∫ u : ℝ, |f (t - u) * gaussianPDFReal 0 v u - f t * gaussianPDFReal 0 v u| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u : ℝ, (K : ℝ) * |u| * gaussianPDFReal 0 v u := by
        refine integral_mono_ae (hint_shift.sub hint_ft).abs hint_mom (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hfac : f (t - u) * gaussianPDFReal 0 v u - f t * gaussianPDFReal 0 v u =
            (f (t - u) - f t) * gaussianPDFReal 0 v u := by ring
        rw [hfac, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v u)]
        refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 v u)
        have hlip := hf.dist_le_mul (t - u) t
        rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg] at hlip
        exact hlip
    _ = (K : ℝ) * ∫ u : ℝ, |u| * gaussianPDFReal 0 v u := by
        simp_rw [mul_assoc]
        exact integral_const_mul (K : ℝ) _

/-- Counterexample demonstrating the variance discrepancy in Proposition 1 (`prop:average`,
`main.tex:146`) of `arXiv:2112.01464v1`: for the integrable Gaussian test signal
$f(x) = \exp(-x^2 / 2)$ and variance parameter $\alpha = 2$ ($v = h(0) = 2$), the true limit
$(f \star q_2)(0)$ differs strictly from $(f \star q_{1/2})(0)$. -/
theorem propAverage_reciprocal_variance_counterexample :
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
    let vTrue : ℝ≥0 := 2
    let vMisprint : ℝ≥0 := (2 : ℝ≥0)⁻¹
    convolution f (gaussianPDFReal 0 vTrue) (ContinuousLinearMap.mul ℝ ℝ) volume 0 ≠
      convolution f (gaussianPDFReal 0 vMisprint) (ContinuousLinearMap.mul ℝ ℝ) volume 0 := by
  intro f vTrue vMisprint hEq
  have hval : ∀ (v : ℝ≥0), v ≠ 0 →
      convolution f (gaussianPDFReal 0 v) (ContinuousLinearMap.mul ℝ ℝ) volume 0 =
        (√(2 * π * (v : ℝ)))⁻¹ * √(π / (1 / 2 + (2 * (v : ℝ))⁻¹)) := by
    intro v hv
    have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    rw [convolution]
    have hinteg : (fun t : ℝ ↦
        (ContinuousLinearMap.mul ℝ ℝ (f t)) (gaussianPDFReal 0 v (0 - t))) =
        fun t : ℝ ↦ (√(2 * π * (v : ℝ)))⁻¹ *
          Real.exp (-(1 / 2 + (2 * (v : ℝ))⁻¹) * t ^ 2) := by
      ext t
      simp only [ContinuousLinearMap.mul_apply', f, gaussianPDFReal, zero_sub, neg_sq, sub_zero]
      rw [mul_comm (Real.exp (-t ^ 2 / 2)), mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    rw [hinteg, integral_const_mul, integral_gaussian]
  have h1 := hval vTrue (by norm_num [vTrue])
  have h2 := hval vMisprint (by norm_num [vMisprint])
  rw [h1, h2] at hEq
  simp only [vTrue, vMisprint, NNReal.coe_ofNat, NNReal.coe_inv] at hEq
  have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) hEq
  rw [mul_pow, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp at hsq
  linarith

end ConvolutionLimit

section FeasibilityEvents

/-- Norm-feasibility event $E_{N,\varepsilon}$: among the first `N` observations, at least one
`obs k ω` approximates `f` uniformly within `ε`. -/
def normFeasibleEvent {Ω : Type*} (f : ℝ → ℝ) (obs : ℕ → Ω → ℝ → ℝ) (N : ℕ) (ε : ℝ) : Set Ω :=
  {ω | ∃ k < N, ∀ t : ℝ, |f t - obs k ω t| ≤ ε}

/-- Singularity-localized warping event $\tilde{E}_{N,\delta}$: among the first `N` realizations,
at least one warping function satisfies $|g_k(t) - t| < \delta$ at every singularity `t ∈ S`. -/
def singularityWarpEvent {Ω : Type*} (S : Set ℝ) (g : ℕ → Ω → ℝ → ℝ) (N : ℕ) (δ : ℝ) : Set Ω :=
  {ω | ∃ k < N, ∀ t ∈ S, |g k ω t - t| < δ}

/-- Uniform small-warping event $E'_{N,\delta}$: among the first `N` realizations, at least one
warping function satisfies $|t - g_k(t)| \le \delta$ for all $t \in \mathbb{R}$. -/
def uniformWarpEvent {Ω : Type*} (g : ℕ → Ω → ℝ → ℝ) (N : ℕ) (δ : ℝ) : Set Ω :=
  {ω | ∃ k < N, ∀ t : ℝ, |t - g k ω t| ≤ δ}

/-- For $\delta' < \delta$, the uniform small-warping event $E'_{N,\delta'}$ is contained in the
singularity-localized warping event $\tilde{E}_{N,\delta}$. -/
theorem uniformWarpEvent_subset_singularityWarpEvent
    {Ω : Type*} (S : Set ℝ) (g : ℕ → Ω → ℝ → ℝ) (N : ℕ) {δ' δ : ℝ} (hδ : δ' < δ) :
    uniformWarpEvent g N δ' ⊆ singularityWarpEvent S g N δ := by
  rintro ω ⟨k, hkN, hk⟩
  refine ⟨k, hkN, fun t _ ↦ ?_⟩
  rw [abs_sub_comm]
  exact lt_of_le_of_lt (hk t) hδ

/-- Probability monotonicity $\mathbb{P}(E'_{N,\delta'}) \le \mathbb{P}(\tilde{E}_{N,\delta})$
for $\delta' < \delta$. -/
theorem prob_uniformWarpEvent_le_singularityWarpEvent
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set ℝ) (g : ℕ → Ω → ℝ → ℝ) (N : ℕ) {δ' δ : ℝ} (hδ : δ' < δ) :
    μ (uniformWarpEvent g N δ') ≤ μ (singularityWarpEvent S g N δ) :=
  measure_mono (uniformWarpEvent_subset_singularityWarpEvent S g N hδ)

/-- When `f` is `K`-Lipschitz and noise is uniformly bounded by `η`, the uniform small-warping
event $E'_{N,\delta}$ implies the norm-feasibility event $E_{N, K\delta + \eta}$. -/
theorem uniformWarpEvent_subset_normFeasibleEvent
    {Ω : Type*} {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (g n : ℕ → Ω → ℝ → ℝ) (N : ℕ) {δ η ε : ℝ}
    (hn : ∀ k < N, ∀ ω : Ω, ∀ t : ℝ, |n k ω t| ≤ η)
    (hbound : (K : ℝ) * δ + η ≤ ε) :
    uniformWarpEvent g N δ ⊆
      normFeasibleEvent f (fun k ω ↦ warpedObservation f (g k ω) (n k ω)) N ε := by
  rintro ω ⟨k, hkN, hk⟩
  refine ⟨k, hkN, fun t ↦ ?_⟩
  simp only [warpedObservation_apply]
  have hlip := hf.dist_le_mul t (g k ω t)
  rw [Real.dist_eq, Real.dist_eq] at hlip
  calc
    |f t - (f (g k ω t) + n k ω t)|
      = |(f t - f (g k ω t)) - n k ω t| := by ring_nf
    _ ≤ |f t - f (g k ω t)| + |n k ω t| := abs_sub _ _
    _ ≤ (K : ℝ) * |t - g k ω t| + η := add_le_add hlip (hn k hkN ω t)
    _ ≤ (K : ℝ) * δ + η :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hk t) K.coe_nonneg) η
    _ ≤ ε := hbound

end FeasibilityEvents

end Papers.arxiv_2112_01464
