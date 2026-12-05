module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan M. Wild, "Lookahead Acquisition Functions for Finite-Horizon Time-Dependent Bayesian
   Optimization and Application to Quantum Optimal Control", arXiv:2105.09824 (v1),
   https://arxiv.org/abs/2105.09824. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.GaussianProcess.Posterior
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real

/-!
# Time-Dependent Gaussian Process Posteriors, Myopic Acquisitions, and Value Functions

This module formalizes Sections 1, 2, and the smoothness claim of Remark 4.1 from Renganathan,
Larson, and Wild (`arXiv:2105.09824v1`) on canonical `PaperLib` Gaussian process carriers:

1. **Finite-horizon time-dependent optimization domain**: action domain $\mathcal{X} = [0, 1]^d$ in
   `EuclideanSpace ℝ (Fin d)`, compactness/convexity/nonemptiness, and existence of target-horizon
   maximizers (``).
2. **Product composite squared-exponential covariance kernels**: spatial kernel $k_{\mathbf{x}}$,
   temporal kernel $k_t$, and product composite kernel $k = k_{\mathbf{x}} \times k_t$
   instantiated via `ProbabilityTheory.squaredExpKernel` and
   `ProbabilityTheory.anisoSquaredExpKernel`, plus the forgetting-factor temporal kernel
   $k_t(t_1, t_2) = (1 - \epsilon)^{|t_1 - t_2|/2}$ and temporal decay limits along `atTop`,
   `atBot`, and `cocompact ℝ`.
3. **Zero-mean Gaussian process posterior predictive distribution**: posterior mean $\mu_n$,
   variance $\sigma_n^2$, and standard deviation $\sigma_n$ built directly on
   `ProbabilityTheory.gpPosteriorMean`, `ProbabilityTheory.gpPosteriorVar`, and
   `ProbabilityTheory.gpPosteriorStd` (``), together with the uniform strict lower
   bound $\sigma_n^2(\mathbf{x}, t) \ge \sigma_\epsilon^2 / (n + \sigma_\epsilon^2) > 0$ and
   continuous differentiability of $\mu_n$, $\sigma_n^2$, and $\sigma_n$ (Remark 4.1).
4. **Myopic acquisition functions, generalized value functions, and $m$-step lookahead**:
   `myopicPI`, `myopicEI`, `myopicUCB`, `reparamValueFunction`, `gpValueFunction`, closed-form
   identities (``, ``, ``),
   a counterexample to the literal linear `PI` utility $h(y; \xi) = y - \xi$ in equation (2.2),
   and the history-dependent recursive $m$-step lookahead operator (``).

## Source correspondence

* ``, ``, ``, `` in
  `main.tex` (`arXiv:2105.09824v1`):
  `unitCube`, `IsHorizonMaximizer`, `exists_isHorizonMaximizer_unitCube`, `spatialSEKernel`,
  `temporalSEKernel`, `productSEKernel`, `forgettingTimeKernel`, `gpPosteriorMean₀`,
  `gpPosteriorVar₀`, `gpPosteriorStd₀`, `myopicPI`, `myopicEI`, `myopicUCB`.
* ``, ``, ``, `` in
  `main.tex` (`arXiv:2105.09824v1`):
  `reparamValueFunction`, `gpValueFunction`, `reparamValueFunction_id`,
  `reparamValueFunction_ucb`, `reparamValueFunction_ei`, `reparamValueFunction_indicatorPI`,
  `reparamValueFunction_linear_sub_eq`, `exists_linear_pi_utility_ne_cdf`, `mStepLookaheadAcq`.
* Remark 4.1 (`main.tex`, lines 980–983):
  `gpPosteriorVar₀_productSEKernel_ge`, `gpPosteriorVar₀_productSEKernel_pos`,
  `contDiff_gpPosteriorMean₀_productSEKernel`, `contDiff_gpPosteriorVar₀_productSEKernel`,
  `contDiff_gpPosteriorStd₀_productSEKernel`.
-/

public section

namespace Papers.arxiv_2105_09824

open Filter MeasureTheory Matrix PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Topology Real Matrix

/-! ### 1. Finite-Horizon Action-Context Domain and Problem Formulation -/

section DomainAndProblem

/-- Normalized $d$-dimensional action domain $\mathcal{X} = [0, 1]^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}

/-- Unfolding equation for `unitCube`. -/
lemma unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} := by
  rfl

/-- Membership criterion for `unitCube`. -/
@[simp, grind =]
lemma mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by
  rfl

/-- The zero vector belongs to the normalized action domain $[0, 1]^d$. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := by
  rw [mem_unitCube_iff]
  intro i
  simp

/-- The normalized action domain $\mathcal{X} = [0, 1]^d$ is nonempty for every dimension $d$. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, zero_mem_unitCube d⟩

/-- The normalized action domain $\mathcal{X} = [0, 1]^d$ is convex in `EuclideanSpace ℝ (Fin d)`.
-/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCube_iff] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · nlinarith
  · calc
      a * x i + b * y i ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith

/-- The normalized action domain $\mathcal{X} = [0, 1]^d$ is compact in `EuclideanSpace ℝ (Fin d)`.
-/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have heq : unitCube d = e.symm '' (Set.pi univ fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      rw [mem_unitCube_iff] at hx
      refine ⟨e x, ?_, by simp [e]⟩
      intro i _
      exact hx i
    · rintro ⟨y, hy, rfl⟩
      rw [mem_unitCube_iff]
      intro i
      exact hy i (mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

/-- An action $\mathbf{x}_T^* \in \mathcal{X}$ solves the target-horizon maximization problem
$\mathrm{arg\,max}_{\mathbf{x} \in \mathcal{X}} f(\mathbf{x}, T)$ (``). -/
def IsHorizonMaximizer {E τ : Type*} (f : E → τ → ℝ) (X : Set E) (T : τ) (xStar : E) : Prop :=
  xStar ∈ X ∧ IsMaxOn (fun x ↦ f x T) X xStar

/-- Unfolding characterization of `IsHorizonMaximizer`. -/
@[simp, grind =]
lemma isHorizonMaximizer_iff {E τ : Type*} (f : E → τ → ℝ) (X : Set E) (T : τ) (xStar : E) :
    IsHorizonMaximizer f X T xStar ↔ xStar ∈ X ∧ ∀ x ∈ X, f x T ≤ f xStar T := by
  simp [IsHorizonMaximizer, IsMaxOn, IsMaxFilter, eventually_principal]

/-- Any continuous oracle $f(\cdot, T)$ on the compact domain $\mathcal{X} = [0, 1]^d$ admits a
target-horizon maximizer $\mathbf{x}_T^* \in [0, 1]^d$. -/
theorem exists_isHorizonMaximizer_unitCube {d : ℕ} {τ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → τ → ℝ) (T : τ)
    (hcont : ContinuousOn (fun x ↦ f x T) (unitCube d)) :
    ∃ xStar, IsHorizonMaximizer f (unitCube d) T xStar := by
  obtain ⟨xStar, hxStar, hmax⟩ :=
    (isCompact_unitCube d).exists_isMaxOn (unitCube_nonempty d) hcont
  exact ⟨xStar, hxStar, hmax⟩

end DomainAndProblem

/-! ### 2. Canonical Squared-Exponential, Product Composite, and Forgetting Kernels -/

section Kernels

/-- Spatial squared-exponential covariance kernel
$k_{\mathbf{x}}(\mathbf{x}, \mathbf{x}'; \theta_{\mathbf{x}}) =
\exp\bigl(-\|\mathbf{x} - \mathbf{x}'\|^2 / (2\theta_{\mathbf{x}}^2)\bigr)$, instantiated from
`ProbabilityTheory.squaredExpKernel`. -/
noncomputable abbrev spatialSEKernel {E : Type*} [Norm E] [Sub E]
    (θx : ℝ) (x x' : E) : ℝ :=
  squaredExpKernel 1 θx x x'

/-- Temporal squared-exponential covariance kernel
$k_t(t, t'; \theta_t) = \exp\bigl(-|t - t'|^2 / (2\theta_t^2)\bigr)$, instantiated from
`ProbabilityTheory.squaredExpKernel`. -/
noncomputable abbrev temporalSEKernel (θt t t' : ℝ) : ℝ :=
  squaredExpKernel 1 θt t t'

/-- Product composite squared-exponential covariance kernel on the joint action-context space
$k((\mathbf{x}, t), (\mathbf{x}', t')) =
k_{\mathbf{x}}(\mathbf{x}, \mathbf{x}'; \theta_{\mathbf{x}}) \times k_t(t, t'; \theta_t)$,
instantiated from `ProbabilityTheory.anisoSquaredExpKernel`. -/
noncomputable abbrev productSEKernel {E : Type*} [Norm E] [Sub E]
    (θx θt : ℝ) (p p' : E × ℝ) : ℝ :=
  anisoSquaredExpKernel 1 θx θt p p'

/-- Explicit formula for `temporalSEKernel`. -/
lemma temporalSEKernel_eq_exp (θt t t' : ℝ) :
    temporalSEKernel θt t t' = Real.exp (-((t - t') ^ 2) / (2 * θt ^ 2)) := by
  rw [temporalSEKernel, squaredExpKernel_apply, one_mul, Real.norm_eq_abs, sq_abs]

/-- Factorization of `productSEKernel` as the product of spatial and temporal kernels. -/
theorem productSEKernel_eq_mul {E : Type*} [Norm E] [Sub E]
    (θx θt : ℝ) (p p' : E × ℝ) :
    productSEKernel θx θt p p' =
      spatialSEKernel θx p.1 p'.1 * temporalSEKernel θt p.2 p'.2 :=
  anisoSquaredExpKernel_eq_mul 1 θx θt p p'

/-- Absolute-value bound $|k((\mathbf{x}, t), (\mathbf{x}', t'))| \le k_t(t, t'; \theta_t)$. -/
theorem abs_productSEKernel_le_temporalSEKernel {E : Type*} [Norm E] [Sub E]
    (θx θt : ℝ) (p p' : E × ℝ) :
    |productSEKernel θx θt p p'| ≤ temporalSEKernel θt p.2 p'.2 := by
  rw [productSEKernel, abs_of_pos (anisoSquaredExpKernel_pos zero_lt_one θx θt p p'),
    anisoSquaredExpKernel_eq_mul]
  exact mul_le_of_le_one_left (squaredExpKernel_pos zero_lt_one θt p.2 p'.2).le
    (squaredExpKernel_le zero_le_one θx p.1 p'.1)

/-- Forgetting-factor temporal covariance kernel
$k_t(t_1, t_2) = (1 - \epsilon)^{|t_1 - t_2| / 2}$ connecting time-dependent BO to
Bogunovic et al. (Section 1, lines 390–393). -/
noncomputable def forgettingTimeKernel (ε t₁ t₂ : ℝ) : ℝ :=
  (1 - ε) ^ (|t₁ - t₂| / 2)

/-- Unfolding equation for `forgettingTimeKernel`. -/
lemma forgettingTimeKernel_def (ε t₁ t₂ : ℝ) :
    forgettingTimeKernel ε t₁ t₂ = (1 - ε) ^ (|t₁ - t₂| / 2) := by
  rfl

/-- Symmetry of `forgettingTimeKernel`. -/
theorem forgettingTimeKernel_comm (ε t₁ t₂ : ℝ) :
    forgettingTimeKernel ε t₁ t₂ = forgettingTimeKernel ε t₂ t₁ := by
  rw [forgettingTimeKernel_def, forgettingTimeKernel_def, abs_sub_comm]

/-- Unit diagonal identity $k_t(t, t) = 1$ for `forgettingTimeKernel`. -/
@[simp, grind =]
theorem forgettingTimeKernel_self (ε t : ℝ) :
    forgettingTimeKernel ε t t = 1 := by
  simp [forgettingTimeKernel_def]

/-- For $\epsilon \in (0, 1)$, the forgetting-factor temporal kernel takes values in $(0, 1]$. -/
theorem forgettingTimeKernel_mem_Ioc {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (t₁ t₂ : ℝ) :
    forgettingTimeKernel ε t₁ t₂ ∈ Ioc (0 : ℝ) 1 := by
  have hbase_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hbase_le : 1 - ε ≤ 1 := by linarith [hε.1]
  have hexp : 0 ≤ |t₁ - t₂| / 2 := by positivity
  rw [forgettingTimeKernel_def, mem_Ioc]
  exact ⟨Real.rpow_pos_of_pos hbase_pos _, Real.rpow_le_one hbase_pos.le hbase_le hexp⟩

/-- Ornstein--Uhlenbeck exponential representation of `forgettingTimeKernel` for $\epsilon < 1$. -/
theorem forgettingTimeKernel_eq_exp {ε : ℝ} (hε : ε < 1) (t₁ t₂ : ℝ) :
    forgettingTimeKernel ε t₁ t₂ = Real.exp ((Real.log (1 - ε) / 2) * |t₁ - t₂|) := by
  rw [forgettingTimeKernel_def, Real.rpow_def_of_pos (sub_pos.mpr hε)]
  ring_nf

/-- Exponential decay of the temporal squared-exponential kernel as $T \to \infty$ when
$\theta_t \ne 0$: $\lim_{T \to \infty} k_t(t, T; \theta_t) = 0$. -/
theorem tendsto_temporalSEKernel_atTop {θt : ℝ} (hθt : θt ≠ 0) (t : ℝ) :
    Tendsto (fun T ↦ temporalSEKernel θt t T) atTop (𝓝 0) := by
  simp_rw [temporalSEKernel_eq_exp]
  have hθ2 : 0 < 2 * θt ^ 2 := by positivity
  have hsub : Tendsto (fun T : ℝ ↦ T - t) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun T : ℝ ↦ (t - T) ^ 2) atTop atTop := by
    have heq : (fun T : ℝ ↦ (t - T) ^ 2) = fun T ↦ (T - t) ^ 2 := by
      ext T
      ring
    rw [heq]
    exact (tendsto_pow_atTop (by norm_num)).comp hsub
  have hdiv : Tendsto (fun T : ℝ ↦ (t - T) ^ 2 / (2 * θt ^ 2)) atTop atTop :=
    hsq.atTop_div_const hθ2
  have hneg : Tendsto (fun T : ℝ ↦ -((t - T) ^ 2) / (2 * θt ^ 2)) atTop atBot := by
    have heq : (fun T : ℝ ↦ -((t - T) ^ 2) / (2 * θt ^ 2)) =
        fun T ↦ -((t - T) ^ 2 / (2 * θt ^ 2)) := by
      ext T
      ring
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp hdiv
  exact Real.tendsto_exp_atBot.comp hneg

/-- Exponential decay of the temporal squared-exponential kernel as $t \to -\infty$ when
$\theta_t \ne 0$: $\lim_{t \to -\infty} k_t(t, T; \theta_t) = 0$. -/
theorem tendsto_temporalSEKernel_atBot {θt : ℝ} (hθt : θt ≠ 0) (T : ℝ) :
    Tendsto (fun t ↦ temporalSEKernel θt t T) atBot (𝓝 0) := by
  have hcomp : Tendsto (fun t : ℝ ↦ temporalSEKernel θt (-T) (-t)) atBot (𝓝 0) :=
    (tendsto_temporalSEKernel_atTop hθt (-T)).comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun t ↦ ?_
  simp only [temporalSEKernel_eq_exp]
  ring_nf

/-- Two-sided exponential decay of `temporalSEKernel` as $|t - T| \to \infty$ (along
`cocompact ℝ`) when $\theta_t \ne 0$. -/
theorem tendsto_temporalSEKernel_cocompact {θt : ℝ} (hθt : θt ≠ 0) (T : ℝ) :
    Tendsto (fun t ↦ temporalSEKernel θt t T) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop]
  refine (tendsto_temporalSEKernel_atBot hθt T).sup ?_
  have hcomm : (fun t : ℝ ↦ temporalSEKernel θt t T) = fun t ↦ temporalSEKernel θt T t := by
    ext t
    exact squaredExpKernel_comm 1 θt t T
  rw [hcomm]
  exact tendsto_temporalSEKernel_atTop hθt T

end Kernels

/-! ### 3. Zero-Mean GP Posterior Predictive Distribution and Smoothness (Remark 4.1) -/

section GPPosterior

variable {E τ : Type*} {n : ℕ}

/-- Zero-mean Gaussian process posterior predictive mean
$\mu_n(\mathbf{x}, t) = \mathbf{k}_n(\mathbf{x}, t)^\top
[\mathbf{K}_n + \sigma_\epsilon^2 \mathbf{I}]^{-1} \mathbf{y}_n$ (``), instantiated
from `ProbabilityTheory.gpPosteriorMean` with zero prior mean $m \equiv 0$. -/
noncomputable def gpPosteriorMean₀ (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ)
    (y : Fin n → ℝ) (σNoise : ℝ) (p : E × τ) : ℝ :=
  gpPosteriorMean (fun _ ↦ 0) k z σNoise y p

/-- Unfolding equation for `gpPosteriorMean₀`. -/
lemma gpPosteriorMean₀_def (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ)
    (y : Fin n → ℝ) (σNoise : ℝ) (p : E × τ) :
    gpPosteriorMean₀ k z y σNoise p =
      gpCrossCov k z p ⬝ᵥ ((nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2))⁻¹ *ᵥ y) := by
  rw [gpPosteriorMean₀, gpPosteriorMean_apply, zero_add]
  have hy : (y - fun _ : Fin n ↦ (0 : ℝ)) = y := by
    ext i
    simp
  rw [hy]

/-- For zero observations $\mathbf{y}_n = 0$, the GP posterior mean vanishes everywhere. -/
@[simp, grind =]
theorem gpPosteriorMean₀_zero_obs (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ)
    (σNoise : ℝ) (p : E × τ) :
    gpPosteriorMean₀ k z 0 σNoise p = 0 := by
  simp [gpPosteriorMean₀_def]

/-- Zero-mean Gaussian process posterior predictive variance
$\sigma_n^2(\mathbf{x}, t) = k((\mathbf{x}, t), (\mathbf{x}, t)) -
\mathbf{k}_n(\mathbf{x}, t)^\top [\mathbf{K}_n + \sigma_\epsilon^2 \mathbf{I}]^{-1}
\mathbf{k}_n(\mathbf{x}, t)$ (``), abbreviated to `ProbabilityTheory.gpPosteriorVar`.
-/
noncomputable abbrev gpPosteriorVar₀ (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ)
    (σNoise : ℝ) (p : E × τ) : ℝ :=
  gpPosteriorVar k z σNoise p

/-- Zero-mean Gaussian process posterior predictive standard deviation
$\sigma_n(\mathbf{x}, t) = \sqrt{\sigma_n^2(\mathbf{x}, t)}$ (``), abbreviated to
`ProbabilityTheory.gpPosteriorStd`. -/
noncomputable abbrev gpPosteriorStd₀ (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ)
    (σNoise : ℝ) (p : E × τ) : ℝ :=
  gpPosteriorStd k z σNoise p

/-- Explicit formula for `gpPosteriorVar₀`. -/
lemma gpPosteriorVar₀_eq (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ)
    (σNoise : ℝ) (p : E × τ) :
    gpPosteriorVar₀ k z σNoise p =
      k p p - gpCrossCov k z p ⬝ᵥ
        ((nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2))⁻¹ *ᵥ gpCrossCov k z p) := by
  rw [gpPosteriorVar₀, gpPosteriorVar_apply, gpPosteriorCov_apply]

private lemma isCovarianceKernel_symm {k : (E × τ) → (E × τ) → ℝ}
    (hk : IsCovarianceKernel k) (p q : E × τ) : k p q = k q p := by
  have hpsd := posSemidef_gpGramMatrix hk ![p, q]
  have hherm := hpsd.isHermitian
  have h := congr_fun (congr_fun hherm 0) 1
  simpa [Matrix.conjTranspose_apply, gpGramMatrix_apply] using h.symm

private lemma quadForm_gpGramMatrix_le_card_mul_sum_sq
    {k : (E × τ) → (E × τ) → ℝ} (hk_le : ∀ p q, |k p q| ≤ 1)
    (z : Fin n → E × τ) (u : Fin n → ℝ) :
    u ⬝ᵥ (gpGramMatrix k z *ᵥ u) ≤ (n : ℝ) * ∑ i : Fin n, u i ^ 2 := by
  have h1 : u ⬝ᵥ (gpGramMatrix k z *ᵥ u) ≤ (∑ i : Fin n, |u i|) ^ 2 := by
    calc
      u ⬝ᵥ (gpGramMatrix k z *ᵥ u)
          = ∑ i : Fin n, ∑ j : Fin n, u i * (k (z i) (z j) * u j) := by
            simp only [dotProduct, mulVec, gpGramMatrix_apply, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hle : u i * (k (z i) (z j) * u j) ≤ |u i * (k (z i) (z j) * u j)| :=
              le_abs_self _
            rw [abs_mul, abs_mul] at hle
            have hkb := hk_le (z i) (z j)
            have hmul : |k (z i) (z j)| * |u j| ≤ 1 * |u j| :=
              mul_le_mul_of_nonneg_right hkb (abs_nonneg _)
            rw [one_mul] at hmul
            exact hle.trans (mul_le_mul_of_nonneg_left hmul (abs_nonneg _))
      _ = (∑ i : Fin n, |u i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
  have hcs : (∑ i : Fin n, |u i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, u i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |u i|)
    simpa [Finset.card_univ, Fintype.card_fin, sq_abs] using h
  exact h1.trans hcs

/-- Uniform strict positive lower bound on the posterior predictive variance for any covariance
kernel $k$ with unit diagonal $k(p, p) = 1$, $|k(p, q)| \le 1$, and nonzero noise $\sigma_\epsilon
\ne 0$:
$$\sigma_n^2(p) \ge \frac{\sigma_\epsilon^2}{n + \sigma_\epsilon^2} > 0.$$ -/
theorem gpPosteriorVar₀_ge_of_isCovarianceKernel
    {k : (E × τ) → (E × τ) → ℝ} (hk : IsCovarianceKernel k)
    (hk_diag : ∀ p, k p p = 1) (hk_le : ∀ p q, |k p q| ≤ 1)
    (z : Fin n → E × τ) {σNoise : ℝ} (hσ : σNoise ≠ 0) (p : E × τ) :
    σNoise ^ 2 / ((n : ℝ) + σNoise ^ 2) ≤ gpPosteriorVar₀ k z σNoise p := by
  have hσ2_pos : 0 < σNoise ^ 2 := sq_pos_of_ne_zero hσ
  by_cases hn : n = 0
  · subst hn
    rw [gpPosteriorVar₀_eq, hk_diag p]
    simp [div_self hσ2_pos.ne']
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hden_pos : 0 < (n : ℝ) + σNoise ^ 2 := by positivity
    set c : ℝ := (n : ℝ) / ((n : ℝ) + σNoise ^ 2)
    have hc_pos : 0 < c := div_pos hn_pos hden_pos
    have hK_posDef : (nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2)).PosDef :=
      posDef_nuggetMatrix_gpGramMatrix hk z hσ
    have hblock : (Matrix.fromBlocks (nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2))
        (Matrix.of fun i (_ : Fin 1) ↦ gpCrossCov k z p i)
        (Matrix.of fun (_ : Fin 1) j ↦ gpCrossCov k z p j)
        (Matrix.of fun (_ _ : Fin 1) ↦ c)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w ↦ ?_⟩
      · ext (i | i) (j | j)
        · simp [Matrix.conjTranspose_apply, nuggetMatrix_apply, gpGramMatrix_apply,
            isCovarianceKernel_symm hk, Matrix.one_apply, eq_comm]
        · simp [Matrix.conjTranspose_apply, gpCrossCov_apply]
        · simp [Matrix.conjTranspose_apply, gpCrossCov_apply]
        · simp [Matrix.conjTranspose_apply]
      · let u : Fin n → ℝ := fun i ↦ w (Sum.inl i)
        let t : ℝ := w (Sum.inr 0)
        have hsymm : ∀ i, k p (z i) = k (z i) p := fun i ↦ isCovarianceKernel_symm hk p (z i)
        have hquad : star w ⬝ᵥ ((Matrix.fromBlocks (nuggetMatrix (gpGramMatrix k z) (σNoise ^ 2))
            (Matrix.of fun i (_ : Fin 1) ↦ gpCrossCov k z p i)
            (Matrix.of fun (_ : Fin 1) j ↦ gpCrossCov k z p j)
            (Matrix.of fun (_ _ : Fin 1) ↦ c)) *ᵥ w) =
            u ⬝ᵥ (gpGramMatrix k z *ᵥ u) + σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) +
              2 * t * (u ⬝ᵥ gpCrossCov k z p) + c * t ^ 2 := by
          simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.of_apply, nuggetMatrix_apply, u, t]
          have hdiag_sum :
              ∑ x : Fin n, w (Sum.inl x) *
                (∑ y : Fin n, (gpGramMatrix k z x y + σNoise ^ 2 * (1 : Matrix _ _ ℝ) x y) *
                  w (Sum.inl y)) =
              ∑ x : Fin n, w (Sum.inl x) * (∑ y : Fin n, gpGramMatrix k z x y * w (Sum.inl y)) +
                σNoise ^ 2 * ∑ x : Fin n, w (Sum.inl x) ^ 2 := by
            have h1 : ∀ x : Fin n,
                ∑ y : Fin n, (gpGramMatrix k z x y + σNoise ^ 2 * (1 : Matrix _ _ ℝ) x y) *
                  w (Sum.inl y) =
                (∑ y : Fin n, gpGramMatrix k z x y * w (Sum.inl y)) +
                  σNoise ^ 2 * w (Sum.inl x) := by
              intro x
              simp_rw [add_mul]
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hyx
                simp [Matrix.one_apply_ne (Ne.symm hyx)]
              · intro hx
                exact absurd (Finset.mem_univ x) hx
            simp_rw [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hdiag_sum]
          have hcross : ∑ x : Fin n, w (Sum.inl x) * (gpCrossCov k z p x * w (Sum.inr 0)) =
              w (Sum.inr 0) * ∑ x : Fin n, w (Sum.inl x) * gpCrossCov k z p x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          have hcross2 : w (Sum.inr 0) * ∑ x : Fin n, gpCrossCov k z p x * w (Sum.inl x) =
              w (Sum.inr 0) * ∑ x : Fin n, w (Sum.inl x) * gpCrossCov k z p x := by
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          rw [hcross, hcross2]
          ring
        rw [hquad]
        let zExt : Fin (n + 1) → E × τ := Fin.snoc z p
        let vExt : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ c⁻¹ * u i) t
        have hpsd := (posSemidef_gpGramMatrix hk zExt)
        have hnonneg : 0 ≤ star vExt ⬝ᵥ (gpGramMatrix k zExt *ᵥ vExt) := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
          exact hpsd.2 vExt
        have hexpand : star vExt ⬝ᵥ (gpGramMatrix k zExt *ᵥ vExt) =
            c⁻¹ ^ 2 * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) +
              2 * c⁻¹ * t * (u ⬝ᵥ gpCrossCov k z p) + t ^ 2 := by
          simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_castSucc,
            gpGramMatrix_apply, zExt, vExt, Fin.snoc_castSucc, Fin.snoc_last,
            hk_diag p, gpCrossCov_apply]
          have hA : ∑ i : Fin n, c⁻¹ * u i *
              ((∑ j : Fin n, k (z i) (z j) * (c⁻¹ * u j)) + k (z i) p * t) =
              c⁻¹ ^ 2 * (∑ i : Fin n, u i * ∑ j : Fin n, k (z i) (z j) * u j) +
                c⁻¹ * t * (∑ i : Fin n, u i * k (z i) p) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
          have hB : t * ((∑ j : Fin n, k p (z j) * (c⁻¹ * u j)) + 1 * t) =
              c⁻¹ * t * (∑ j : Fin n, u j * k (z j) p) + t ^ 2 := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hsymm j]
              ring
            · ring
          rw [hA, hB]
          ring
        rw [hexpand] at hnonneg
        have hcmul : 0 ≤ c * (c⁻¹ ^ 2 * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) +
            2 * c⁻¹ * t * (u ⬝ᵥ gpCrossCov k z p) + t ^ 2) :=
          mul_nonneg hc_pos.le hnonneg
        have hrem : 0 ≤ σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) -
            (σNoise ^ 2 / (n : ℝ)) * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) := by
          have hbound := quadForm_gpGramMatrix_le_card_mul_sum_sq hk_le z u
          have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg hσ2_pos.le hn_pos.le)
          have hsimp : σNoise ^ 2 / (n : ℝ) * ((n : ℝ) * ∑ i : Fin n, u i ^ 2) =
              σNoise ^ 2 * ∑ i : Fin n, u i ^ 2 := by
            field_simp [hn_pos.ne']
          linarith
        have hdecomp :
            u ⬝ᵥ (gpGramMatrix k z *ᵥ u) + σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) +
              2 * t * (u ⬝ᵥ gpCrossCov k z p) + c * t ^ 2 =
            c * (c⁻¹ ^ 2 * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) +
              2 * c⁻¹ * t * (u ⬝ᵥ gpCrossCov k z p) + t ^ 2) +
            (σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) -
              (σNoise ^ 2 / (n : ℝ)) * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u))) := by
          have hc_inv : c⁻¹ = 1 + σNoise ^ 2 / (n : ℝ) := by
            dsimp [c]
            field_simp [hn_pos.ne', hden_pos.ne']
          have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
          calc
            u ⬝ᵥ (gpGramMatrix k z *ᵥ u) + σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) +
                2 * t * (u ⬝ᵥ gpCrossCov k z p) + c * t ^ 2
                = (1 + σNoise ^ 2 / (n : ℝ)) * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) +
                    2 * t * (u ⬝ᵥ gpCrossCov k z p) + c * t ^ 2 +
                    (σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) -
                      (σNoise ^ 2 / (n : ℝ)) * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u))) := by ring
            _ = c⁻¹ * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) +
                  2 * (c * c⁻¹) * t * (u ⬝ᵥ gpCrossCov k z p) + c * t ^ 2 +
                  (σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) -
                    (σNoise ^ 2 / (n : ℝ)) * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u))) := by
                  rw [hcc, mul_one, hc_inv]
            _ = c * (c⁻¹ ^ 2 * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) +
                  2 * c⁻¹ * t * (u ⬝ᵥ gpCrossCov k z p) + t ^ 2) +
                  (σNoise ^ 2 * (∑ i : Fin n, u i ^ 2) -
                    (σNoise ^ 2 / (n : ℝ)) * (u ⬝ᵥ (gpGramMatrix k z *ᵥ u))) := by
                  have hcc2 : c * c⁻¹ ^ 2 = c⁻¹ := by
                    calc c * c⁻¹ ^ 2 = (c * c⁻¹) * c⁻¹ := by ring
                    _ = c⁻¹ := by rw [hcc, one_mul]
                  linear_combination -(u ⬝ᵥ (gpGramMatrix k z *ᵥ u)) * hcc2
        linarith
    have hschur := schurComplement_nonneg_of_fromBlocks_posSemidef hK_posDef hblock
    rw [gpPosteriorVar₀_eq, hk_diag p]
    have hc_sub : 1 - c = σNoise ^ 2 / ((n : ℝ) + σNoise ^ 2) := by
      dsimp [c]
      field_simp [hden_pos.ne']
      ring
    linarith

end GPPosterior

section GPPosteriorSmoothness

variable {n : ℕ}

/-- Uniform strict positivity of `gpPosteriorVar₀` for `productSEKernel` whenever
$\theta_{\mathbf{x}} \ne 0$, $\theta_t \ne 0$, and $\sigma_\epsilon \ne 0$. -/
theorem gpPosteriorVar₀_productSEKernel_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (p : E × ℝ) :
    σNoise ^ 2 / ((n : ℝ) + σNoise ^ 2) ≤
      gpPosteriorVar₀ (productSEKernel θx θt) z σNoise p := by
  refine gpPosteriorVar₀_ge_of_isCovarianceKernel
    (isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt)
    (fun q ↦ anisoSquaredExpKernel_self 1 θx θt q)
    (fun q r ↦ ?_) z hσ p
  rw [abs_of_pos (anisoSquaredExpKernel_pos zero_lt_one θx θt q r)]
  exact anisoSquaredExpKernel_le zero_le_one θx θt q r

/-- Strict positivity of `gpPosteriorVar₀` for `productSEKernel`. -/
theorem gpPosteriorVar₀_productSEKernel_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (p : E × ℝ) :
    0 < gpPosteriorVar₀ (productSEKernel θx θt) z σNoise p := by
  have hpos : 0 < σNoise ^ 2 / ((n : ℝ) + σNoise ^ 2) := by
    have hσ2 : 0 < σNoise ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  exact hpos.trans_le (gpPosteriorVar₀_productSEKernel_ge hθx hθt hσ z p)

/-- Strict positivity of `gpPosteriorStd₀` for `productSEKernel`. -/
theorem gpPosteriorStd₀_productSEKernel_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (p : E × ℝ) :
    0 < gpPosteriorStd₀ (productSEKernel θx θt) z σNoise p := by
  rw [gpPosteriorStd₀, gpPosteriorStd_apply]
  exact Real.sqrt_pos.mpr (gpPosteriorVar₀_productSEKernel_pos hθx hθt hσ z p)

/-- **Remark 4.1 (`main.tex`, lines 980–983)**: for any $C^m$ prior covariance kernel $k$, the
zero-mean GP posterior mean $\mu_n$ is $C^m$ on $E \times \mathbb{R}$. -/
theorem contDiff_gpPosteriorMean₀
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × ℝ) → (E × ℝ) → ℝ} {m : WithTop ℕ∞}
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (σNoise : ℝ)
    (hk : ∀ i : Fin n, ContDiff ℝ m (fun p ↦ k (z i) p)) :
    ContDiff ℝ m (gpPosteriorMean₀ k z y σNoise) :=
  contDiff_gpPosteriorMean σNoise y contDiff_const hk

/-- **Remark 4.1 (`main.tex`, lines 980–983)**: for any $C^m$ prior covariance kernel $k$ with
strictly positive posterior variance $\sigma_n^2 > 0$, the GP posterior standard deviation
$\sigma_n = \sqrt{\sigma_n^2}$ is $C^m$ on $E \times \mathbb{R}$. -/
theorem contDiff_gpPosteriorStd₀
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × ℝ) → (E × ℝ) → ℝ} {m : WithTop ℕ∞}
    (z : Fin n → E × ℝ) (σNoise : ℝ)
    (hdiag : ContDiff ℝ m (fun p ↦ k p p))
    (hk : ∀ i : Fin n, ContDiff ℝ m (fun p ↦ k (z i) p))
    (hvar_pos : ∀ p, 0 < gpPosteriorVar₀ k z σNoise p) :
    ContDiff ℝ m (gpPosteriorStd₀ k z σNoise) := by
  have hvar : ContDiff ℝ m (gpPosteriorVar₀ k z σNoise) :=
    contDiff_gpPosteriorVar σNoise hdiag hk
  have hfun : gpPosteriorStd₀ k z σNoise = fun p ↦ √(gpPosteriorVar₀ k z σNoise p) := by
    ext p
    exact gpPosteriorStd_apply k z σNoise p
  rw [hfun]
  exact hvar.sqrt fun p ↦ (hvar_pos p).ne'

/-- Smoothness (`ContDiff ℝ m`) of `productSEKernel` in its second argument. -/
theorem contDiff_productSEKernel_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θx θt : ℝ) (m : WithTop ℕ∞) (q : E × ℝ) :
    ContDiff ℝ m (fun p : E × ℝ ↦ productSEKernel θx θt q p) := by
  have h1 : ContDiff ℝ m (fun p : E × ℝ ↦ squaredExpKernel (V := E) 1 θx q.1 p.1) :=
    (contDiff_squaredExpKernel (F := E) 1 θx m).comp (f := fun p : E × ℝ ↦ (q.1, p.1))
      (contDiff_const.prodMk contDiff_fst)
  have h2 : ContDiff ℝ m (fun p : E × ℝ ↦ squaredExpKernel (V := ℝ) 1 θt q.2 p.2) :=
    (contDiff_squaredExpKernel (F := ℝ) 1 θt m).comp (f := fun p : E × ℝ ↦ (q.2, p.2))
      (contDiff_const.prodMk contDiff_snd)
  have hfun : (fun p : E × ℝ ↦ productSEKernel θx θt q p) =
      fun p ↦ squaredExpKernel (V := E) 1 θx q.1 p.1 * squaredExpKernel (V := ℝ) 1 θt q.2 p.2 := by
    ext p
    exact productSEKernel_eq_mul θx θt q p
  rw [hfun]
  exact h1.mul h2

/-- **Remark 4.1 (`main.tex`, lines 980–983)** for `productSEKernel`: the GP posterior mean $\mu_n$
is $C^\infty$ on $E \times \mathbb{R}$. -/
theorem contDiff_gpPosteriorMean₀_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θx θt : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (σNoise : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise) :=
  contDiff_gpPosteriorMean₀ z y σNoise fun i ↦ contDiff_productSEKernel_right θx θt m (z i)

/-- **Remark 4.1 (`main.tex`, lines 980–983)** for `productSEKernel`: the GP posterior variance
$\sigma_n^2$ is $C^\infty$ on $E \times \mathbb{R}$. -/
theorem contDiff_gpPosteriorVar₀_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θx θt : ℝ) (z : Fin n → E × ℝ) (σNoise : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (gpPosteriorVar₀ (productSEKernel θx θt) z σNoise) :=
  contDiff_gpPosteriorVar σNoise
    (by
      have h : (fun p : E × ℝ ↦ productSEKernel θx θt p p) = fun _ ↦ 1 := by
        ext p
        exact anisoSquaredExpKernel_self 1 θx θt p
      rw [h]
      exact contDiff_const)
    (fun i ↦ contDiff_productSEKernel_right θx θt m (z i))

/-- **Remark 4.1 (`main.tex`, lines 980–983)** for `productSEKernel`: the GP posterior standard
deviation $\sigma_n$ is $C^\infty$ on $E \times \mathbb{R}$ whenever $\theta_{\mathbf{x}} \ne 0$,
$\theta_t \ne 0$, and $\sigma_\epsilon \ne 0$. -/
theorem contDiff_gpPosteriorStd₀_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (gpPosteriorStd₀ (productSEKernel θx θt) z σNoise) :=
  contDiff_gpPosteriorStd₀ z σNoise
    (by
      have h : (fun p : E × ℝ ↦ productSEKernel θx θt p p) = fun _ ↦ 1 := by
        ext p
        exact anisoSquaredExpKernel_self 1 θx θt p
      rw [h]
      exact contDiff_const)
    (fun i ↦ contDiff_productSEKernel_right θx θt m (z i))
    (gpPosteriorVar₀_productSEKernel_pos hθx hθt hσ z)

end GPPosteriorSmoothness

/-! ### 4. Myopic Acquisition Functions and Generalized Value Functions -/

section MyopicAndValueFunctions

/-- Myopic probability of improvement acquisition function
$\alpha_{\mathrm{PI}}(\mathbf{x}, t) = \Phi(z)$ with $z = (\mu_n(\mathbf{x}, t) - \xi) /
\sigma_n(\mathbf{x}, t)$ (``). -/
noncomputable def myopicPI (μ σ ξ : ℝ) : ℝ :=
  gaussianProbImprovement μ ξ σ

/-- Unfolding equation for `myopicPI`. -/
lemma myopicPI_def (μ σ ξ : ℝ) :
    myopicPI μ σ ξ = cdf (gaussianReal 0 1) ((μ - ξ) / σ) := by
  rw [myopicPI, gaussianProbImprovement_def, standardizedImprovement_def]

/-- Myopic expected improvement acquisition function
$\alpha_{\mathrm{EI}}(\mathbf{x}, t) = z\sigma_n(\mathbf{x}, t)\Phi(z) +
\sigma_n(\mathbf{x}, t)\phi(z)$ for $\sigma_n(\mathbf{x}, t) > 0$, and
$\max(\mu_n(\mathbf{x}, t) - \xi, 0)$ for $\sigma_n(\mathbf{x}, t) \le 0$
(``). -/
noncomputable def myopicEI (μ σ ξ : ℝ) : ℝ :=
  expectedImprovement μ ξ σ

/-- Unfolding equation for `myopicEI` when $\sigma > 0$, matching equation (1.3)
$z\sigma\Phi(z) + \sigma\phi(z)$ with $z = (\mu - \xi)/\sigma$. -/
theorem myopicEI_of_pos {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    myopicEI μ σ ξ =
      ((μ - ξ) / σ) * σ * cdf (gaussianReal 0 1) ((μ - ξ) / σ) +
        σ * gaussianPDFReal 0 1 ((μ - ξ) / σ) := by
  rw [myopicEI, expectedImprovement_of_pos hσ, standardizedImprovement_def,
    div_mul_cancel₀ _ hσ.ne']

/-- Myopic upper confidence bound acquisition function
$\alpha_{\mathrm{UCB}}(\mathbf{x}, t) = \mu_n(\mathbf{x}, t) + \beta^{1/2}\sigma_n(\mathbf{x}, t)$
(``). -/
noncomputable def myopicUCB (μ σ β : ℝ) : ℝ :=
  μ + √β * σ

/-- Unfolding equation for `myopicUCB`. -/
lemma myopicUCB_def (μ σ β : ℝ) :
    myopicUCB μ σ β = μ + √β * σ := by
  rfl

/-- Reparameterized Gaussian value function
$\upsilon(\mu, \sigma; h) = \mathbb{E}_{\gamma \sim \mathcal{N}(0, 1)}[h(\mu + \sigma \gamma)] =
\int_{\mathbb{R}} h(\mu + \sigma \gamma)\,\phi(\gamma)\,\mathrm{d}\gamma$
(`` and Remark 4.1). -/
noncomputable def reparamValueFunction (h : ℝ → ℝ) (μ σ : ℝ) : ℝ :=
  ∫ γ : ℝ, h (μ + σ * γ) * gaussianPDFReal 0 1 γ

/-- Unfolding equation for `reparamValueFunction`. -/
lemma reparamValueFunction_def (h : ℝ → ℝ) (μ σ : ℝ) :
    reparamValueFunction h μ σ = ∫ γ : ℝ, h (μ + σ * γ) * gaussianPDFReal 0 1 γ := by
  rfl

/-- Generalized Gaussian process value function
$\upsilon_n(\mathbf{x}, t; h) = \mathbb{E}_{y \sim Y \mid \mathcal{D}_n}[h(y(\mathbf{x}, t))]$
evaluated at the GP posterior predictive mean $\mu_n(\mathbf{x}, t)$ and standard deviation
$\sigma_n(\mathbf{x}, t)$ (``). -/
noncomputable def gpValueFunction {E τ : Type*} {n : ℕ}
    (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ) (y : Fin n → ℝ)
    (σNoise : ℝ) (h : ℝ → ℝ) (p : E × τ) : ℝ :=
  reparamValueFunction h (gpPosteriorMean₀ k z y σNoise p) (gpPosteriorStd₀ k z σNoise p)

/-- Unfolding equation for `gpValueFunction`. -/
lemma gpValueFunction_def {E τ : Type*} {n : ℕ}
    (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ) (y : Fin n → ℝ)
    (σNoise : ℝ) (h : ℝ → ℝ) (p : E × τ) :
    gpValueFunction k z y σNoise h p =
      reparamValueFunction h (gpPosteriorMean₀ k z y σNoise p)
        (gpPosteriorStd₀ k z σNoise p) := by
  rfl

private lemma gaussianPDFReal_zero_one_neg (γ : ℝ) :
    gaussianPDFReal 0 1 (-γ) = gaussianPDFReal 0 1 γ := by
  simp [gaussianPDFReal_def]

private lemma continuous_gaussianPDFReal_zero_one :
    Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun γ : ℝ ↦ (√(2 * π * (1 : ℝ)))⁻¹ * Real.exp (-(γ - 0) ^ 2 / (2 * (1 : ℝ))) := by
    ext γ
    simp [gaussianPDFReal_def]
  rw [h]
  fun_prop

private lemma integral_comp_neg_eq (f : ℝ → ℝ) :
    (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
  have h := Measure.integral_comp_mul_left f (-1 : ℝ)
  simpa using h

/-- Integrability of $\gamma \mapsto |\gamma| \phi(\gamma)$ on $\mathbb{R}$. -/
theorem integrable_abs_mul_gaussianPDFReal_zero_one :
    Integrable (fun γ : ℝ ↦ |γ| * gaussianPDFReal 0 1 γ) := by
  have hpos := integrable_improvement_mul_gaussianPDFReal 0 0 (-1)
  have hneg := integrable_improvement_mul_gaussianPDFReal 0 0 1
  refine (hpos.add hneg).congr (ae_of_all _ fun γ ↦ ?_)
  simp only [Pi.add_apply]
  rcases le_total 0 γ with hγ | hγ
  · have h1 : max (0 - (0 + -1 * γ)) 0 = γ := by simpa using max_eq_left hγ
    have h2 : max (0 - (0 + 1 * γ)) 0 = 0 := by simpa using max_eq_right (neg_nonpos.mpr hγ)
    rw [h1, h2, abs_of_nonneg hγ]
    ring
  · have h1 : max (0 - (0 + -1 * γ)) 0 = 0 := by simpa using max_eq_right hγ
    have h2 : max (0 - (0 + 1 * γ)) 0 = -γ := by simpa using max_eq_left (neg_nonneg.mpr hγ)
    rw [h1, h2, abs_of_nonpos hγ]
    ring

private lemma integrable_id_mul_gaussianPDFReal_zero_one :
    Integrable (fun γ : ℝ ↦ γ * gaussianPDFReal 0 1 γ) := by
  refine integrable_abs_mul_gaussianPDFReal_zero_one.mono'
    (continuous_id.mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
    (ae_of_all _ fun γ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 γ)]

private lemma integrable_affine_mul_gaussianPDFReal_zero_one (μ σ : ℝ) :
    Integrable (fun γ : ℝ ↦ (μ + σ * γ) * gaussianPDFReal 0 1 γ) := by
  have hsum := ((integrable_gaussianPDFReal 0 1).const_mul μ).add
    (integrable_id_mul_gaussianPDFReal_zero_one.const_mul σ)
  exact hsum.congr (ae_of_all _ fun γ ↦ by dsimp; ring)

private lemma integral_id_mul_gaussianPDFReal_zero_one :
    ∫ γ : ℝ, γ * gaussianPDFReal 0 1 γ = 0 := by
  have hneg := integral_comp_neg_eq (fun γ : ℝ ↦ γ * gaussianPDFReal 0 1 γ)
  have heq : (∫ γ : ℝ, -γ * gaussianPDFReal 0 1 (-γ)) =
      -(∫ γ : ℝ, γ * gaussianPDFReal 0 1 γ) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
    dsimp only
    rw [gaussianPDFReal_zero_one_neg]
    ring
  linarith

/-- For the identity utility function $h(y) = y$, the value function equals the posterior mean:
$\upsilon(\mathbf{x}, t) = \mu(\mathbf{x}, t)$ (Section 2, line 502). -/
@[simp, grind =]
theorem reparamValueFunction_id (μ σ : ℝ) :
    reparamValueFunction (fun y ↦ y) μ σ = μ := by
  rw [reparamValueFunction_def]
  have h1 : Integrable (fun γ : ℝ ↦ μ * gaussianPDFReal 0 1 γ) :=
    (integrable_gaussianPDFReal 0 1).const_mul μ
  have h2 : Integrable (fun γ : ℝ ↦ σ * (γ * gaussianPDFReal 0 1 γ)) :=
    integrable_id_mul_gaussianPDFReal_zero_one.const_mul σ
  have hfun : (fun γ : ℝ ↦ (μ + σ * γ) * gaussianPDFReal 0 1 γ) =
      fun γ : ℝ ↦ μ * gaussianPDFReal 0 1 γ + σ * (γ * gaussianPDFReal 0 1 γ) := by
    ext γ
    ring
  rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, integral_id_mul_gaussianPDFReal_zero_one]
  ring

/-- For the upper confidence bound utility function
$h(y; \beta) = y + \beta^{1/2}\sigma(\mathbf{x}, t)$, the value function recovers the myopic UCB
acquisition function $\mu(\mathbf{x}, t) + \beta^{1/2}\sigma(\mathbf{x}, t)$
(``, line 496). -/
theorem reparamValueFunction_ucb (μ σ β : ℝ) :
    reparamValueFunction (fun y ↦ y + √β * σ) μ σ = myopicUCB μ σ β := by
  rw [reparamValueFunction_def]
  have h1 := integrable_affine_mul_gaussianPDFReal_zero_one μ σ
  have h2 : Integrable (fun γ : ℝ ↦ (√β * σ) * gaussianPDFReal 0 1 γ) :=
    (integrable_gaussianPDFReal 0 1).const_mul (√β * σ)
  have hfun : (fun γ : ℝ ↦ (μ + σ * γ + √β * σ) * gaussianPDFReal 0 1 γ) =
      fun γ : ℝ ↦ (μ + σ * γ) * gaussianPDFReal 0 1 γ + (√β * σ) * gaussianPDFReal 0 1 γ := by
    ext γ
    ring
  have hid := reparamValueFunction_id μ σ
  rw [reparamValueFunction_def] at hid
  rw [hfun, integral_add h1 h2, hid, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one, myopicUCB_def]

/-- For the expected improvement utility function $h(y; \xi) = [y - \xi]^+ = \max(y - \xi, 0)$ and
$\sigma \ge 0$, the value function recovers the myopic EI acquisition function
$\alpha_{\mathrm{EI}}(\mathbf{x}, t)$ (``, line 493). -/
theorem reparamValueFunction_ei (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (ξ : ℝ) :
    reparamValueFunction (fun y ↦ max (y - ξ) 0) μ σ = myopicEI μ σ ξ := by
  rw [myopicEI, expectedImprovement_eq_integral_of_nonneg μ ξ hσ, reparamValueFunction_def,
    ← integral_comp_neg_eq (fun γ : ℝ ↦ max (μ - (ξ + σ * γ)) 0 * gaussianPDFReal 0 1 γ)]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_zero_one_neg]
  have harg : μ + σ * γ - ξ = μ - (ξ + σ * -γ) := by ring
  rw [harg]

/-- Indicator utility function $h_{\mathrm{PI}}(y; \xi) = \mathbf{1}_{[\xi, \infty)}(y)$ for the
repaired probability-of-improvement value function in equation (2.2)
(``). -/
noncomputable def indicatorImprovement (ξ y : ℝ) : ℝ :=
  (Ici ξ).indicator (fun _ ↦ 1) y

/-- Unfolding equation for `indicatorImprovement`. -/
lemma indicatorImprovement_def (ξ y : ℝ) :
    indicatorImprovement ξ y = (Ici ξ).indicator (fun _ ↦ 1) y := by
  rfl

/-- For the repaired indicator utility $h_{\mathrm{PI}}(y; \xi) = \mathbf{1}_{[\xi, \infty)}(y)$ and
$\sigma > 0$, the value function recovers the probability of improvement
$\upsilon(\mathbf{x}, t; \xi) = \Phi((\mu - \xi)/\sigma)$ (``). -/
theorem reparamValueFunction_indicatorPI (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    reparamValueFunction (indicatorImprovement ξ) μ σ = myopicPI μ σ ξ := by
  rw [reparamValueFunction_def, myopicPI_def,
    ← integral_comp_neg_eq
      (fun γ : ℝ ↦ indicatorImprovement ξ (μ + σ * γ) * gaussianPDFReal 0 1 γ)]
  have hset : (fun γ : ℝ ↦ indicatorImprovement ξ (μ + σ * -γ) * gaussianPDFReal 0 1 (-γ)) =
      (Iic ((μ - ξ) / σ)).indicator (gaussianPDFReal 0 1) := by
    ext γ
    rw [gaussianPDFReal_zero_one_neg, indicatorImprovement_def]
    by_cases hγ : γ ≤ (μ - ξ) / σ
    · have hξ : ξ ≤ μ + σ * -γ := by
        have hmul := (le_div_iff₀ hσ).mp hγ
        linarith
      rw [indicator_of_mem (mem_Ici.mpr hξ), indicator_of_mem (mem_Iic.mpr hγ), one_mul]
    · have hξ : ¬(ξ ≤ μ + σ * -γ) := by
        intro hle
        apply hγ
        rw [le_div_iff₀ hσ]
        linarith
      rw [indicator_of_notMem (by simpa [mem_Ici] using hξ),
        indicator_of_notMem (by simpa [mem_Iic] using hγ), zero_mul]
  rw [hset, integral_indicator measurableSet_Iic, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun z _ ↦
      gaussianPDFReal_nonneg 0 1 z)]

/-- Taking the Gaussian expectation of the literal linear utility
$h(y; \xi) = y - \xi$ in equation (2.2) (``, line 490) yields
$\mu - \xi$. -/
theorem reparamValueFunction_linear_sub_eq (μ σ ξ : ℝ) :
    reparamValueFunction (fun y ↦ y - ξ) μ σ = μ - ξ := by
  rw [reparamValueFunction_def]
  have h1 := integrable_affine_mul_gaussianPDFReal_zero_one μ σ
  have h2 : Integrable (fun γ : ℝ ↦ ξ * gaussianPDFReal 0 1 γ) :=
    (integrable_gaussianPDFReal 0 1).const_mul ξ
  have hfun : (fun γ : ℝ ↦ (μ + σ * γ - ξ) * gaussianPDFReal 0 1 γ) =
      fun γ : ℝ ↦ (μ + σ * γ) * gaussianPDFReal 0 1 γ - ξ * gaussianPDFReal 0 1 γ := by
    ext γ
    ring
  have hid := reparamValueFunction_id μ σ
  rw [reparamValueFunction_def] at hid
  rw [hfun, integral_sub h1 h2, hid, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

/-- Counterexample to the literal linear `PI` utility $h(y; \xi) = y - \xi$ in equation (2.2)
(``, line 490 of `main.tex` in `arXiv:2105.09824v1`): on a genuine
zero-mean Gaussian process posterior ($\mu = 0, \sigma = 1, \xi = 0$), $\mathbb{E}[y - \xi] = 0
\ne 1/2 = \Phi(z)$. -/
theorem exists_linear_pi_utility_ne_cdf :
    ∃ μ σ ξ : ℝ, 0 < σ ∧
      reparamValueFunction (fun y ↦ y - ξ) μ σ ≠ myopicPI μ σ ξ := by
  refine ⟨0, 1, 0, zero_lt_one, ?_⟩
  rw [reparamValueFunction_linear_sub_eq, sub_self, myopicPI, gaussianProbImprovement_self]
  norm_num

/-- Lipschitz stability of `reparamValueFunction` with respect to $(\mu, \sigma)$ for any
$L$-Lipschitz utility function $h$. -/
theorem abs_reparamValueFunction_sub_le {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h)
    (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    |reparamValueFunction h μ₁ σ₁ - reparamValueFunction h μ₂ σ₂| ≤
      (L : ℝ) * (|μ₁ - μ₂| + |σ₁ - σ₂| * ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ) := by
  have hint : ∀ μ σ : ℝ, Integrable (fun γ : ℝ ↦ h (μ + σ * γ) * gaussianPDFReal 0 1 γ) := by
    intro μ σ
    have hcont : Continuous (fun γ : ℝ ↦ h (μ + σ * γ) * gaussianPDFReal 0 1 γ) :=
      (hh.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        continuous_gaussianPDFReal_zero_one
    have hdom : Integrable (fun γ : ℝ ↦
        (|h 0| + (L : ℝ) * |μ|) * gaussianPDFReal 0 1 γ +
          ((L : ℝ) * |σ|) * (|γ| * gaussianPDFReal 0 1 γ)) :=
      ((integrable_gaussianPDFReal 0 1).const_mul _).add
        (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul _)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun γ ↦ ?_)
    have hlip : |h (μ + σ * γ) - h 0| ≤ (L : ℝ) * |μ + σ * γ| := by
      simpa [Real.dist_eq] using hh.dist_le_mul (μ + σ * γ) 0
    have hval : |h (μ + σ * γ)| ≤ |h 0| + (L : ℝ) * (|μ| + |σ| * |γ|) := by
      have htri : |h (μ + σ * γ)| ≤ |h (μ + σ * γ) - h 0| + |h 0| := by
        simpa using abs_add_le (h (μ + σ * γ) - h 0) (h 0)
      have harg : |μ + σ * γ| ≤ |μ| + |σ| * |γ| := by
        simpa [abs_mul] using abs_add_le μ (σ * γ)
      nlinarith [NNReal.coe_nonneg L]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 γ)]
    have hmul := mul_le_mul_of_nonneg_right hval (gaussianPDFReal_nonneg 0 1 γ)
    linarith
  rw [reparamValueFunction_def, reparamValueFunction_def, ← integral_sub (hint μ₁ σ₁) (hint μ₂ σ₂)]
  have hdom2 : Integrable (fun γ : ℝ ↦
      ((L : ℝ) * |μ₁ - μ₂|) * gaussianPDFReal 0 1 γ +
        ((L : ℝ) * |σ₁ - σ₂|) * (|γ| * gaussianPDFReal 0 1 γ)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul _).add
      (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul _)
  calc
    |∫ γ : ℝ, (h (μ₁ + σ₁ * γ) * gaussianPDFReal 0 1 γ -
        h (μ₂ + σ₂ * γ) * gaussianPDFReal 0 1 γ)|
        ≤ ∫ γ : ℝ, |h (μ₁ + σ₁ * γ) * gaussianPDFReal 0 1 γ -
            h (μ₂ + σ₂ * γ) * gaussianPDFReal 0 1 γ| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun γ : ℝ ↦
              h (μ₁ + σ₁ * γ) * gaussianPDFReal 0 1 γ -
                h (μ₂ + σ₂ * γ) * gaussianPDFReal 0 1 γ)
    _ ≤ ∫ γ : ℝ, (((L : ℝ) * |μ₁ - μ₂|) * gaussianPDFReal 0 1 γ +
          ((L : ℝ) * |σ₁ - σ₂|) * (|γ| * gaussianPDFReal 0 1 γ)) := by
        refine integral_mono ((hint μ₁ σ₁).sub (hint μ₂ σ₂)).abs hdom2 fun γ ↦ ?_
        have hpdf := gaussianPDFReal_nonneg 0 1 γ
        have hfac : h (μ₁ + σ₁ * γ) * gaussianPDFReal 0 1 γ -
            h (μ₂ + σ₂ * γ) * gaussianPDFReal 0 1 γ =
            (h (μ₁ + σ₁ * γ) - h (μ₂ + σ₂ * γ)) * gaussianPDFReal 0 1 γ := by ring
        rw [hfac, abs_mul, abs_of_nonneg hpdf]
        have hlip : |h (μ₁ + σ₁ * γ) - h (μ₂ + σ₂ * γ)| ≤
            (L : ℝ) * |(μ₁ - μ₂) + (σ₁ - σ₂) * γ| := by
          have h := hh.dist_le_mul (μ₁ + σ₁ * γ) (μ₂ + σ₂ * γ)
          have hsub : (μ₁ + σ₁ * γ) - (μ₂ + σ₂ * γ) = (μ₁ - μ₂) + (σ₁ - σ₂) * γ := by ring
          simpa [Real.dist_eq, hsub] using h
        have htri : |(μ₁ - μ₂) + (σ₁ - σ₂) * γ| ≤ |μ₁ - μ₂| + |σ₁ - σ₂| * |γ| := by
          simpa [abs_mul] using abs_add_le (μ₁ - μ₂) ((σ₁ - σ₂) * γ)
        have h1 : |h (μ₁ + σ₁ * γ) - h (μ₂ + σ₂ * γ)| ≤
            (L : ℝ) * (|μ₁ - μ₂| + |σ₁ - σ₂| * |γ|) :=
          hlip.trans (mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg L))
        have h2 := mul_le_mul_of_nonneg_right h1 hpdf
        linarith
    _ = (L : ℝ) * (|μ₁ - μ₂| + |σ₁ - σ₂| * ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ) := by
        rw [integral_add ((integrable_gaussianPDFReal 0 1).const_mul _)
            (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_gaussianPDFReal_eq_one 0 one_ne_zero]
        ring

end MyopicAndValueFunctions

/-! ### 5. Observation Augmentation and Recursive $m$-Step Lookahead Operator -/

section MStepLookahead

variable {E τ : Type*}

/-- Append a new action-context query point $p_{n+1} = (\mathbf{x}_{n+1}, t_{n+1})$ to an $n$-point
observation schedule $z : \mathrm{Fin}\,n \to E \times \tau$ via `Fin.snoc`. -/
def appendObsPoint {n : ℕ} (z : Fin n → E × τ) (pNew : E × τ) : Fin (n + 1) → E × τ :=
  Fin.snoc z pNew

/-- Append a new scalar observation $y_{n+1}$ to an $n$-element observation vector
$y : \mathrm{Fin}\,n \to \mathbb{R}$ via `Fin.snoc`. -/
def appendObsVal {n : ℕ} (y : Fin n → ℝ) (yNew : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc y yNew

/-- Evaluating `appendObsPoint` on a cast index $i \in \mathrm{Fin}\,n$ returns $z_i$. -/
@[simp, grind =]
lemma appendObsPoint_castSucc {n : ℕ} (z : Fin n → E × τ) (pNew : E × τ) (i : Fin n) :
    appendObsPoint z pNew i.castSucc = z i := by
  simp [appendObsPoint]

/-- Evaluating `appendObsPoint` at the last index `Fin.last n` returns $p_{n+1}$. -/
@[simp, grind =]
lemma appendObsPoint_last {n : ℕ} (z : Fin n → E × τ) (pNew : E × τ) :
    appendObsPoint z pNew (Fin.last n) = pNew := by
  simp [appendObsPoint]

/-- Evaluating `appendObsVal` on a cast index $i \in \mathrm{Fin}\,n$ returns $y_i$. -/
@[simp, grind =]
lemma appendObsVal_castSucc {n : ℕ} (y : Fin n → ℝ) (yNew : ℝ) (i : Fin n) :
    appendObsVal y yNew i.castSucc = y i := by
  simp [appendObsVal]

/-- Evaluating `appendObsVal` at the last index `Fin.last n` returns $y_{n+1}$. -/
@[simp, grind =]
lemma appendObsVal_last {n : ℕ} (y : Fin n → ℝ) (yNew : ℝ) :
    appendObsVal y yNew (Fin.last n) = yNew := by
  simp [appendObsVal]

/-- Recursive $m$-step lookahead acquisition operator (`` in Section 2):
- For $r = 0$ remaining intermediate lookahead steps before the target horizon $T$ (corresponding to
  $m = 2$), the value at candidate decision $\mathbf{x}_{n+1}$ at time $t_{n+1}$ is the Gaussian
  expectation of the target-horizon supremum
  $\sup_{\tilde{\mathbf{x}} \in \mathcal{X}} \upsilon_{n,1}(\tilde{\mathbf{x}}, T)$.
- For $r + 1$ remaining steps (corresponding to $m = r + 3$), the value at candidate decision
  $\mathbf{x}_{n+1}$ at time $t_{n+1}$ is the Gaussian expectation under
  $y_{n+1} \sim \mathcal{N}(\mu_n(\mathbf{x}_{n+1}, t_{n+1}),
  \sigma_n^2(\mathbf{x}_{n+1}, t_{n+1}))$ of the next-stage value marginalized against the
  history-dependent decision policy density $p(\mathbf{x}_{n+k}^t \mid \mathcal{D}_{n, k-1})$. -/
noncomputable def mStepLookaheadAcq [MeasureSpace E]
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (policy : ∀ {m : ℕ}, (Fin m → E × τ) → (Fin m → ℝ) → τ → E → ℝ) :
    ∀ (r : ℕ) {n : ℕ}, (Fin n → E × τ) → (Fin n → ℝ) → (Fin r → τ) → E → τ → ℝ
  | 0, _, z, y, _, xCur, tCur =>
      let μ := gpPosteriorMean₀ k z y σNoise (xCur, tCur)
      let σ := gpPosteriorStd₀ k z σNoise (xCur, tCur)
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          gpValueFunction k (appendObsPoint z (xCur, tCur))
            (appendObsVal y (μ + σ * γ)) σNoise h (xT, T)) '' X) *
          gaussianPDFReal 0 1 γ
  | r + 1, _, z, y, tSched, xCur, tCur =>
      let μ := gpPosteriorMean₀ k z y σNoise (xCur, tCur)
      let σ := gpPosteriorStd₀ k z σNoise (xCur, tCur)
      ∫ γ : ℝ,
        let z' := appendObsPoint z (xCur, tCur)
        let y' := appendObsVal y (μ + σ * γ)
        (∫ xNext in X,
          mStepLookaheadAcq k X T σNoise h policy r z' y' (Fin.tail tSched) xNext (tSched 0) *
            policy z' y' (tSched 0) xNext) *
          gaussianPDFReal 0 1 γ

/-- Base case ($r = 0$, i.e., $m = 2$ two-step lookahead) of `mStepLookaheadAcq`:
$\alpha_2(\mathbf{x}, t_{n+1}) = \mathbb{E}_n[\sup_{\tilde{\mathbf{x}} \in \mathcal{X}}
\upsilon_{n,1}(\tilde{\mathbf{x}}, T) \mid \mathcal{D}_{n,1}]$. -/
lemma mStepLookaheadAcq_zero [MeasureSpace E]
    (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise : ℝ) (h : ℝ → ℝ)
    (policy : ∀ {m : ℕ}, (Fin m → E × τ) → (Fin m → ℝ) → τ → E → ℝ)
    {n : ℕ} (z : Fin n → E × τ) (y : Fin n → ℝ) (tSched : Fin 0 → τ)
    (xCur : E) (tCur : τ) :
    mStepLookaheadAcq k X T σNoise h policy 0 z y tSched xCur tCur =
      let μ := gpPosteriorMean₀ k z y σNoise (xCur, tCur)
      let σ := gpPosteriorStd₀ k z σNoise (xCur, tCur)
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          gpValueFunction k (appendObsPoint z (xCur, tCur))
            (appendObsVal y (μ + σ * γ)) σNoise h (xT, T)) '' X) *
          gaussianPDFReal 0 1 γ := by
  rfl

end MStepLookahead

end Papers.arxiv_2105_09824
