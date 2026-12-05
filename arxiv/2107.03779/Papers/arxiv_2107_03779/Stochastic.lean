module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779 (v1), https://arxiv.org/abs/2107.03779. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2107_03779.Core

/-!
# Stochastic Lyapunov Analysis and Convergence of the Regularized Quasi-Monotone Method

This module formalizes the stochastic composite minimization problem, the
extended-real subdifferential bridge to `TauCeti.subdifferential`, the
stochastic Lyapunov function $V_k$ together with its predictable second-moment compensator
$\tilde{V}_k$, the conditional supermartingale descent inequalities, the initial Lyapunov estimate
$\mathbb{E}[V_0] \le 0$, and **Theorem 1** (`\label{thm:conv}`, eq. `\label{eq:cvg-f}`) of
Kungurtsev and Shikhman (arXiv:2107.03779v1, Sections 2–3):

$$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \frac{\gamma_k}{A_k} \Psi(x_*) + \frac{B_k}{A_k}.$$

All stochastic objects live on genuine Mathlib probability spaces (`[IsProbabilityMeasure ℙ]`)
with genuine Mathlib filtrations (`ℱ : Filtration ℕ mΩ`), using Bochner expectation `∫ ω, ... ∂ℙ`,
conditional expectation `ℙ[· | ℱ k]`, and `MeasureTheory.Supermartingale`. The objective
$F(x) = \bar{f}(x) + g(x)$ is constructed directly from the random sample space `(Ξ, μΞ)` via
$\bar{f}(x) = \int_\Xi f(x, \xi) \, \mathrm{d}\mu_\Xi(\xi)$, and the stochastic subgradient oracle
$w(x, \xi)$ is conditionally unbiased given $\mathcal{F}_k$:
$$\mathbb{E}[w(x_{k+1}, \xi_{k+1}) \mid \mathcal{F}_k] = \nabla \bar{f}(x_{k+1}) \in
  \partial \bar{f}(x_{k+1}).$$

## Main declarations

* `Papers.arxiv_2107_03779.meanLoss`, `Papers.arxiv_2107_03779.compositeObj`: $\bar{f}(x) =
  \mathbb{E}[f(x, \xi)]$
  and $F(x) = \bar{f}(x) + g(x)$.
* `Papers.arxiv_2107_03779.secondMomentSum`, `Papers.arxiv_2107_03779.lyapunov`: cumulative
  dual-norm
  second-moment sum $B_k$ and stochastic Lyapunov process $V_k$.
* `Papers.arxiv_2107_03779.StochasticProblem`,
  `Papers.arxiv_2107_03779.StochasticProblem.extendedFBar`,
  `Papers.arxiv_2107_03779.StochasticProblem.fBarSubgrad_mem_subdifferential`,
  `Papers.arxiv_2107_03779.StochasticProblem.fBarSubgrad_mem_subdifferential_univ`: bundled
  composite
  stochastic minimization problem and membership of `fBarSubgrad x` in `TauCeti.subdifferential`.
* `Papers.arxiv_2107_03779.StochasticRun`,
  `Papers.arxiv_2107_03779.StochasticRun.condExp_cross_term_ae_eq_zero`,
  `Papers.arxiv_2107_03779.StochasticRun.condExp_V_succ_sub_le_ae`,
  `Papers.arxiv_2107_03779.StochasticRun.condExp_V_succ_le_ae`,
  `Papers.arxiv_2107_03779.StochasticRun.supermartingale_V_of_condExp_q_w_sq_le`: filtered
  stochastic
  trajectories, conditional unbiased cross-term cancellation, and conditional Lyapunov descent.
* `Papers.arxiv_2107_03779.StochasticRun.condB`, `Papers.arxiv_2107_03779.StochasticRun.condV`,
  `Papers.arxiv_2107_03779.StochasticRun.integral_condV_eq_integral_V`,
  `Papers.arxiv_2107_03779.StochasticRun.supermartingale_condV`: predictable conditional
  second-moment
  compensator $\tilde{B}_k$ and genuine supermartingale $\tilde{V}_k$ with $\mathbb{E}[\tilde{V}_k]
  = \mathbb{E}[V_k]$.
* `Papers.arxiv_2107_03779.StochasticRun.integral_lyapunov_succ_le`,
  `Papers.arxiv_2107_03779.StochasticRun.integral_lyapunov_zero_nonpos`:
  $\mathbb{E}[V_{k+1}] \le \mathbb{E}[V_k]$ and $\mathbb{E}[V_0] \le 0$.
* `Papers.arxiv_2107_03779.thm_conv_of_mem`, `Papers.arxiv_2107_03779.thm_conv`: reference-point
  regret bound for
  any $x_* \in D$ and **Theorem 1** (`\label{thm:conv}`, eq. `\label{eq:cvg-f}`) two-sided
  expected optimality gap for minimizers $x_* \in D$.

## Source correspondence

Corresponds to `rqm1.tex` (arXiv:2107.03779v1, Sections 2–3):
* `\label{eq:opt}`, `\label{eq:f-conv}`: `meanLoss`, `compositeObj`, `convexOn_meanLoss`,
  `StochasticProblem`, `StochasticProblem.extendedFBar`,
  `StochasticProblem.fBarSubgrad_mem_subdifferential`,
  `StochasticProblem.fBarSubgrad_mem_subdifferential_univ`.
* Algorithm (RQM) filtered stochastic execution: `StochasticRun`.
* `\label{eq:B-k}`: `secondMomentSum`, `StochasticRun.B`, `StochasticRun.condB`.
* Stochastic Lyapunov function $V_k$ and estimates I–IV, `\label{eq:add-phi}`:
  `lyapunov`, `StochasticRun.V`, `StochasticRun.condV`, `StochasticRun.V_succ_sub_le_pathwise`,
  `StochasticRun.condExp_cross_term_ae_eq_zero`, `StochasticRun.integral_cross_term_eq_zero`,
  `StochasticRun.condExp_V_succ_sub_le_ae`, `StochasticRun.condExp_V_succ_le_ae`,
  `StochasticRun.supermartingale_V_of_condExp_q_w_sq_le`, `StochasticRun.supermartingale_condV`,
  `StochasticRun.integral_condV_eq_integral_V`,
  `StochasticRun.integral_lyapunov_succ_le`, `StochasticRun.integral_lyapunov_le_zero`,
  `StochasticRun.integral_lyapunov_zero_nonpos`.
* Theorem 1: `thm_conv_of_mem`, `thm_conv`.

## Formalization Notes

None for the statements in this module (in `rqm1.tex` line 347, $\mathbb{E}[V_{k+1} \mid
\mathcal{F}_k] - V_k \le 0$ holds almost surely when $B_k$ is replaced by the predictable
conditional second-moment compensator `StochasticRun.condB`, while taking total expectations
recovers $\mathbb{E}[V_{k+1}] \le \mathbb{E}[V_k]$ unconditionally via
`StochasticRun.integral_lyapunov_succ_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2107_03779

/-! ### 1. Stochastic composite objective, second-moment sum $B_k$, and Lyapunov function $V_k$ -/

section ProblemAndLyapunov

/-- Expected loss function $\bar{f}(x) = \mathbb{E}_{\xi \sim \mu_\Xi}[f(x, \xi)]$. -/
def meanLoss {E Ξ : Type*} [MeasurableSpace Ξ] (μΞ : Measure Ξ) (f : E → Ξ → ℝ) (x : E) : ℝ :=
  ∫ ξ, f x ξ ∂μΞ

/-- Definitional unfolding of `Papers.arxiv_2107_03779.meanLoss`. -/
theorem meanLoss_def {E Ξ : Type*} [MeasurableSpace Ξ] (μΞ : Measure Ξ) (f : E → Ξ → ℝ)
    (x : E) : meanLoss μΞ f x = ∫ ξ, f x ξ ∂μΞ := rfl

/-- Convexity of $\bar{f}(x) = \int f(x, \xi) \, \mathrm{d}\mu_\Xi(\xi)$ on a convex domain `D`
when $f(\cdot, \xi)$ is convex on `D` for $\mu_\Xi$-a.e. $\xi$ and integrable for all $x \in D$. -/
theorem convexOn_meanLoss {E Ξ : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ξ]
    (μΞ : Measure Ξ) {D : Set E} (hD : Convex ℝ D) {f : E → Ξ → ℝ}
    (hf_conv : ∀ᵐ ξ ∂μΞ, ConvexOn ℝ D (fun x ↦ f x ξ))
    (hf_int : ∀ x ∈ D, Integrable (fun ξ ↦ f x ξ) μΞ) :
    ConvexOn ℝ D (meanLoss μΞ f) := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ D := hD hx hy ha hb hab
  have hpt : ∀ᵐ ξ ∂μΞ, f (a • x + b • y) ξ ≤ a * f x ξ + b * f y ξ := by
    filter_upwards [hf_conv] with ξ hξ
    simpa only [smul_eq_mul] using hξ.2 hx hy ha hb hab
  have hint : Integrable (fun ξ ↦ a * f x ξ + b * f y ξ) μΞ :=
    ((hf_int x hx).const_mul a).add ((hf_int y hy).const_mul b)
  calc meanLoss μΞ f (a • x + b • y)
      = ∫ ξ, f (a • x + b • y) ξ ∂μΞ := rfl
    _ ≤ ∫ ξ, (a * f x ξ + b * f y ξ) ∂μΞ := integral_mono_ae (hf_int _ hxy) hint hpt
    _ = a * meanLoss μΞ f x + b * meanLoss μΞ f y := by
        rw [integral_add ((hf_int x hx).const_mul a) ((hf_int y hy).const_mul b),
          integral_const_mul, integral_const_mul]
        rfl

/-- Composite objective $F(x) = \bar{f}(x) + g(x)$. -/
def compositeObj {E : Type*} (fBar g : E → ℝ) (x : E) : ℝ :=
  fBar x + g x

/-- Definitional unfolding of `Papers.arxiv_2107_03779.compositeObj`. -/
theorem compositeObj_def {E : Type*} (fBar g : E → ℝ) (x : E) :
    compositeObj fBar g x = fBar x + g x := rfl

/-- Cumulative dual-norm second-moment sum
$$B_k = \frac{1}{2} \sum_{\ell=0}^{k} \frac{a_\ell^2}{\mu_\ell}
  \mathbb{E}\left[q(w(x_\ell, \xi_\ell))^2\right].$$ -/
def secondMomentSum {E Ω Ξ : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (q : E → ℝ) (a γ : ℕ → ℝ) (σ β : ℝ) (w : E → Ξ → E)
    (x : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1),
    (a l ^ 2 / strongParam a γ σ β l) * ∫ ω, (q (w (x l ω) (ξ l ω))) ^ 2 ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2107_03779.secondMomentSum`. -/
theorem secondMomentSum_def {E Ω Ξ : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (q : E → ℝ) (a γ : ℕ → ℝ) (σ β : ℝ) (w : E → Ξ → E)
    (x : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    secondMomentSum ℙ q a γ σ β w x ξ k =
      (1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1),
        (a l ^ 2 / strongParam a γ σ β l) * ∫ ω, (q (w (x l ω) (ξ l ω))) ^ 2 ∂ℙ := rfl

@[simp, grind =]
theorem secondMomentSum_zero {E Ω Ξ : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (q : E → ℝ) (a γ : ℕ → ℝ) (σ β : ℝ) (w : E → Ξ → E)
    (x : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) :
    secondMomentSum ℙ q a γ σ β w x ξ 0 =
      (a 0 ^ 2 / (2 * strongParam a γ σ β 0)) * ∫ ω, (q (w (x 0 ω) (ξ 0 ω))) ^ 2 ∂ℙ := by
  simp only [secondMomentSum_def, zero_add, Finset.sum_range_one]
  ring

@[simp, grind =]
theorem secondMomentSum_succ {E Ω Ξ : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (q : E → ℝ) (a γ : ℕ → ℝ) (σ β : ℝ) (w : E → Ξ → E)
    (x : ℕ → Ω → E) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    secondMomentSum ℙ q a γ σ β w x ξ (k + 1) =
      secondMomentSum ℙ q a γ σ β w x ξ k +
        (a (k + 1) ^ 2 / (2 * strongParam a γ σ β (k + 1))) *
          ∫ ω, (q (w (x (k + 1) ω) (ξ (k + 1) ω))) ^ 2 ∂ℙ := by
  simp only [secondMomentSum_def, Finset.sum_range_succ, mul_add]
  ring

/-- Stochastic Lyapunov function
$$V_k = A_k (F(x_k) - F(x_*)) + \varphi_k(-s_k) + \langle s_k, x_* \rangle +
  A_k g(x_*) - B_k.$$ -/
def lyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (fBar g Ψ : E → ℝ) (a γ : ℕ → ℝ) (B : ℕ → ℝ) (xStar : E)
    (x s : ℕ → E) (k : ℕ) : ℝ :=
  cumWeight a k * (compositeObj fBar g (x k) - compositeObj fBar g xStar) +
    proxConj D g Ψ (cumWeight a k) (γ k) (-s k) +
    ⟪s k, xStar⟫_ℝ + cumWeight a k * g xStar - B k

/-- Definitional unfolding of `Papers.arxiv_2107_03779.lyapunov`. -/
theorem lyapunov_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (fBar g Ψ : E → ℝ) (a γ : ℕ → ℝ) (B : ℕ → ℝ) (xStar : E)
    (x s : ℕ → E) (k : ℕ) :
    lyapunov D fBar g Ψ a γ B xStar x s k =
      cumWeight a k * (compositeObj fBar g (x k) - compositeObj fBar g xStar) +
        proxConj D g Ψ (cumWeight a k) (γ k) (-s k) +
        ⟪s k, xStar⟫_ℝ + cumWeight a k * g xStar - B k := rfl

end ProblemAndLyapunov

/-! ### 2. Bundled stochastic optimization problem and RQM trajectory over a filtration -/

section StochasticConvergence

/-- Bundled composite stochastic minimization problem on a real inner product space `E` with sample
measure `μΞ`, effective domain `D`, random loss `f`, regularizer `g`, prox-function `Ψ`, dual-norm
pair `(p, q)`, step weights `a`, prox parameters `γ`, subgradient selection `fBarSubgrad`, and
stochastic subgradient oracle `w`. -/
@[ext]
structure StochasticProblem (E Ξ : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ξ] (μΞ : Measure Ξ) where
  /-- Effective domain `D` of the regularizer `g`. -/
  D : Set E
  /-- Stochastic loss function `f(x, ξ)`. -/
  f : E → Ξ → ℝ
  /-- Regularizer `g(x)`. -/
  g : E → ℝ
  /-- Prox-function `Ψ(x)`. -/
  Ψ : E → ℝ
  /-- Primal gauge `p`. -/
  p : E → ℝ
  /-- Dual gauge `q`. -/
  q : E → ℝ
  /-- Step weight sequence `(a_k)_{k ≥ 0}`. -/
  a : ℕ → ℝ
  /-- Prox-parameter sequence `(γ_k)_{k ≥ 0}`. -/
  γ : ℕ → ℝ
  /-- Strong convexity modulus `σ ≥ 0` of `g` with respect to `p`. -/
  σ : ℝ
  /-- Strong convexity modulus `β > 0` of `Ψ` with respect to `p`. -/
  β : ℝ
  /-- Subgradient selection of the mean objective on `D`. -/
  fBarSubgrad : E → E
  /-- Stochastic subgradient estimator `w(x, ξ)`. -/
  w : E → Ξ → E
  /-- Convexity of the domain `D`. -/
  D_convex : Convex ℝ D
  /-- Closedness of the domain `D`. -/
  D_closed : IsClosed D
  /-- Integrability of `f(x, ·)` for all `x ∈ D`. -/
  f_integrable : ∀ x ∈ D, Integrable (fun ξ ↦ f x ξ) μΞ
  /-- Convexity of `f(·, ξ)` on `D` for `μΞ`-a.e. `ξ`. -/
  f_convex_ae : ∀ᵐ ξ ∂μΞ, ConvexOn ℝ D (fun x ↦ f x ξ)
  /-- Subgradient inequality `meanLoss μΞ f x + ⟪fBarSubgrad x, y - x⟫_ℝ ≤ meanLoss μΞ f y` for all
  `x, y ∈ D`. -/
  fBarSubgrad_spec : ∀ x ∈ D, ∀ y ∈ D,
    meanLoss μΞ f x + ⟪fBarSubgrad x, y - x⟫_ℝ ≤ meanLoss μΞ f y
  /-- Nonnegativity of `Ψ` on `D`. -/
  Ψ_nonneg : ∀ x ∈ D, 0 ≤ Ψ x
  /-- Dual-norm pair property `(p, q)`. -/
  dualNormPair : TauCeti.IsDualNormPair p q
  /-- Nonnegativity `0 ≤ σ` of the strong convexity modulus of `g`. -/
  σ_nonneg : 0 ≤ σ
  /-- Strict positivity `0 < β` of the strong convexity modulus of `Ψ`. -/
  β_pos : 0 < β
  /-- Strong convexity of `g` on `D` with modulus `σ` with respect to `p`. -/
  g_strongConvex : TauCeti.IsStronglyConvexWrt D p σ g
  /-- Strong convexity of `Ψ` on `D` with modulus `β` with respect to `p`. -/
  Ψ_strongConvex : TauCeti.IsStronglyConvexWrt D p β Ψ
  /-- Strict positivity `0 < a k` of all step weights. -/
  a_pos : ∀ k, 0 < a k
  /-- Strict positivity `0 < γ k` of all prox parameters. -/
  γ_pos : ∀ k, 0 < γ k
  /-- Monotonicity `γ k ≤ γ (k + 1)` of the prox-parameter sequence. -/
  γ_mono : ∀ k, γ k ≤ γ (k + 1)
  /-- Existence of a minimizer on `D` for every auxiliary proximal subproblem. -/
  subproblem_has_min : ∀ k s, ∃ y ∈ D,
    IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y

namespace StochasticProblem

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)

/-- The mean objective $\bar{f}(x) = \mathbb{E}[f(x, \xi)]$ of `P`. -/
def fBar : E → ℝ := meanLoss μΞ P.f

/-- The composite objective $F(x) = \bar{f}(x) + g(x)$ of `P`. -/
def F : E → ℝ := compositeObj P.fBar P.g

/-- Definitional unfolding of `P.fBar`. -/
theorem fBar_def (x : E) : P.fBar x = meanLoss μΞ P.f x := rfl

/-- Definitional unfolding of `P.F`. -/
theorem F_def (x : E) : P.F x = P.fBar x + P.g x := rfl

/-- Convexity of `P.fBar` on `P.D`. -/
theorem convexOn_fBar : ConvexOn ℝ P.D P.fBar :=
  convexOn_meanLoss μΞ P.D_convex P.f_convex_ae P.f_integrable

/-- Convexity of `P.g` on `P.D`. -/
theorem convexOn_g : ConvexOn ℝ P.D P.g :=
  P.g_strongConvex.convexOn P.σ_nonneg

/-- Extended-real mean objective taking value `P.fBar z` on `P.D` and `⊤` outside `P.D`. -/
def extendedFBar (z : E) : EReal :=
  @ite EReal (z ∈ P.D) (Classical.propDecidable (z ∈ P.D)) (P.fBar z : EReal) ⊤

/-- Definitional unfolding of `Papers.arxiv_2107_03779.StochasticProblem.extendedFBar`. -/
theorem extendedFBar_def (z : E) :
    P.extendedFBar z =
      @ite EReal (z ∈ P.D) (Classical.propDecidable (z ∈ P.D)) (P.fBar z : EReal) ⊤ := rfl

@[simp, grind =]
theorem extendedFBar_of_mem {z : E} (hz : z ∈ P.D) :
    P.extendedFBar z = (P.fBar z : EReal) := by
  classical simp [extendedFBar_def, hz]

@[simp, grind =]
theorem extendedFBar_of_notMem {z : E} (hz : z ∉ P.D) :
    P.extendedFBar z = ⊤ := by
  classical simp [extendedFBar_def, hz]

/-- For every `x ∈ P.D`, `P.fBarSubgrad x` belongs to `TauCeti.subdifferential` of
`P.extendedFBar` at `x` with respect to `innerₗ E`. -/
theorem fBarSubgrad_mem_subdifferential {x : E} (hx : x ∈ P.D) :
    P.fBarSubgrad x ∈ TauCeti.subdifferential (innerₗ E) P.extendedFBar x := by
  classical
  have heq : P.extendedFBar = fun z ↦ if z ∈ P.D then (P.fBar z : EReal) else ⊤ := by
    ext z
    by_cases hz : z ∈ P.D <;> simp [hz]
  rw [heq, TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx]
  intro y hy
  rw [innerₗ_apply_apply, real_inner_comm]
  exact P.fBarSubgrad_spec x hx y hy

/-- When `P.D = Set.univ`, `P.fBarSubgrad x` belongs to `TauCeti.subdifferential` of
`z ↦ (P.fBar z : EReal)` at every `x : E`. -/
theorem fBarSubgrad_mem_subdifferential_univ (hD : P.D = Set.univ) (x : E) :
    P.fBarSubgrad x ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (P.fBar z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  rw [innerₗ_apply_apply, real_inner_comm]
  exact P.fBarSubgrad_spec x (hD ▸ mem_univ x) y (hD ▸ mem_univ y)

/-- Strong convexity parameter `μ_k = A_k σ + γ_k β` of `P`. -/
def mu (k : ℕ) : ℝ := strongParam P.a P.γ P.σ P.β k

/-- Positivity of `P.mu k` for all `k`. -/
theorem mu_pos (k : ℕ) : 0 < P.mu k :=
  strongParam_pos P.a_pos P.γ_pos P.σ_nonneg P.β_pos k

end StochasticProblem

/-- Filtered stochastic execution of the regularized quasi-monotone recursion on a measurable space
`(Ω, mΩ)` with filtration `ℱ : Filtration ℕ mΩ` and measure `ℙ`, recording the sample sequence
`ξ k : Ω → Ξ`, pathwise trajectories `ω ↦ T ω`, conditional unbiasedness of the stochastic
subgradients given `ℱ k`, and Bochner integrability conditions. -/
@[ext]
structure StochasticRun {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ) (ℙ : Measure Ω) where
  /-- Random samples `ξ_k(ω) ∈ Ξ` drawn at step `k`. -/
  ξ : ℕ → Ω → Ξ
  /-- Pathwise regularized quasi-monotone trajectory `T ω` on sample path `k ↦ ξ k ω`. -/
  T : ∀ ω : Ω, Trajectory P.D P.g P.Ψ P.a P.γ P.w (fun k ↦ ξ k ω)
  /-- Strong `ℱ k`-measurability of the forecast iterate `ω ↦ (T ω).xPlus k`. -/
  xPlus_stronglyMeasurable : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ (T ω).xPlus k)
  /-- Conditional unbiasedness at step `k + 1`:
  `ℙ[w(x_{k+1}, ξ_{k+1}) | ℱ k] =ᵐ[ℙ] fBarSubgrad(x_{k+1})`. -/
  w_condExp_succ_ae_eq : ∀ k,
    ℙ[fun ω ↦ P.w ((T ω).x (k + 1)) (ξ (k + 1) ω) | ℱ k] =ᵐ[ℙ]
      fun ω ↦ P.fBarSubgrad ((T ω).x (k + 1))
  /-- Unconditional unbiasedness at initialization `k = 0`:
  `∫ ω, w(x_0, ξ_0) ∂ℙ = ∫ ω, fBarSubgrad(x_0) ∂ℙ`. -/
  w_zero_integral_eq :
    ∫ ω, P.w ((T ω).x 0) (ξ 0 ω) ∂ℙ = ∫ ω, P.fBarSubgrad ((T ω).x 0) ∂ℙ
  /-- Deterministic initialization `(T ω₁).x 0 = (T ω₂).x 0` across sample paths. -/
  x_zero_const : ∀ ω₁ ω₂ : Ω, (T ω₁).x 0 = (T ω₂).x 0
  /-- Integrability of `F(x_k)`. -/
  F_integrable : ∀ k, Integrable (fun ω ↦ P.F ((T ω).x k)) ℙ
  /-- Integrability of `proxConj(-s_k)`. -/
  proxConj_integrable : ∀ k,
    Integrable (fun ω ↦ proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) (-(T ω).s k)) ℙ
  /-- Integrability of `s_k`. -/
  s_integrable : ∀ k, Integrable (fun ω ↦ (T ω).s k) ℙ
  /-- Integrability of `w(x_k, ξ_k)`. -/
  w_integrable : ∀ k, Integrable (fun ω ↦ P.w ((T ω).x k) (ξ k ω)) ℙ
  /-- Integrability of `⟪w(x_{k+1}, ξ_{k+1}), xStar - x^+_k⟫_ℝ`. -/
  inner_w_succ_xPlus_integrable : ∀ (xStar : E) (k : ℕ),
    Integrable (fun ω ↦ ⟪P.w ((T ω).x (k + 1)) (ξ (k + 1) ω), xStar - (T ω).xPlus k⟫_ℝ) ℙ
  /-- Integrability of `⟪fBarSubgrad(x_{k+1}), x^+_k - xStar⟫_ℝ`. -/
  inner_fBarSubgrad_succ_xPlus_integrable : ∀ (xStar : E) (k : ℕ),
    Integrable (fun ω ↦ ⟪P.fBarSubgrad ((T ω).x (k + 1)), (T ω).xPlus k - xStar⟫_ℝ) ℙ
  /-- Integrability of the dual-norm squared residual `q(w(x_k, ξ_k))^2`. -/
  q_w_sq_integrable : ∀ k, Integrable (fun ω ↦ (P.q (P.w ((T ω).x k) (ξ k ω))) ^ 2) ℙ

namespace StochasticRun

variable {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {ℙ : Measure Ω}

/-- The second-moment sequence `B_k` associated with a run `R`. -/
def B (R : StochasticRun P ℱ ℙ) (k : ℕ) : ℝ :=
  secondMomentSum ℙ P.q P.a P.γ P.σ P.β P.w (fun l ω ↦ (R.T ω).x l) R.ξ k

/-- The stochastic Lyapunov value `V_k(ω)` associated with a run `R` and reference `xStar`. -/
def V (R : StochasticRun P ℱ ℙ) (xStar : E) (k : ℕ) (ω : Ω) : ℝ :=
  lyapunov P.D P.fBar P.g P.Ψ P.a P.γ R.B xStar (fun l ↦ (R.T ω).x l)
    (fun l ↦ (R.T ω).s l) k

/-- Definitional unfolding of `R.B`. -/
theorem B_def (R : StochasticRun P ℱ ℙ) (k : ℕ) :
    R.B k = secondMomentSum ℙ P.q P.a P.γ P.σ P.β P.w (fun l ω ↦ (R.T ω).x l) R.ξ k := rfl

/-- Definitional unfolding of `R.V`. -/
theorem V_def (R : StochasticRun P ℱ ℙ) (xStar : E) (k : ℕ) (ω : Ω) :
    R.V xStar k ω =
      cumWeight P.a k * (P.F ((R.T ω).x k) - P.F xStar) +
        proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) (-(R.T ω).s k) +
        ⟪(R.T ω).s k, xStar⟫_ℝ + cumWeight P.a k * P.g xStar - R.B k := rfl

/-- Integrability of `V_k` for every `k` and `xStar`. -/
theorem V_integrable [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ) (xStar : E) (k : ℕ) :
    Integrable (R.V xStar k) ℙ := by
  have h1 : Integrable (fun ω ↦
      cumWeight P.a k * (P.F ((R.T ω).x k) - P.F xStar)) ℙ :=
    ((R.F_integrable k).sub (integrable_const _)).const_mul _
  have h2 : Integrable (fun ω ↦
      proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) (-(R.T ω).s k)) ℙ :=
    R.proxConj_integrable k
  have h3 : Integrable (fun ω ↦ ⟪(R.T ω).s k, xStar⟫_ℝ) ℙ :=
    ((innerSL ℝ xStar).integrable_comp (R.s_integrable k)).congr
      (Eventually.of_forall fun ω ↦ by simp [innerSL_apply_apply, real_inner_comm])
  have h4 : Integrable (fun _ : Ω ↦ cumWeight P.a k * P.g xStar - R.B k) ℙ :=
    integrable_const _
  have hsum : Integrable (fun ω ↦
      cumWeight P.a k * (P.F ((R.T ω).x k) - P.F xStar) +
        proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) (-(R.T ω).s k) +
        ⟪(R.T ω).s k, xStar⟫_ℝ + (cumWeight P.a k * P.g xStar - R.B k)) ℙ :=
    ((h1.add h2).add h3).add h4
  exact hsum.congr (Eventually.of_forall fun ω ↦ by simp only [V_def]; ring)

/-- Pathwise one-step Lyapunov difference inequality: for every `ω : Ω`, `xStar ∈ P.D`, and
`k : ℕ`,
$$V_{k+1}(\omega) - V_k(\omega) \le a_{k+1} \langle w(x_{k+1}, \xi_{k+1}), x_* - x^+_k \rangle
  + a_{k+1} \langle \nabla \bar{f}(x_{k+1}), x^+_k - x_* \rangle
  + \frac{a_{k+1}^2}{2 \mu_{k+1}} q(w(x_{k+1}, \xi_{k+1}))^2
  - (B_{k+1} - B_k).$$ -/
theorem V_succ_sub_le_pathwise (R : StochasticRun P ℱ ℙ) {xStar : E} (hxStar : xStar ∈ P.D)
    (k : ℕ) (ω : Ω) :
    R.V xStar (k + 1) ω - R.V xStar k ω ≤
      P.a (k + 1) * ⟪P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω), xStar - (R.T ω).xPlus k⟫_ℝ +
        P.a (k + 1) * ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ +
        (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
          (P.q (P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω))) ^ 2 -
        (R.B (k + 1) - R.B k) := by
  set T := R.T ω
  set xk := T.x k
  set xk1 := T.x (k + 1)
  set xpk := T.xPlus k
  set sk := T.s k
  set sk1 := T.s (k + 1)
  set wk1 := P.w xk1 (R.ξ (k + 1) ω)
  set Ak := cumWeight P.a k
  set Ak1 := cumWeight P.a (k + 1)
  set ak1 := P.a (k + 1)
  have hAk_nn : 0 ≤ Ak := (cumWeight_pos P.a_pos k).le
  have hAk1_nn : 0 ≤ Ak1 := (cumWeight_pos P.a_pos (k + 1)).le
  have hxk_mem : xk ∈ P.D := T.x_mem P.D_convex P.a_pos k
  have hxk1_mem : xk1 ∈ P.D := T.x_mem P.D_convex P.a_pos (k + 1)
  have hxpk_mem : xpk ∈ P.D := T.xPlus_mem k
  have hΨ_nn : 0 ≤ P.Ψ xpk := P.Ψ_nonneg xpk hxpk_mem
  have hγ_sub : 0 ≤ P.γ (k + 1) - P.γ k := sub_nonneg.mpr (P.γ_mono k)
  -- Estimation of I = I_f + I_g
  have hIf : Ak1 * (P.fBar xk1 - P.fBar xStar) - Ak * (P.fBar xk - P.fBar xStar) ≤
      ak1 * ⟪P.fBarSubgrad xk1, xpk - xStar⟫_ℝ := by
    have hsub1 := P.fBarSubgrad_spec xk1 hxk1_mem xStar hxStar
    have hsub2 := P.fBarSubgrad_spec xk1 hxk1_mem xk hxk_mem
    have hf1 : P.fBar xk1 - P.fBar xStar ≤ ⟪P.fBarSubgrad xk1, xk1 - xStar⟫_ℝ := by
      have hneg : -⟪P.fBarSubgrad xk1, xk1 - xStar⟫_ℝ = ⟪P.fBarSubgrad xk1, xStar - xk1⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      change P.fBar xk1 + ⟪P.fBarSubgrad xk1, xStar - xk1⟫_ℝ ≤ P.fBar xStar at hsub1
      linarith
    have hf2 : P.fBar xk1 - P.fBar xk ≤ ⟪P.fBarSubgrad xk1, xk1 - xk⟫_ℝ := by
      have hneg : -⟪P.fBarSubgrad xk1, xk1 - xk⟫_ℝ = ⟪P.fBarSubgrad xk1, xk - xk1⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      change P.fBar xk1 + ⟪P.fBarSubgrad xk1, xk - xk1⟫_ℝ ≤ P.fBar xk at hsub2
      linarith
    have hAk_eq : Ak1 = Ak + ak1 := cumWeight_succ P.a k
    have hid : Ak1 * (P.fBar xk1 - P.fBar xStar) - Ak * (P.fBar xk - P.fBar xStar) =
        ak1 * (P.fBar xk1 - P.fBar xStar) + Ak * (P.fBar xk1 - P.fBar xk) := by
      rw [hAk_eq]; ring
    have hcomb := primalAvg_sub_linear_comb P.a_pos (T.x 0) T.xPlus xStar k
    have hx_eq : ∀ n, T.x n = primalAvg P.a (T.x 0) T.xPlus n := T.x_eq_primalAvg
    rw [← hx_eq (k + 1), ← hx_eq k] at hcomb
    have hcomb_inner : ⟪P.fBarSubgrad xk1,
        ak1 • (xk1 - xStar) + Ak • (xk1 - xk)⟫_ℝ =
        ⟪P.fBarSubgrad xk1, ak1 • (xpk - xStar)⟫_ℝ := by
      exact congrArg (fun v ↦ ⟪P.fBarSubgrad xk1, v⟫_ℝ) hcomb
    simp only [inner_add_right, inner_smul_right] at hcomb_inner
    have hak1_nn : 0 ≤ ak1 := (P.a_pos (k + 1)).le
    have hbd := add_le_add (mul_le_mul_of_nonneg_left hf1 hak1_nn)
      (mul_le_mul_of_nonneg_left hf2 hAk_nn)
    linarith
  have hIg : Ak1 * (P.g xk1 - P.g xStar) - Ak * (P.g xk - P.g xStar) ≤
      ak1 * (P.g xpk - P.g xStar) := by
    have hconv := cumWeight_mul_le_of_convexOn P.convexOn_g P.a_pos T.x_zero_mem T.xPlus_mem k
    rw [← T.x_eq_primalAvg (k + 1), ← T.x_eq_primalAvg k] at hconv
    have hAk_eq : Ak1 = Ak + ak1 := cumWeight_succ P.a k
    change Ak1 * P.g xk1 ≤ Ak * P.g xk + ak1 * P.g xpk at hconv
    have hid : Ak1 * (P.g xk1 - P.g xStar) - Ak * (P.g xk - P.g xStar) -
        ak1 * (P.g xpk - P.g xStar) =
        Ak1 * P.g xk1 - Ak * P.g xk - ak1 * P.g xpk := by
      rw [hAk_eq]; ring
    linarith
  -- Estimation of II = eq:add1 + eq:add2
  have hadd1 : proxConj P.D P.g P.Ψ Ak1 (P.γ (k + 1)) (-sk) +
      ak1 * P.g xpk + (P.γ (k + 1) - P.γ k) * P.Ψ xpk ≤
      proxConj P.D P.g P.Ψ Ak (P.γ k) (-sk) := by
    have hmin_k1 : IsMinOn (proxObjective P.g P.Ψ Ak1 (P.γ (k + 1)) (-(-sk))) P.D xpk := by
      simpa only [neg_neg] using T.xPlus_isMinOn k
    have heq_k1 : proxConj P.D P.g P.Ψ Ak1 (P.γ (k + 1)) (-sk) =
        ⟪-sk, xpk⟫_ℝ - Ak1 * P.g xpk - P.γ (k + 1) * P.Ψ xpk :=
      proxConj_eq_of_isMinOn hxpk_mem hmin_k1
    have hsub_k : ⟪-sk, xpk⟫_ℝ - Ak * P.g xpk - P.γ k * P.Ψ xpk ≤
        proxConj P.D P.g P.Ψ Ak (P.γ k) (-sk) := by
      have hex_k : ∃ yHat ∈ P.D, IsMinOn (proxObjective P.g P.Ψ Ak (P.γ k) (-(-sk))) P.D yHat := by
        simpa only [neg_neg] using P.subproblem_has_min k sk
      exact sub_le_proxConj hex_k hxpk_mem
    have hAk_eq : Ak1 = Ak + ak1 := cumWeight_succ P.a k
    rw [heq_k1]
    have hdiff_id : (⟪-sk, xpk⟫_ℝ - Ak1 * P.g xpk - P.γ (k + 1) * P.Ψ xpk) +
        ak1 * P.g xpk + (P.γ (k + 1) - P.γ k) * P.Ψ xpk =
        ⟪-sk, xpk⟫_ℝ - Ak * P.g xpk - P.γ k * P.Ψ xpk := by
      rw [hAk_eq]; ring
    linarith
  have hadd2 : proxConj P.D P.g P.Ψ Ak1 (P.γ (k + 1)) (-sk1) ≤
      proxConj P.D P.g P.Ψ Ak1 (P.γ (k + 1)) (-sk) -
        ak1 * ⟪wk1, xpk⟫_ℝ +
        (ak1 ^ 2 / (2 * P.mu (k + 1))) * (P.q wk1) ^ 2 := by
    have hmin_k1 : IsMinOn (proxObjective P.g P.Ψ Ak1 (P.γ (k + 1)) (-(-sk))) P.D xpk := by
      simpa only [neg_neg] using T.xPlus_isMinOn k
    have hex_k1' : ∃ yHat ∈ P.D,
        IsMinOn (proxObjective P.g P.Ψ Ak1 (P.γ (k + 1)) (-(-sk1))) P.D yHat := by
      simpa only [neg_neg] using P.subproblem_has_min (k + 1) sk1
    have hdesc := proxConj_le_add_inner_add_sq (s := -sk) (s' := -sk1)
      P.dualNormPair hAk1_nn (P.γ_pos (k + 1)).le (P.mu_pos (k + 1))
      P.g_strongConvex P.Ψ_strongConvex hxpk_mem hmin_k1 hex_k1'
    have hdiff_s : -sk1 - -sk = (-ak1) • wk1 := by
      have hsucc : sk1 = sk + ak1 • wk1 := T.s_succ k
      rw [hsucc]
      simp only [neg_add, neg_smul]
      abel
    have hq_eq : (P.q (-sk1 - -sk)) ^ 2 = ak1 ^ 2 * (P.q wk1) ^ 2 := by
      rw [hdiff_s, P.dualNormPair.smul_right (-ak1) wk1, abs_neg,
        abs_of_nonneg (P.a_pos (k + 1)).le, mul_pow]
    have hinner_eq : ⟪xpk, -sk1 - -sk⟫_ℝ = -(ak1 * ⟪wk1, xpk⟫_ℝ) := by
      rw [hdiff_s, inner_smul_right, real_inner_comm xpk wk1]
      ring
    have hmu_eq : Ak1 * P.σ + P.γ (k + 1) * P.β = P.mu (k + 1) := rfl
    rw [hq_eq, hinner_eq, hmu_eq] at hdesc
    have hring : 1 / (2 * P.mu (k + 1)) * (ak1 ^ 2 * P.q wk1 ^ 2) =
        ak1 ^ 2 / (2 * P.mu (k + 1)) * P.q wk1 ^ 2 := by ring
    linarith
  -- Estimation of III
  have hIII : ⟪sk1, xStar⟫_ℝ + Ak1 * P.g xStar - ⟪sk, xStar⟫_ℝ - Ak * P.g xStar =
      ak1 * ⟪wk1, xStar⟫_ℝ + ak1 * P.g xStar := by
    have hsucc : sk1 = sk + ak1 • wk1 := T.s_succ k
    have hAk_eq : Ak1 = Ak + ak1 := cumWeight_succ P.a k
    rw [hsucc, hAk_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  -- Combine I, II, III, IV
  have hV_split : R.V xStar (k + 1) ω - R.V xStar k ω =
      (Ak1 * (P.fBar xk1 - P.fBar xStar) - Ak * (P.fBar xk - P.fBar xStar)) +
        (Ak1 * (P.g xk1 - P.g xStar) - Ak * (P.g xk - P.g xStar)) +
        (proxConj P.D P.g P.Ψ Ak1 (P.γ (k + 1)) (-sk1) -
          proxConj P.D P.g P.Ψ Ak (P.γ k) (-sk)) +
        (⟪sk1, xStar⟫_ℝ + Ak1 * P.g xStar - ⟪sk, xStar⟫_ℝ - Ak * P.g xStar) -
        (R.B (k + 1) - R.B k) := by
    simp only [V_def, StochasticProblem.F_def]
    ring
  have hinner_w : ⟪wk1, xStar - xpk⟫_ℝ = ⟪wk1, xStar⟫_ℝ - ⟪wk1, xpk⟫_ℝ :=
    inner_sub_right wk1 xStar xpk
  have hnonneg_Ψ : 0 ≤ (P.γ (k + 1) - P.γ k) * P.Ψ xpk := mul_nonneg hγ_sub hΨ_nn
  rw [hV_split, hIII, hinner_w]
  linarith

/-- Conditional expectation given `ℱ k` of the subgradient cross term at step `k + 1` vanishes
almost everywhere under `ℙ`. -/
theorem condExp_cross_term_ae_eq_zero [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    (xStar : E) (k : ℕ) :
    ℙ[fun ω ↦ ⟪P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω), xStar - (R.T ω).xPlus k⟫_ℝ +
      ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ | ℱ k] =ᵐ[ℙ] 0 := by
  have hm : ℱ k ≤ mΩ := ℱ.le k
  have hxpk_meas : StronglyMeasurable[ℱ k] (fun ω ↦ xStar - (R.T ω).xPlus k) :=
    stronglyMeasurable_const.sub (R.xPlus_stronglyMeasurable k)
  have hxpk_meas' : StronglyMeasurable[ℱ k] (fun ω ↦ (R.T ω).xPlus k - xStar) :=
    (R.xPlus_stronglyMeasurable k).sub stronglyMeasurable_const
  have hcond_cross :
      ℙ[fun ω ↦ ⟪P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω), xStar - (R.T ω).xPlus k⟫_ℝ | ℱ k]
        =ᵐ[ℙ]
      fun ω ↦ ⟪ℙ[fun ω' ↦ P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω') | ℱ k] ω,
        xStar - (R.T ω).xPlus k⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hxpk_meas
      (R.inner_w_succ_xPlus_integrable xStar k) (R.w_integrable (k + 1))
  have hcond1 :
      ℙ[fun ω ↦ ⟪P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω), xStar - (R.T ω).xPlus k⟫_ℝ | ℱ k]
        =ᵐ[ℙ]
      fun ω ↦ -⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ := by
    filter_upwards [hcond_cross, R.w_condExp_succ_ae_eq k] with ω h1 h2
    rw [h1, h2, show xStar - (R.T ω).xPlus k = -((R.T ω).xPlus k - xStar) by abel,
      inner_neg_right]
  let Z : Ω → E := ℙ[fun ω ↦ P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω) | ℱ k]
  have hZ_sm : StronglyMeasurable[ℱ k] (fun ω ↦ ⟪Z ω, (R.T ω).xPlus k - xStar⟫_ℝ) :=
    stronglyMeasurable_condExp.inner hxpk_meas'
  have hZ_ae : (fun ω ↦ ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ) =ᵐ[ℙ]
      fun ω ↦ ⟪Z ω, (R.T ω).xPlus k - xStar⟫_ℝ := by
    filter_upwards [R.w_condExp_succ_ae_eq k] with ω hω
    simp [Z, hω]
  have hZ_int : Integrable (fun ω ↦ ⟪Z ω, (R.T ω).xPlus k - xStar⟫_ℝ) ℙ :=
    (R.inner_fBarSubgrad_succ_xPlus_integrable xStar k).congr hZ_ae
  have hcond2 :
      ℙ[fun ω ↦ ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ | ℱ k] =ᵐ[ℙ]
        fun ω ↦ ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ := by
    have hZ_cond := condExp_of_stronglyMeasurable hm hZ_sm hZ_int
    filter_upwards [condExp_congr_ae hZ_ae, hZ_ae] with ω h1 h2
    rw [h1, congrFun hZ_cond ω, ← h2]
  have hadd := condExp_add (R.inner_w_succ_xPlus_integrable xStar k)
    (R.inner_fBarSubgrad_succ_xPlus_integrable xStar k) (ℱ k)
  filter_upwards [hadd, hcond1, hcond2] with ω hω h1 h2
  change ℙ[(fun ω' ↦ ⟪P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω'), xStar - (R.T ω').xPlus k⟫_ℝ) +
      (fun ω' ↦ ⟪P.fBarSubgrad ((R.T ω').x (k + 1)), (R.T ω').xPlus k - xStar⟫_ℝ) | ℱ k] ω = 0
  rw [hω]; simp only [Pi.add_apply]; rw [h1, h2, neg_add_cancel]

/-- Unconditional expectation of the unbiased subgradient cross term at step `k + 1` vanishes. -/
theorem integral_cross_term_eq_zero [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    (xStar : E) (k : ℕ) :
    ∫ ω, (⟪P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω), xStar - (R.T ω).xPlus k⟫_ℝ +
      ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ) ∂ℙ = 0 := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (R.condExp_cross_term_ae_eq_zero xStar k)]
  simp

/-- Conditional expectation bound for the one-step Lyapunov increment `V_{k+1} - V_k` given `ℱ k`
for any reference point `xStar ∈ P.D`. -/
theorem condExp_V_succ_sub_le_ae [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    {xStar : E} (hxStar : xStar ∈ P.D) (k : ℕ) :
    ℙ[fun ω ↦ R.V xStar (k + 1) ω - R.V xStar k ω | ℱ k] ≤ᵐ[ℙ]
      fun ω ↦ (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
        ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω'))) ^ 2 | ℱ k] ω -
        (R.B (k + 1) - R.B k) := by
  have hm : ℱ k ≤ mΩ := ℱ.le k
  let g0 : Ω → ℝ := fun ω ↦
    ⟪P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω), xStar - (R.T ω).xPlus k⟫_ℝ +
      ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ
  let f1 : Ω → ℝ := fun ω ↦ P.a (k + 1) * g0 ω
  let qSq : Ω → ℝ := fun ω ↦ (P.q (P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω))) ^ 2
  let f2 : Ω → ℝ := fun ω ↦
    (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) * qSq ω - (R.B (k + 1) - R.B k)
  have hg0_int : Integrable g0 ℙ :=
    (R.inner_w_succ_xPlus_integrable xStar k).add
      (R.inner_fBarSubgrad_succ_xPlus_integrable xStar k)
  have hf1_int : Integrable f1 ℙ := hg0_int.const_mul _
  have hq_int : Integrable qSq ℙ := R.q_w_sq_integrable (k + 1)
  have hf2_int : Integrable f2 ℙ := (hq_int.const_mul _).sub (integrable_const _)
  have hint_diff : Integrable (fun ω ↦ R.V xStar (k + 1) ω - R.V xStar k ω) ℙ :=
    (R.V_integrable xStar (k + 1)).sub (R.V_integrable xStar k)
  have hmono : ℙ[fun ω ↦ R.V xStar (k + 1) ω - R.V xStar k ω | ℱ k] ≤ᵐ[ℙ]
      ℙ[f1 + f2 | ℱ k] :=
    condExp_mono hint_diff (hf1_int.add hf2_int)
      (Eventually.of_forall fun ω ↦ by
        have h := R.V_succ_sub_le_pathwise hxStar k ω
        simp only [f1, g0, f2, qSq, Pi.add_apply]
        linarith)
  have hf1_cond : ℙ[f1 | ℱ k] =ᵐ[ℙ] 0 := by
    have hsmul : ℙ[P.a (k + 1) • g0 | ℱ k] =ᵐ[ℙ] P.a (k + 1) • ℙ[g0 | ℱ k] :=
      condExp_smul (P.a (k + 1)) g0 (ℱ k)
    filter_upwards [hsmul, R.condExp_cross_term_ae_eq_zero xStar k] with ω h1 h2
    change ℙ[P.a (k + 1) • g0 | ℱ k] ω = 0
    change ℙ[g0 | ℱ k] ω = 0 at h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, mul_zero]
  have hf2_cond : ℙ[f2 | ℱ k] =ᵐ[ℙ] fun ω ↦
      (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) * ℙ[qSq | ℱ k] ω - (R.B (k + 1) - R.B k) := by
    have hsub := condExp_sub (hq_int.const_mul (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))))
      (integrable_const (R.B (k + 1) - R.B k)) (ℱ k)
    have hsmul : ℙ[(P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) • qSq | ℱ k] =ᵐ[ℙ]
        (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) • ℙ[qSq | ℱ k] :=
      condExp_smul (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) qSq (ℱ k)
    filter_upwards [hsub, hsmul] with ω h1 h2
    change ℙ[(fun ω' ↦ (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) * qSq ω') -
      (fun _ ↦ R.B (k + 1) - R.B k) | ℱ k] ω = _
    rw [h1]
    simp only [Pi.sub_apply, condExp_const hm (R.B (k + 1) - R.B k)]
    change ℙ[(P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) • qSq | ℱ k] ω - (R.B (k + 1) - R.B k) = _
    rw [h2]
    rfl
  filter_upwards [hmono, condExp_add hf1_int hf2_int (ℱ k), hf1_cond, hf2_cond]
    with ω hm' hadd h1 h2
  rw [hadd] at hm'
  simp only [Pi.add_apply, Pi.zero_apply] at hm' h1
  linarith

/-- Conditional expectation bound for `ℙ[R.V xStar (k + 1) | ℱ k] - R.V xStar k` when `R.V xStar k`
is `ℱ k`-strongly measurable. -/
theorem condExp_V_succ_le_ae [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    {xStar : E} (hxStar : xStar ∈ P.D) (k : ℕ)
    (hVk : StronglyMeasurable[ℱ k] (R.V xStar k)) :
    (fun ω ↦ ℙ[R.V xStar (k + 1) | ℱ k] ω - R.V xStar k ω) ≤ᵐ[ℙ]
      fun ω ↦ (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
        ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω'))) ^ 2 | ℱ k] ω -
        (R.B (k + 1) - R.B k) := by
  have hsub := condExp_sub (R.V_integrable xStar (k + 1)) (R.V_integrable xStar k) (ℱ k)
  have hVk_cond : ℙ[R.V xStar k | ℱ k] = R.V xStar k :=
    condExp_of_stronglyMeasurable (ℱ.le k) hVk (R.V_integrable xStar k)
  filter_upwards [hsub, R.condExp_V_succ_sub_le_ae hxStar k] with ω h1 h2
  change ℙ[R.V xStar (k + 1) - R.V xStar k | ℱ k] ω ≤ _ at h2
  rw [h1, Pi.sub_apply, hVk_cond] at h2
  exact h2

/-- When `R.V xStar` is strongly adapted to `ℱ` and the conditional dual-norm second moments are
bounded almost everywhere by their unconditional expectations, `R.V xStar` is a supermartingale. -/
theorem supermartingale_V_of_condExp_q_w_sq_le [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    {xStar : E} (hxStar : xStar ∈ P.D) (hadp : StronglyAdapted ℱ (R.V xStar))
    (hvar : ∀ k,
      ℙ[fun ω ↦ (P.q (P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω))) ^ 2 | ℱ k] ≤ᵐ[ℙ]
        fun _ ↦ ∫ ω, (P.q (P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω))) ^ 2 ∂ℙ) :
    Supermartingale (R.V xStar) ℱ ℙ := by
  refine supermartingale_nat hadp (R.V_integrable xStar) fun k ↦ ?_
  have hB_sub : R.B (k + 1) - R.B k =
      (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
        ∫ ω, (P.q (P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω))) ^ 2 ∂ℙ := by
    simp only [B_def, secondMomentSum_succ, StochasticProblem.mu]
    ring
  have hcoeff : 0 ≤ P.a (k + 1) ^ 2 / (2 * P.mu (k + 1)) :=
    div_nonneg (sq_nonneg _) (mul_pos zero_lt_two (P.mu_pos (k + 1))).le
  filter_upwards [R.condExp_V_succ_le_ae hxStar k (hadp k), hvar k] with ω h1 h2
  have hmul := mul_le_mul_of_nonneg_left h2 hcoeff
  linarith

/-- Predictable conditional second-moment compensator associated with `R`:
`condB R k ω = B 0 + ∑_{l < k} (a_{l+1}^2 / (2 μ_{l+1})) ℙ[q(w(x_{l+1}, ξ_{l+1}))^2 | ℱ l] ω`. -/
def condB (R : StochasticRun P ℱ ℙ) (k : ℕ) (ω : Ω) : ℝ :=
  R.B 0 + ∑ l ∈ Finset.range k,
    (P.a (l + 1) ^ 2 / (2 * P.mu (l + 1))) *
      ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (l + 1)) (R.ξ (l + 1) ω'))) ^ 2 | ℱ l] ω

/-- Definitional unfolding of `Papers.arxiv_2107_03779.StochasticRun.condB`. -/
theorem condB_def (R : StochasticRun P ℱ ℙ) (k : ℕ) (ω : Ω) :
    R.condB k ω =
      R.B 0 + ∑ l ∈ Finset.range k,
        (P.a (l + 1) ^ 2 / (2 * P.mu (l + 1))) *
          ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (l + 1)) (R.ξ (l + 1) ω'))) ^ 2 | ℱ l] ω := rfl

@[simp, grind =]
theorem condB_zero (R : StochasticRun P ℱ ℙ) (ω : Ω) :
    R.condB 0 ω = R.B 0 := by
  simp [condB_def]

@[simp, grind =]
theorem condB_succ (R : StochasticRun P ℱ ℙ) (k : ℕ) (ω : Ω) :
    R.condB (k + 1) ω = R.condB k ω +
      (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
        ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω'))) ^ 2 | ℱ k] ω := by
  simp only [condB_def, Finset.sum_range_succ]
  ring

/-- The predictable second-moment compensator `R.condB` is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_condB (R : StochasticRun P ℱ ℙ) : StronglyAdapted ℱ R.condB := by
  intro k
  refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ ?_)
  have hlk : l ≤ k := Nat.le_of_lt (Finset.mem_range.mp hl)
  exact (stronglyMeasurable_condExp.mono (ℱ.mono hlk)).const_mul _

/-- Integrability of `R.condB k` for every `k : ℕ`. -/
theorem condB_integrable [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ) (k : ℕ) :
    Integrable (R.condB k) ℙ :=
  (integrable_const _).add (integrable_finsetSum _ fun _ _ ↦ integrable_condExp.const_mul _)

/-- The total expectation of `R.condB k` coincides with the unconditional sum `R.B k`. -/
theorem integral_condB [IsProbabilityMeasure ℙ] (R : StochasticRun P ℱ ℙ) (k : ℕ) :
    ∫ ω, R.condB k ω ∂ℙ = R.B k := by
  induction k with
  | zero => simp [probReal_univ]
  | succ k ih =>
    have hstep_int : Integrable (fun ω ↦
        (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
          ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω'))) ^ 2 | ℱ k] ω) ℙ :=
      integrable_condExp.const_mul _
    have heq : R.condB (k + 1) = fun ω ↦ R.condB k ω +
        (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
          ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω'))) ^ 2 | ℱ k] ω :=
      funext (R.condB_succ k)
    rw [heq, integral_add (R.condB_integrable k) hstep_int, ih, integral_const_mul,
      integral_condExp (ℱ.le k)]
    simp only [B_def, secondMomentSum_succ, StochasticProblem.mu]

/-- Predictable-compensator stochastic Lyapunov process replacing `R.B k` by `R.condB k ω`. -/
def condV (R : StochasticRun P ℱ ℙ) (xStar : E) (k : ℕ) (ω : Ω) : ℝ :=
  R.V xStar k ω + R.B k - R.condB k ω

/-- Definitional unfolding of `Papers.arxiv_2107_03779.StochasticRun.condV`. -/
theorem condV_def (R : StochasticRun P ℱ ℙ) (xStar : E) (k : ℕ) (ω : Ω) :
    R.condV xStar k ω = R.V xStar k ω + R.B k - R.condB k ω := rfl

/-- The predictable-compensator Lyapunov process `R.condV xStar k` has the same expectation as
`R.V xStar k`. -/
theorem integral_condV_eq_integral_V [IsProbabilityMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    (xStar : E) (k : ℕ) :
    ∫ ω, R.condV xStar k ω ∂ℙ = ∫ ω, R.V xStar k ω ∂ℙ := by
  have h1 : Integrable (fun ω ↦ R.V xStar k ω + R.B k) ℙ :=
    (R.V_integrable xStar k).add (integrable_const (R.B k))
  have h2 : ∫ ω, (R.V xStar k ω + R.B k) ∂ℙ = (∫ ω, R.V xStar k ω ∂ℙ) + R.B k := by
    change ∫ ω, ((R.V xStar k) ω + (fun _ ↦ R.B k) ω) ∂ℙ = _
    rw [integral_add (R.V_integrable xStar k) (integrable_const (R.B k)),
      integral_const, probReal_univ, one_smul]
  have heq : (fun ω ↦ R.condV xStar k ω) = fun ω ↦ (R.V xStar k ω + R.B k) - R.condB k ω := rfl
  rw [heq]
  change (∫ ω, ((fun ω' ↦ R.V xStar k ω' + R.B k) ω - R.condB k ω) ∂ℙ) = _
  rw [integral_sub h1 (R.condB_integrable k), h2, R.integral_condB k, add_sub_cancel_right]

/-- Whenever `R.V xStar` is strongly adapted to `ℱ`, the predictable-compensator Lyapunov process
`R.condV xStar` is a genuine supermartingale for every `xStar ∈ P.D`. -/
theorem supermartingale_condV [IsFiniteMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    {xStar : E} (hxStar : xStar ∈ P.D) (hadp : StronglyAdapted ℱ (R.V xStar)) :
    Supermartingale (R.condV xStar) ℱ ℙ := by
  have hadp_cV : StronglyAdapted ℱ (R.condV xStar) := fun k ↦
    ((hadp k).add stronglyMeasurable_const).sub (R.stronglyAdapted_condB k)
  have hint_cV : ∀ k, Integrable (R.condV xStar k) ℙ := fun k ↦
    ((R.V_integrable xStar k).add (integrable_const _)).sub (R.condB_integrable k)
  refine supermartingale_of_condExp_sub_nonneg_nat hadp_cV hint_cV fun k ↦ ?_
  let δB : Ω → ℝ := fun ω ↦
    (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
      ℙ[fun ω' ↦ (P.q (P.w ((R.T ω').x (k + 1)) (R.ξ (k + 1) ω'))) ^ 2 | ℱ k] ω -
      (R.B (k + 1) - R.B k)
  have hδB_sm : StronglyMeasurable[ℱ k] δB :=
    (stronglyMeasurable_condExp.const_mul _).sub stronglyMeasurable_const
  have hδB_int : Integrable δB ℙ := (integrable_condExp.const_mul _).sub (integrable_const _)
  have hδB_cond : ℙ[δB | ℱ k] = δB := condExp_of_stronglyMeasurable (ℱ.le k) hδB_sm hδB_int
  have hdiff_eq : R.condV xStar k - R.condV xStar (k + 1) =
      δB - (R.V xStar (k + 1) - R.V xStar k) := by
    ext ω
    simp only [Pi.sub_apply, condV_def, condB_succ, δB]
    ring
  rw [hdiff_eq]
  have hsub := condExp_sub hδB_int ((R.V_integrable xStar (k + 1)).sub (R.V_integrable xStar k))
    (ℱ k)
  filter_upwards [hsub, R.condExp_V_succ_sub_le_ae hxStar k] with ω h1 h2
  change ℙ[R.V xStar (k + 1) - R.V xStar k | ℱ k] ω ≤ _ at h2
  rw [h1, Pi.sub_apply, hδB_cond, Pi.zero_apply]
  linarith

/-- One-step expected Lyapunov descent `∫ ω, R.V xStar (k + 1) ω ∂ℙ ≤ ∫ ω, R.V xStar k ω ∂ℙ`
for every `xStar ∈ P.D` and `k : ℕ`. -/
theorem integral_lyapunov_succ_le [IsProbabilityMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    {xStar : E} (hxStar : xStar ∈ P.D) (k : ℕ) :
    ∫ ω, R.V xStar (k + 1) ω ∂ℙ ≤ ∫ ω, R.V xStar k ω ∂ℙ := by
  let f1 : Ω → ℝ := fun ω ↦ P.a (k + 1) *
    (⟪P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω), xStar - (R.T ω).xPlus k⟫_ℝ +
      ⟪P.fBarSubgrad ((R.T ω).x (k + 1)), (R.T ω).xPlus k - xStar⟫_ℝ)
  let f2 : Ω → ℝ := fun ω ↦
    (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
      (P.q (P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω))) ^ 2 -
      (R.B (k + 1) - R.B k)
  have hf1_int : Integrable f1 ℙ :=
    ((R.inner_w_succ_xPlus_integrable xStar k).add
      (R.inner_fBarSubgrad_succ_xPlus_integrable xStar k)).const_mul _
  have hf2_int : Integrable f2 ℙ :=
    ((R.q_w_sq_integrable (k + 1)).const_mul _).sub (integrable_const _)
  have hint_diff : Integrable (fun ω ↦ R.V xStar (k + 1) ω - R.V xStar k ω) ℙ :=
    (R.V_integrable xStar (k + 1)).sub (R.V_integrable xStar k)
  have hle_pt : ∀ ω, R.V xStar (k + 1) ω - R.V xStar k ω ≤ f1 ω + f2 ω := fun ω ↦ by
    have h := R.V_succ_sub_le_pathwise hxStar k ω
    simp only [f1, f2]
    linarith
  have hle_int := integral_mono hint_diff (hf1_int.add hf2_int) hle_pt
  have hf1_zero : ∫ ω, f1 ω ∂ℙ = 0 := by
    simp only [f1, integral_const_mul, R.integral_cross_term_eq_zero xStar k, mul_zero]
  have hf2_zero : ∫ ω, f2 ω ∂ℙ = 0 := by
    have hB_sub : R.B (k + 1) - R.B k =
        (P.a (k + 1) ^ 2 / (2 * P.mu (k + 1))) *
          ∫ ω, (P.q (P.w ((R.T ω).x (k + 1)) (R.ξ (k + 1) ω))) ^ 2 ∂ℙ := by
      simp only [B_def, secondMomentSum_succ, StochasticProblem.mu]
      ring
    simp only [f2]
    rw [integral_sub ((R.q_w_sq_integrable (k + 1)).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hB_sub, sub_self]
  change (∫ ω, (R.V xStar (k + 1) ω - R.V xStar k ω) ∂ℙ) ≤ ∫ ω, (f1 ω + f2 ω) ∂ℙ at hle_int
  rw [integral_sub (R.V_integrable xStar (k + 1)) (R.V_integrable xStar k),
    integral_add hf1_int hf2_int, hf1_zero, hf2_zero, zero_add] at hle_int
  linarith

/-- Multi-step expected Lyapunov inequality `∫ ω, R.V xStar k ω ∂ℙ ≤ ∫ ω, R.V xStar 0 ω ∂ℙ` for
every `xStar ∈ P.D` and `k : ℕ`. -/
theorem integral_lyapunov_le_zero [IsProbabilityMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    {xStar : E} (hxStar : xStar ∈ P.D) (k : ℕ) :
    ∫ ω, R.V xStar k ω ∂ℙ ≤ ∫ ω, R.V xStar 0 ω ∂ℙ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (R.integral_lyapunov_succ_le hxStar k).trans ih

private lemma integral_const_mul_inner_eq_zero {u : E} (c : ℝ) {v : Ω → E}
    (hv : Integrable v ℙ) (hzero : ∫ ω, v ω ∂ℙ = 0) :
    ∫ ω, c * ⟪v ω, u⟫_ℝ ∂ℙ = 0 := by
  rw [integral_const_mul]
  have hl : ∫ ω, ⟪v ω, u⟫_ℝ ∂ℙ = ∫ ω, (innerSL ℝ u) (v ω) ∂ℙ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [innerSL_apply_apply, real_inner_comm u])
  rw [hl, (innerSL ℝ u).integral_comp_comm hv, innerSL_apply_apply, hzero, inner_zero_right,
    mul_zero]

/-- Nonpositivity of the initial expected Lyapunov value `∫ ω, R.V xStar 0 ω ∂ℙ ≤ 0` for every
`xStar ∈ P.D`. -/
theorem integral_lyapunov_zero_nonpos [IsProbabilityMeasure ℙ] (R : StochasticRun P ℱ ℙ)
    {xStar : E} (hxStar : xStar ∈ P.D) :
    ∫ ω, R.V xStar 0 ω ∂ℙ ≤ 0 := by
  have hV0_path : ∀ ω,
      R.V xStar 0 ω ≤
        P.a 0 * ⟪P.fBarSubgrad ((R.T ω).x 0) - P.w ((R.T ω).x 0) (R.ξ 0 ω),
            (R.T ω).x 0⟫_ℝ +
          P.a 0 * ⟪P.w ((R.T ω).x 0) (R.ξ 0 ω) - P.fBarSubgrad ((R.T ω).x 0),
            xStar⟫_ℝ +
          ((P.a 0 ^ 2 / (2 * P.mu 0)) * (P.q (P.w ((R.T ω).x 0) (R.ξ 0 ω))) ^ 2 -
            R.B 0) -
          P.γ 0 * P.Ψ ((R.T ω).x 0) := fun ω ↦ by
    set T := R.T ω
    set x0 := T.x 0
    set s0 := T.s 0
    set w0 := P.w x0 (R.ξ 0 ω)
    set a0 := P.a 0
    have ha0_nn : 0 ≤ a0 := (P.a_pos 0).le
    have hx0_mem : x0 ∈ P.D := T.x_zero_mem
    have hex0' : ∃ yHat ∈ P.D, IsMinOn (proxObjective P.g P.Ψ a0 (P.γ 0) (-(-s0))) P.D yHat := by
      simpa only [neg_neg, cumWeight_zero] using P.subproblem_has_min 0 s0
    have hmin0 : IsMinOn (proxObjective P.g P.Ψ a0 (P.γ 0) (-0)) P.D x0 := by
      simpa only [neg_zero, cumWeight_zero] using T.x_zero_isMinOn
    have hmu0 : a0 * P.σ + P.γ 0 * P.β = P.mu 0 := by
      simp [StochasticProblem.mu, strongParam_def, a0]
    have hmu0_pos : 0 < a0 * P.σ + P.γ 0 * P.β := hmu0.symm ▸ P.mu_pos 0
    have hhelp1 := proxConj_le_add_inner_add_sq (s := 0) (s' := -s0)
      P.dualNormPair ha0_nn (P.γ_pos 0).le hmu0_pos
      P.g_strongConvex P.Ψ_strongConvex hx0_mem hmin0 hex0'
    have hphi0 : proxConj P.D P.g P.Ψ a0 (P.γ 0) 0 = -a0 * P.g x0 - P.γ 0 * P.Ψ x0 := by
      rw [proxConj_eq_of_isMinOn hx0_mem hmin0, inner_zero_left, zero_sub]
      ring
    have hs0 : s0 = a0 • w0 := T.s_zero
    have hq_s0 : (P.q (-s0 - 0)) ^ 2 = a0 ^ 2 * (P.q w0) ^ 2 := by
      rw [sub_zero, hs0, ← neg_smul, P.dualNormPair.smul_right (-a0) w0, abs_neg,
        abs_of_nonneg ha0_nn, mul_pow]
    have hinner_s0 : ⟪x0, -s0 - 0⟫_ℝ = -(a0 * ⟪w0, x0⟫_ℝ) := by
      rw [sub_zero, hs0, ← neg_smul, inner_smul_right, real_inner_comm x0 w0]
      ring
    rw [hphi0, hq_s0, hinner_s0, hmu0] at hhelp1
    have hsub1 := P.fBarSubgrad_spec x0 hx0_mem xStar hxStar
    change P.fBar x0 + ⟪P.fBarSubgrad x0, xStar - x0⟫_ℝ ≤ P.fBar xStar at hsub1
    rw [← neg_sub x0 xStar, inner_neg_right] at hsub1
    have hf0 : P.fBar x0 - P.fBar xStar ≤ ⟪P.fBarSubgrad x0, x0 - xStar⟫_ℝ := by linarith
    have hV0_eq : R.V xStar 0 ω =
        a0 * (P.fBar x0 - P.fBar xStar) + a0 * P.g x0 +
          proxConj P.D P.g P.Ψ a0 (P.γ 0) (-s0) + ⟪s0, xStar⟫_ℝ - R.B 0 := by
      simp only [V_def, StochasticProblem.F_def, cumWeight_zero]; ring
    have hs0_star : ⟪s0, xStar⟫_ℝ = a0 * ⟪w0, xStar⟫_ℝ := by
      rw [hs0, inner_smul_left, RCLike.conj_to_real]
    have hmulf := mul_le_mul_of_nonneg_left hf0 ha0_nn
    rw [inner_sub_left, inner_sub_left] at *
    rw [inner_sub_right] at hmulf
    have hring : 1 / (2 * P.mu 0) * (a0 ^ 2 * P.q w0 ^ 2) =
        a0 ^ 2 / (2 * P.mu 0) * P.q w0 ^ 2 := by ring
    linarith [hV0_eq, hs0_star, hmulf]
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure ℙ
  set x0c := (R.T ω₀).x 0
  have hx0_eq : ∀ ω, (R.T ω).x 0 = x0c := fun ω ↦ R.x_zero_const ω ω₀
  have hΨ_nn : 0 ≤ P.γ 0 * P.Ψ x0c :=
    mul_nonneg (P.γ_pos 0).le (P.Ψ_nonneg x0c (R.T ω₀).x_zero_mem)
  have hw0_int : Integrable (fun ω ↦ P.w x0c (R.ξ 0 ω)) ℙ :=
    (R.w_integrable 0).congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [hx0_eq ω])
  let g1 : Ω → ℝ := fun ω ↦ P.a 0 * ⟪P.fBarSubgrad x0c - P.w x0c (R.ξ 0 ω), x0c⟫_ℝ
  let g2 : Ω → ℝ := fun ω ↦ P.a 0 * ⟪P.w x0c (R.ξ 0 ω) - P.fBarSubgrad x0c, xStar⟫_ℝ
  let g3 : Ω → ℝ := fun ω ↦
    (P.a 0 ^ 2 / (2 * P.mu 0)) * (P.q (P.w ((R.T ω).x 0) (R.ξ 0 ω))) ^ 2 - R.B 0
  have h1_int : Integrable g1 ℙ :=
    (((innerSL ℝ x0c).integrable_comp ((integrable_const (P.fBarSubgrad x0c)).sub hw0_int)).congr
      (Eventually.of_forall fun ω ↦ by simp [innerSL_apply_apply, real_inner_comm])).const_mul _
  have h2_int : Integrable g2 ℙ :=
    (((innerSL ℝ xStar).integrable_comp (hw0_int.sub (integrable_const (P.fBarSubgrad x0c)))).congr
      (Eventually.of_forall fun ω ↦ by simp [innerSL_apply_apply, real_inner_comm])).const_mul _
  have h3_int : Integrable g3 ℙ := ((R.q_w_sq_integrable 0).const_mul _).sub (integrable_const _)
  have hle_pt : ∀ ω, R.V xStar 0 ω ≤ (g1 ω + g2 ω) + g3 ω := fun ω ↦ by
    have h := hV0_path ω
    have hxq : P.w ((R.T ω).x 0) (R.ξ 0 ω) = P.w x0c (R.ξ 0 ω) := by rw [hx0_eq ω]
    rw [hx0_eq ω] at h
    simp only [g1, g2, g3, hxq] at *
    linarith
  have hle_int := integral_mono (R.V_integrable xStar 0) ((h1_int.add h2_int).add h3_int) hle_pt
  have hw0_eq : ∫ ω, P.w x0c (R.ξ 0 ω) ∂ℙ = P.fBarSubgrad x0c := by
    have hl : ∫ ω, P.w ((R.T ω).x 0) (R.ξ 0 ω) ∂ℙ = ∫ ω, P.w x0c (R.ξ 0 ω) ∂ℙ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hx0_eq ω])
    have hr : ∫ ω, P.fBarSubgrad ((R.T ω).x 0) ∂ℙ = P.fBarSubgrad x0c := by
      have hcon : (fun ω ↦ P.fBarSubgrad ((R.T ω).x 0)) = fun _ ↦ P.fBarSubgrad x0c :=
        funext fun ω ↦ by rw [hx0_eq ω]
      rw [hcon, integral_const, probReal_univ, one_smul]
    rw [← hl, R.w_zero_integral_eq, hr]
  have h1_zero : ∫ ω, g1 ω ∂ℙ = 0 := integral_const_mul_inner_eq_zero (P.a 0)
    ((integrable_const (P.fBarSubgrad x0c)).sub hw0_int) (by
      change ∫ ω, ((fun _ ↦ P.fBarSubgrad x0c) ω - (fun ω ↦ P.w x0c (R.ξ 0 ω)) ω) ∂ℙ = 0
      rw [integral_sub (integrable_const _) hw0_int, integral_const, probReal_univ, one_smul,
        hw0_eq, sub_self])
  have h2_zero : ∫ ω, g2 ω ∂ℙ = 0 := integral_const_mul_inner_eq_zero (P.a 0)
    (hw0_int.sub (integrable_const (P.fBarSubgrad x0c))) (by
      change ∫ ω, ((fun ω ↦ P.w x0c (R.ξ 0 ω)) ω - (fun _ ↦ P.fBarSubgrad x0c) ω) ∂ℙ = 0
      rw [integral_sub hw0_int (integrable_const _), integral_const, probReal_univ, one_smul,
        hw0_eq, sub_self])
  have h3_zero : ∫ ω, g3 ω ∂ℙ = 0 := by
    have hB0 : R.B 0 =
        (P.a 0 ^ 2 / (2 * P.mu 0)) * ∫ ω, (P.q (P.w ((R.T ω).x 0) (R.ξ 0 ω))) ^ 2 ∂ℙ := by
      simp only [B_def, secondMomentSum_zero, StochasticProblem.mu]
    simp only [g3]
    rw [integral_sub ((R.q_w_sq_integrable 0).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hB0, sub_self]
  have hsum_zero : ∫ ω, ((g1 ω + g2 ω) + g3 ω) ∂ℙ = 0 := by
    change ∫ ω, ((g1 + g2) ω + g3 ω) ∂ℙ = 0
    rw [integral_add (h1_int.add h2_int) h3_int]
    change (∫ ω, (g1 ω + g2 ω) ∂ℙ) + ∫ ω, g3 ω ∂ℙ = 0
    rw [integral_add h1_int h2_int, h1_zero, h2_zero, h3_zero, zero_add, zero_add]
  change (∫ ω, R.V xStar 0 ω ∂ℙ) ≤ ∫ ω, ((g1 ω + g2 ω) + g3 ω) ∂ℙ at hle_int
  linarith [hle_int, hsum_zero]
end StochasticRun

/-! ### 3. Expected individual-convergence bounds -/

/-- Individual-convergence regret bound relative to any feasible reference point `xStar ∈ P.D`:
for all `k : ℕ`,
$$\mathbb{E}[F(x_k)] - F(x_*) \le \frac{\gamma_k}{A_k} \Psi(x_*) + \frac{B_k}{A_k}.$$ -/
theorem thm_conv_of_mem {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (R : StochasticRun P ℱ ℙ) {xStar : E} (hxStar : xStar ∈ P.D) (k : ℕ) :
    (∫ ω, P.F ((R.T ω).x k) ∂ℙ) - P.F xStar ≤
      (P.γ k / cumWeight P.a k) * P.Ψ xStar + R.B k / cumWeight P.a k := by
  have hAk_pos : 0 < cumWeight P.a k := cumWeight_pos P.a_pos k
  have hVk_nonpos : ∫ ω, R.V xStar k ω ∂ℙ ≤ 0 :=
    (R.integral_lyapunov_le_zero hxStar k).trans (R.integral_lyapunov_zero_nonpos hxStar)
  have hadd_phi : ∀ ω,
      cumWeight P.a k * (P.F ((R.T ω).x k) - P.F xStar) ≤
        R.V xStar k ω + P.γ k * P.Ψ xStar + R.B k := fun ω ↦ by
    have hex_k : ∃ yHat ∈ P.D,
        IsMinOn (proxObjective P.g P.Ψ (cumWeight P.a k) (P.γ k) (-(-(R.T ω).s k))) P.D yHat := by
      simpa only [neg_neg] using P.subproblem_has_min k ((R.T ω).s k)
    have hsub := sub_le_proxConj (x := xStar) hex_k hxStar
    have hV_eq : R.V xStar k ω =
        cumWeight P.a k * (P.F ((R.T ω).x k) - P.F xStar) +
          proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) (-(R.T ω).s k) +
          ⟪(R.T ω).s k, xStar⟫_ℝ + cumWeight P.a k * P.g xStar - R.B k := rfl
    rw [inner_neg_left] at hsub
    linarith
  have hLHS_int : Integrable (fun ω ↦ cumWeight P.a k * (P.F ((R.T ω).x k) - P.F xStar)) ℙ :=
    ((R.F_integrable k).sub (integrable_const _)).const_mul _
  have hRHS_int : Integrable (fun ω ↦ R.V xStar k ω + (P.γ k * P.Ψ xStar + R.B k)) ℙ :=
    (R.V_integrable xStar k).add (integrable_const _)
  have hmono := integral_mono hLHS_int hRHS_int fun ω ↦ by linarith [hadd_phi ω]
  have hLHS_eq : ∫ ω, cumWeight P.a k * (P.F ((R.T ω).x k) - P.F xStar) ∂ℙ =
      cumWeight P.a k * ((∫ ω, P.F ((R.T ω).x k) ∂ℙ) - P.F xStar) := by
    rw [integral_const_mul, integral_sub (R.F_integrable k) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hRHS_eq : ∫ ω, (R.V xStar k ω + (P.γ k * P.Ψ xStar + R.B k)) ∂ℙ =
      (∫ ω, R.V xStar k ω ∂ℙ) + (P.γ k * P.Ψ xStar + R.B k) := by
    rw [integral_add (R.V_integrable xStar k) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [hLHS_eq, hRHS_eq] at hmono
  have hbound : cumWeight P.a k * ((∫ ω, P.F ((R.T ω).x k) ∂ℙ) - P.F xStar) ≤
      P.γ k * P.Ψ xStar + R.B k := by linarith
  rw [← le_div_iff₀' hAk_pos, add_div] at hbound
  simpa only [mul_div_assoc, div_mul_eq_mul_div] using hbound

/-- Two-sided expected optimality-gap bound at a minimizer `xStar ∈ P.D` of `P.F` on `P.D`:
for all `k : ℕ`,
$$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \frac{\gamma_k}{A_k} \Psi(x_*) + \frac{B_k}{A_k}.$$ -/
theorem thm_conv {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} {P : StochasticProblem E Ξ μΞ}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (R : StochasticRun P ℱ ℙ) {xStar : E} (hxStar : xStar ∈ P.D)
    (hmin : IsMinOn P.F P.D xStar) (k : ℕ) :
    0 ≤ (∫ ω, P.F ((R.T ω).x k) ∂ℙ) - P.F xStar ∧
      (∫ ω, P.F ((R.T ω).x k) ∂ℙ) - P.F xStar ≤
        (P.γ k / cumWeight P.a k) * P.Ψ xStar + R.B k / cumWeight P.a k := by
  refine ⟨?_, thm_conv_of_mem R hxStar k⟩
  have hmono := integral_mono (integrable_const (P.F xStar)) (R.F_integrable k) fun ω ↦
    hmin ((R.T ω).x_mem P.D_convex P.a_pos k)
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact sub_nonneg.mpr hmono
end StochasticConvergence
end Papers.arxiv_2107_03779
