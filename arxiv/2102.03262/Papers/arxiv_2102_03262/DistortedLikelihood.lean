module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03262.TsallisEntropy
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic

/-!
# Distorted Likelihood and Generalized M-Estimating Equations

This module formalizes maximum distorted likelihood estimation (MDLE) and the general M-estimation
and estimating-equation framework of Mehmet Niyazi Çankaya, *On the estimating equations and
objective functions for parameters of exponential power distribution: Application for disorder*
(`arXiv:2102.03262v1`, Section 1 `\label{defofpsiFintro}`, Section 3 `\label{Llocscale}`, and
Section 4 preliminaries `\label{prelimi}`).

Specifically, we formalize:
1. **Distorted likelihood and log-likelihood**: `distortedLikelihood`, `distortedLogLikelihood`,
   reduction at $\beta = 0$ to ordinary likelihood and log-likelihood, nonnegativity and positivity
   criteria, specialization to `TauCeti.Probability.generalizedNormalPDFReal`, and equivalence of
   maximizing likelihood ($\beta = 0$) with maximizing log-likelihood and minimizing empirical
   negative log-likelihood ($q = 1$).
2. **Generalized M-objectives, score vectors, and estimating equations**: `mObjective`,
   `sampleMObjective`, coordinatewise score `mScoreVec`, estimating-equation predicate
   `IsEstimatingEquationRoot`, chain-rule specializations for $\log$, $\log_q$, and
   $\log(\beta + \cdot)$ (including weighted log-score factorizations), and first-order optimality
   showing that any interior local extremum (`IsLocalExtr`, `IsLocalMin`, or `IsLocalMax`) of a
   differentiable sample M-objective satisfies the system of estimating equations.

## Main declarations

* `Papers.«arxiv-2102.03262».distortedLikelihood`,
  `Papers.«arxiv-2102.03262».distortedLogLikelihood`,
  `Papers.«arxiv-2102.03262».log_distortedLikelihood`,
  `Papers.«arxiv-2102.03262».distortedLikelihood_generalizedNormalPDFReal_pos`,
  `Papers.«arxiv-2102.03262».log_distortedLikelihood_generalizedNormalPDFReal`,
  `Papers.«arxiv-2102.03262».isMaxOn_distortedLikelihood_iff_isMaxOn_distortedLogLikelihood`,
  `Papers.«arxiv-2102.03262».isMaxOn_distortedLikelihood_zero_iff_isMinOn_neg_realQLog_one`.
* `Papers.«arxiv-2102.03262».mObjective`, `Papers.«arxiv-2102.03262».sampleMObjective`,
  `Papers.«arxiv-2102.03262».mScoreVec`, `Papers.«arxiv-2102.03262».IsEstimatingEquationRoot`,
  `Papers.«arxiv-2102.03262».mScoreVec_mObjective_log`,
  `Papers.«arxiv-2102.03262».mScoreVec_mObjective_realQLog`,
  `Papers.«arxiv-2102.03262».mScoreVec_mObjective_realQLog_eq_rpow_one_sub_mul_div`,
  `Papers.«arxiv-2102.03262».mScoreVec_mObjective_log_add`,
  `Papers.«arxiv-2102.03262».mScoreVec_mObjective_log_add_eq_div_mul_div`,
  `Papers.«arxiv-2102.03262».isEstimatingEquationRoot_mScoreVec_of_isLocalExtr`,
  `Papers.«arxiv-2102.03262».isEstimatingEquationRoot_mScoreVec_of_isLocalMin`,
  `Papers.«arxiv-2102.03262».isEstimatingEquationRoot_mScoreVec_of_isLocalMax`.

## Source correspondence

All references are to `EEq.tex` (`arXiv:2102.03262v1`):
* Section 1 (`\label{defofpsiFintro}`): `IsEstimatingEquationRoot`, `isEstimatingEquationRoot_iff`,
  `isEstimatingEquationRoot_iff_forall`.
* Section 3 (`\label{Llocscale}`, `\label{aplusformula1}`): `distortedLikelihood`,
  `distortedLogLikelihood`, `distortedLikelihood_zero`, `distortedLikelihood_nonneg`,
  `distortedLikelihood_pos_of_pos_of_nonneg`, `distortedLikelihood_pos_of_nonneg_of_pos`,
  `log_distortedLikelihood`, `distortedLikelihood_generalizedNormalPDFReal_pos`,
  `log_distortedLikelihood_generalizedNormalPDFReal`,
  `isMaxOn_distortedLikelihood_iff_isMaxOn_distortedLogLikelihood`,
  `isMaxOn_distortedLogLikelihood_zero_iff_isMinOn_neg_log`,
  `isMaxOn_distortedLikelihood_zero_iff_isMinOn_neg_realQLog_one`.
* Section 4 (`\label{prelimi}`):
  - `\label{defofrho}`: `mObjective`, `mObjective_def`, `mObjective_apply`.
  - `\label{defofpsi}`: `mScoreVec`, `mScoreVec_def`, `mScoreVec_apply`,
    `mScoreVec_mObjective`, `mScoreVec_mObjective_log`, `mScoreVec_mObjective_realQLog`,
    `mScoreVec_mObjective_realQLog_eq_rpow_one_sub_mul_div`, `mScoreVec_mObjective_log_add`,
    `mScoreVec_mObjective_log_add_eq_div_mul_div`.
  - `\label{defofrhoF}` and `\label{defofpsiF}`: `sampleMObjective`, `sampleMObjective_def`,
    `sampleMObjective_apply`, `sampleMObjective_mObjective_log_add`,
    `sampleMObjective_mObjective_log`, `sampleMObjective_mObjective_realQLog`,
    `isEstimatingEquationRoot_mScoreVec_of_isLocalExtr_coord`,
    `isEstimatingEquationRoot_mScoreVec_of_isLocalMin_coord`,
    `isEstimatingEquationRoot_mScoreVec_of_isLocalMax_coord`,
    `isEstimatingEquationRoot_mScoreVec_of_isLocalExtr`,
    `isEstimatingEquationRoot_mScoreVec_of_isLocalMin`,
    `isEstimatingEquationRoot_mScoreVec_of_isLocalMax`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal Topology
open Filter Finset ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2102_03262

/-! ### 1. Distorted likelihood, distorted log-likelihood, and generalized normal specialization -/

section DistortedLikelihood

/-- Distorted likelihood function $L^D(\beta, f, x) = \prod_{i = 1}^n (\beta + f(x_i))$ for a
tuning constant $\beta \in \mathbb{R}$, model function $f : \mathbb{R} \to \mathbb{R}$, and sample
$x : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def distortedLikelihood {n : ℕ} (β : ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (β + f (x i))

/-- Definitional unfolding of `distortedLikelihood`. -/
theorem distortedLikelihood_def {n : ℕ} (β : ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    distortedLikelihood β f x = ∏ i : Fin n, (β + f (x i)) := by rfl

/-- At $\beta = 0$, distorted likelihood reduces to the standard sample likelihood
$\prod_i f(x_i)$. -/
@[simp, grind =]
theorem distortedLikelihood_zero {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ) :
    distortedLikelihood 0 f x = ∏ i : Fin n, f (x i) := by
  simp [distortedLikelihood_def]

@[simp, grind =]
theorem distortedLikelihood_fin_zero (β : ℝ) (f : ℝ → ℝ) (x : Fin 0 → ℝ) :
    distortedLikelihood β f x = 1 := by
  simp [distortedLikelihood_def]

/-- Nonnegativity of `distortedLikelihood β f x` when $\beta \ge 0$ and $f(x_i) \ge 0$ for all
$i$. -/
theorem distortedLikelihood_nonneg {n : ℕ} {β : ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hβ : 0 ≤ β) (hf : ∀ i, 0 ≤ f (x i)) :
    0 ≤ distortedLikelihood β f x :=
  Finset.prod_nonneg fun i _ ↦ add_nonneg hβ (hf i)

/-- Strict positivity of `distortedLikelihood β f x` whenever $\beta + f(x_i) > 0$ for all $i$. -/
theorem distortedLikelihood_pos {n : ℕ} {β : ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hpos : ∀ i, 0 < β + f (x i)) :
    0 < distortedLikelihood β f x :=
  Finset.prod_pos fun i _ ↦ hpos i

/-- Strict positivity of `distortedLikelihood β f x` for a strictly positive perturbation
$\beta > 0$ and nonnegative model values $f(x_i) \ge 0$. -/
theorem distortedLikelihood_pos_of_pos_of_nonneg {n : ℕ} {β : ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hβ : 0 < β) (hf : ∀ i, 0 ≤ f (x i)) :
    0 < distortedLikelihood β f x :=
  distortedLikelihood_pos fun i ↦ add_pos_of_pos_of_nonneg hβ (hf i)

/-- Strict positivity of `distortedLikelihood β f x` for $\beta \ge 0$ and strictly positive model
values $f(x_i) > 0$. -/
theorem distortedLikelihood_pos_of_nonneg_of_pos {n : ℕ} {β : ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hβ : 0 ≤ β) (hf : ∀ i, 0 < f (x i)) :
    0 < distortedLikelihood β f x :=
  distortedLikelihood_pos fun i ↦ add_pos_of_nonneg_of_pos hβ (hf i)

/-- Monotonicity of `distortedLikelihood β f x` with respect to $\beta \ge 0$ when
$f(x_i) \ge 0$. -/
theorem distortedLikelihood_mono {n : ℕ} {β₁ β₂ : ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hf : ∀ i, 0 ≤ f (x i)) :
    distortedLikelihood β₁ f x ≤ distortedLikelihood β₂ f x :=
  Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg hβ₁ (hf i)) fun _ _ ↦ add_le_add hβ le_rfl

/-- Distorted log-likelihood $\ell^D(\beta, f, x) = \sum_{i = 1}^n \log(\beta + f(x_i))$. -/
noncomputable def distortedLogLikelihood {n : ℕ} (β : ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (β + f (x i))

/-- Definitional unfolding of `distortedLogLikelihood`. -/
theorem distortedLogLikelihood_def {n : ℕ} (β : ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    distortedLogLikelihood β f x = ∑ i : Fin n, Real.log (β + f (x i)) := by rfl

/-- At $\beta = 0$, distorted log-likelihood reduces to the standard sample log-likelihood
$\sum_i \log f(x_i)$. -/
@[simp, grind =]
theorem distortedLogLikelihood_zero {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ) :
    distortedLogLikelihood 0 f x = ∑ i : Fin n, Real.log (f (x i)) := by
  simp [distortedLogLikelihood_def]

@[simp, grind =]
theorem distortedLogLikelihood_fin_zero (β : ℝ) (f : ℝ → ℝ) (x : Fin 0 → ℝ) :
    distortedLogLikelihood β f x = 0 := by
  simp [distortedLogLikelihood_def]

/-- Whenever $\beta + f(x_i) > 0$ for all $i$, the logarithm of `distortedLikelihood β f x` equals
`distortedLogLikelihood β f x`. -/
theorem log_distortedLikelihood {n : ℕ} {β : ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hpos : ∀ i, 0 < β + f (x i)) :
    Real.log (distortedLikelihood β f x) = distortedLogLikelihood β f x := by
  rw [distortedLikelihood_def, distortedLogLikelihood_def, Real.log_prod fun i _ ↦ (hpos i).ne']

/-- Whenever $\beta + f(x_i) > 0$ for all $i$, exponentiating `distortedLogLikelihood β f x`
recovers `distortedLikelihood β f x`. -/
theorem exp_distortedLogLikelihood {n : ℕ} {β : ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hpos : ∀ i, 0 < β + f (x i)) :
    Real.exp (distortedLogLikelihood β f x) = distortedLikelihood β f x := by
  rw [← log_distortedLikelihood hpos, Real.exp_log (distortedLikelihood_pos hpos)]

/-- Intended-domain positivity for the exponential power (generalized normal) density
`generalizedNormalPDFReal μ σ α`: for $\beta \ge 0$, $\sigma > 0$, and $\alpha > 0$, the distorted
likelihood is strictly positive on every sample $x : \mathrm{Fin}\, n \to \mathbb{R}$. -/
theorem distortedLikelihood_generalizedNormalPDFReal_pos {n : ℕ} {β μ σ α : ℝ}
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hα : 0 < α) (x : Fin n → ℝ) :
    0 < distortedLikelihood β (generalizedNormalPDFReal μ σ α) x :=
  distortedLikelihood_pos_of_nonneg_of_pos hβ fun i ↦ generalizedNormalPDFReal_pos hσ hα μ (x i)

/-- Logarithm of the distorted likelihood for `generalizedNormalPDFReal μ σ α` with $\beta \ge 0$,
$\sigma > 0$, and $\alpha > 0$. -/
theorem log_distortedLikelihood_generalizedNormalPDFReal {n : ℕ} {β μ σ α : ℝ}
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hα : 0 < α) (x : Fin n → ℝ) :
    Real.log (distortedLikelihood β (generalizedNormalPDFReal μ σ α) x) =
      distortedLogLikelihood β (generalizedNormalPDFReal μ σ α) x :=
  log_distortedLikelihood fun i ↦
    add_pos_of_nonneg_of_pos hβ (generalizedNormalPDFReal_pos hσ hα μ (x i))

/-- Over any parameter set $S \subseteq \Theta$ on which $\beta + f(x_i, \theta) > 0$ for all $i$,
maximizing `distortedLikelihood` at $\hat{\theta} \in S$ is equivalent to maximizing
`distortedLogLikelihood` at $\hat{\theta}$. -/
theorem isMaxOn_distortedLikelihood_iff_isMaxOn_distortedLogLikelihood
    {Θ : Type*} {n : ℕ} {β : ℝ} {f : ℝ → Θ → ℝ} {x : Fin n → ℝ} {S : Set Θ} {θHat : Θ}
    (hθHat : θHat ∈ S) (hpos : ∀ θ ∈ S, ∀ i, 0 < β + f (x i) θ) :
    IsMaxOn (fun θ ↦ distortedLikelihood β (f · θ) x) S θHat ↔
      IsMaxOn (fun θ ↦ distortedLogLikelihood β (f · θ) x) S θHat := by
  refine forall₂_congr fun θ hθ ↦ ?_
  change distortedLikelihood β (f · θ) x ≤ distortedLikelihood β (f · θHat) x ↔
    distortedLogLikelihood β (f · θ) x ≤ distortedLogLikelihood β (f · θHat) x
  rw [← exp_distortedLogLikelihood (hpos θ hθ), ← exp_distortedLogLikelihood (hpos θHat hθHat),
    Real.exp_le_exp]

/-- Maximizing the standard log-likelihood ($\beta = 0$) over $S \subseteq \Theta$ is equivalent to
minimizing the empirical negative log-likelihood / Shannon cross-entropy sum
$\sum_i -\log f(x_i, \theta)$ over $S$. -/
theorem isMaxOn_distortedLogLikelihood_zero_iff_isMinOn_neg_log
    {Θ : Type*} {n : ℕ} (f : ℝ → Θ → ℝ) (x : Fin n → ℝ) (S : Set Θ) (θHat : Θ) :
    IsMaxOn (fun θ ↦ distortedLogLikelihood 0 (f · θ) x) S θHat ↔
      IsMinOn (fun θ ↦ ∑ i : Fin n, -Real.log (f (x i) θ)) S θHat := by
  refine forall₂_congr fun θ _ ↦ ?_
  change distortedLogLikelihood 0 (f · θ) x ≤ distortedLogLikelihood 0 (f · θHat) x ↔
    (∑ i : Fin n, -Real.log (f (x i) θHat)) ≤ ∑ i : Fin n, -Real.log (f (x i) θ)
  rw [distortedLogLikelihood_zero, distortedLogLikelihood_zero, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib, neg_le_neg_iff]

/-- Equivalence of maximum likelihood ($\beta = 0$) and minimum empirical $q = 1$ negative
$q$-log-likelihood / Shannon cross-entropy over any parameter set $S \subseteq \Theta$ with
strictly positive model evaluations $f(x_i, \theta) > 0$. -/
theorem isMaxOn_distortedLikelihood_zero_iff_isMinOn_neg_realQLog_one
    {Θ : Type*} {n : ℕ} {f : ℝ → Θ → ℝ} {x : Fin n → ℝ} {S : Set Θ} {θHat : Θ}
    (hθHat : θHat ∈ S) (hpos : ∀ θ ∈ S, ∀ i, 0 < f (x i) θ) :
    IsMaxOn (fun θ ↦ distortedLikelihood 0 (f · θ) x) S θHat ↔
      IsMinOn (fun θ ↦ ∑ i : Fin n, -realQLog 1 (f (x i) θ)) S θHat := by
  have hpos₀ : ∀ θ ∈ S, ∀ i, 0 < 0 + f (x i) θ := fun θ hθ i ↦ by simpa using hpos θ hθ i
  rw [isMaxOn_distortedLikelihood_iff_isMaxOn_distortedLogLikelihood hθHat hpos₀,
    isMaxOn_distortedLogLikelihood_zero_iff_isMinOn_neg_log]
  simp only [realQLog_one]

end DistortedLikelihood

/-! ### 2. Generalized M-objectives, score vectors, and estimating equations -/

section MEstimation

/-- Generalized single-observation M-objective $\rho(x; \theta) = \Lambda(f(x; \theta))$ formed by
composing a link / generalized-logarithm function $\Lambda : \mathbb{R} \to \mathbb{R}$ with a
parametric model $f : \mathbb{R} \to \Theta \to \mathbb{R}$. -/
def mObjective {Θ : Type*} (Λ : ℝ → ℝ) (f : ℝ → Θ → ℝ) (x : ℝ) (θ : Θ) : ℝ :=
  Λ (f x θ)

/-- Definitional unfolding of `mObjective`. -/
theorem mObjective_def {Θ : Type*} (Λ : ℝ → ℝ) (f : ℝ → Θ → ℝ) :
    mObjective Λ f = fun x θ ↦ Λ (f x θ) := by rfl

@[simp, grind =]
theorem mObjective_apply {Θ : Type*} (Λ : ℝ → ℝ) (f : ℝ → Θ → ℝ) (x : ℝ) (θ : Θ) :
    mObjective Λ f x θ = Λ (f x θ) := by rfl

/-- Sample M-objective function $\sum_{i = 1}^n \rho(x_i; \theta)$ aggregated across observations
$x : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def sampleMObjective {Θ : Type*} {n : ℕ} (ρ : ℝ → Θ → ℝ) (x : Fin n → ℝ) (θ : Θ) :
    ℝ :=
  ∑ i : Fin n, ρ (x i) θ

/-- Definitional unfolding of `sampleMObjective`. -/
theorem sampleMObjective_def {Θ : Type*} {n : ℕ} (ρ : ℝ → Θ → ℝ) (x : Fin n → ℝ) :
    sampleMObjective ρ x = fun θ ↦ ∑ i : Fin n, ρ (x i) θ := by rfl

@[simp, grind =]
theorem sampleMObjective_apply {Θ : Type*} {n : ℕ} (ρ : ℝ → Θ → ℝ) (x : Fin n → ℝ) (θ : Θ) :
    sampleMObjective ρ x θ = ∑ i : Fin n, ρ (x i) θ := by rfl

/-- The sample M-objective associated with $\Lambda(u) = \log(\beta + u)$ coincides with
`distortedLogLikelihood β (f · θ) x`. -/
theorem sampleMObjective_mObjective_log_add {Θ : Type*} {n : ℕ} (β : ℝ) (f : ℝ → Θ → ℝ)
    (x : Fin n → ℝ) (θ : Θ) :
    sampleMObjective (mObjective (fun u ↦ Real.log (β + u)) f) x θ =
      distortedLogLikelihood β (f · θ) x := by
  simp [distortedLogLikelihood_def]

/-- The sample M-objective associated with $\Lambda = \log$ coincides with the standard
log-likelihood `distortedLogLikelihood 0 (f · θ) x`. -/
theorem sampleMObjective_mObjective_log {Θ : Type*} {n : ℕ} (f : ℝ → Θ → ℝ)
    (x : Fin n → ℝ) (θ : Θ) :
    sampleMObjective (mObjective Real.log f) x θ = distortedLogLikelihood 0 (f · θ) x := by
  simp [distortedLogLikelihood_def]

/-- The sample M-objective associated with $\Lambda = \log_q$ evaluates to the $q$-log-likelihood
sum $\sum_{i = 1}^n \log_q(f(x_i; \theta))$. -/
theorem sampleMObjective_mObjective_realQLog {Θ : Type*} {n : ℕ} (q : ℝ) (f : ℝ → Θ → ℝ)
    (x : Fin n → ℝ) (θ : Θ) :
    sampleMObjective (mObjective (realQLog q) f) x θ =
      ∑ i : Fin n, realQLog q (f (x i) θ) := by
  simp

/-- Coordinatewise partial-derivative score vector
$\Psi_j(x; \theta) = \frac{\partial}{\partial \theta_j} \rho(x; \theta)$ for a $p$-dimensional
parameter vector $\theta : \mathrm{Fin}\, p \to \mathbb{R}$. -/
noncomputable def mScoreVec {p : ℕ} (ρ : ℝ → (Fin p → ℝ) → ℝ) (x : ℝ) (θ : Fin p → ℝ)
    (j : Fin p) : ℝ :=
  deriv (fun t ↦ ρ x (Function.update θ j t)) (θ j)

/-- Definitional unfolding of `mScoreVec`. -/
theorem mScoreVec_def {p : ℕ} (ρ : ℝ → (Fin p → ℝ) → ℝ) :
    mScoreVec ρ = fun x θ j ↦ deriv (fun t ↦ ρ x (Function.update θ j t)) (θ j) := by rfl

@[simp, grind =]
theorem mScoreVec_apply {p : ℕ} (ρ : ℝ → (Fin p → ℝ) → ℝ) (x : ℝ) (θ : Fin p → ℝ) (j : Fin p) :
    mScoreVec ρ x θ j = deriv (fun t ↦ ρ x (Function.update θ j t)) (θ j) := by rfl

/-- Predicate stating that $\hat{\theta} \in \mathbb{R}^p$ is a root of the system of estimating
equations $\sum_{i = 1}^n \Psi(x_i; \hat{\theta}) = 0$. -/
def IsEstimatingEquationRoot {n p : ℕ} (Ψ : ℝ → (Fin p → ℝ) → Fin p → ℝ) (x : Fin n → ℝ)
    (θHat : Fin p → ℝ) : Prop :=
  ∑ i : Fin n, Ψ (x i) θHat = 0

/-- Definitional unfolding of `IsEstimatingEquationRoot`. -/
theorem isEstimatingEquationRoot_def {n p : ℕ} (Ψ : ℝ → (Fin p → ℝ) → Fin p → ℝ)
    (x : Fin n → ℝ) (θHat : Fin p → ℝ) :
    IsEstimatingEquationRoot Ψ x θHat ↔ ∑ i : Fin n, Ψ (x i) θHat = 0 := by rfl

@[simp, grind =]
theorem isEstimatingEquationRoot_iff {n p : ℕ} (Ψ : ℝ → (Fin p → ℝ) → Fin p → ℝ)
    (x : Fin n → ℝ) (θHat : Fin p → ℝ) :
    IsEstimatingEquationRoot Ψ x θHat ↔ ∑ i : Fin n, Ψ (x i) θHat = 0 := by rfl

/-- Coordinatewise characterization of `IsEstimatingEquationRoot`: every component $j \in
\mathrm{Fin}\, p$ of the sample score sum vanishes. -/
theorem isEstimatingEquationRoot_iff_forall {n p : ℕ} (Ψ : ℝ → (Fin p → ℝ) → Fin p → ℝ)
    (x : Fin n → ℝ) (θHat : Fin p → ℝ) :
    IsEstimatingEquationRoot Ψ x θHat ↔ ∀ j : Fin p, ∑ i : Fin n, Ψ (x i) θHat j = 0 := by
  rw [isEstimatingEquationRoot_iff, funext_iff]
  simp [Finset.sum_apply]

/-- Negating the score vector leaves the estimating-equation root condition invariant. -/
@[grind =]
theorem isEstimatingEquationRoot_neg_iff {n p : ℕ} (Ψ : ℝ → (Fin p → ℝ) → Fin p → ℝ)
    (x : Fin n → ℝ) (θHat : Fin p → ℝ) :
    IsEstimatingEquationRoot (-Ψ) x θHat ↔ IsEstimatingEquationRoot Ψ x θHat := by
  simp [Finset.sum_neg_distrib]

/-- Coordinatewise `HasDerivAt` chain rule for `mObjective Λ f`. -/
theorem hasDerivAt_mObjective_update {p : ℕ} {Λ : ℝ → ℝ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : ℝ} {θ : Fin p → ℝ} {j : Fin p} {Λ' f' : ℝ}
    (hΛ : HasDerivAt Λ Λ' (f x θ))
    (hf : HasDerivAt (fun t ↦ f x (Function.update θ j t)) f' (θ j)) :
    HasDerivAt (fun t ↦ mObjective Λ f x (Function.update θ j t)) (Λ' * f') (θ j) := by
  have hΛ' : HasDerivAt Λ Λ' (f x (Function.update θ j (θ j))) := by
    rwa [Function.update_eq_self]
  exact hΛ'.comp (θ j) hf

/-- General chain-rule formula $\Psi_j(x; \theta) = \Lambda'(f(x; \theta)) \cdot \partial_j f(x;
\theta)$ for `mScoreVec (mObjective Λ f)`. -/
theorem mScoreVec_mObjective {p : ℕ} {Λ : ℝ → ℝ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : ℝ} {θ : Fin p → ℝ} {j : Fin p} {Λ' f' : ℝ}
    (hΛ : HasDerivAt Λ Λ' (f x θ))
    (hf : HasDerivAt (fun t ↦ f x (Function.update θ j t)) f' (θ j)) :
    mScoreVec (mObjective Λ f) x θ j = Λ' * f' :=
  (hasDerivAt_mObjective_update hΛ hf).deriv

/-- Ordinary log-likelihood score specialization ($\Lambda = \log$): if $f(x; \theta) > 0$ and
$t \mapsto f(x; \theta[j \mapsto t])$ has derivative $f'$ at $\theta_j$, then
$\Psi_j(x; \theta) = f' / f(x; \theta)$. -/
theorem mScoreVec_mObjective_log {p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : ℝ} {θ : Fin p → ℝ} {j : Fin p} {f' : ℝ}
    (hf_pos : 0 < f x θ)
    (hf : HasDerivAt (fun t ↦ f x (Function.update θ j t)) f' (θ j)) :
    mScoreVec (mObjective Real.log f) x θ j = f' / f x θ := by
  rw [mScoreVec_mObjective (Real.hasDerivAt_log hf_pos.ne') hf, inv_mul_eq_div]

/-- Deformed $q$-log-likelihood score specialization ($\Lambda = \log_q$, valid for all
$q \in \mathbb{R}$): if $f(x; \theta) > 0$ and $t \mapsto f(x; \theta[j \mapsto t])$ has derivative
$f'$ at $\theta_j$, then $\Psi_j(x; \theta) = f(x; \theta)^{-q} f'$. -/
theorem mScoreVec_mObjective_realQLog {p : ℕ} (q : ℝ) {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : ℝ} {θ : Fin p → ℝ} {j : Fin p} {f' : ℝ}
    (hf_pos : 0 < f x θ)
    (hf : HasDerivAt (fun t ↦ f x (Function.update θ j t)) f' (θ j)) :
    mScoreVec (mObjective (realQLog q) f) x θ j = (f x θ) ^ (-q) * f' :=
  mScoreVec_mObjective (hasDerivAt_realQLog q hf_pos) hf

/-- Weighted log-score factorization for $\Lambda = \log_q$:
$\Psi_j(x; \theta) = f(x; \theta)^{1 - q} \cdot (f' / f(x; \theta))$ for all $q \in \mathbb{R}$ and
$f(x; \theta) > 0$. -/
theorem mScoreVec_mObjective_realQLog_eq_rpow_one_sub_mul_div {p : ℕ} (q : ℝ)
    {f : ℝ → (Fin p → ℝ) → ℝ} {x : ℝ} {θ : Fin p → ℝ} {j : Fin p} {f' : ℝ}
    (hf_pos : 0 < f x θ)
    (hf : HasDerivAt (fun t ↦ f x (Function.update θ j t)) f' (θ j)) :
    mScoreVec (mObjective (realQLog q) f) x θ j = (f x θ) ^ (1 - q) * (f' / f x θ) := by
  rw [mScoreVec_mObjective_realQLog q hf_pos hf]
  have hpow : (f x θ) ^ (1 - q) / f x θ = (f x θ) ^ (-q) := by
    conv_lhs => rhs; rw [← Real.rpow_one (f x θ)]
    rw [← Real.rpow_sub hf_pos, show (1 : ℝ) - q - 1 = -q by ring]
  rw [← hpow]
  ring

/-- Distorted log-likelihood score specialization ($\Lambda(u) = \log(\beta + u)$): for
$\beta \ge 0$, $f(x; \theta) > 0$, and coordinate derivative $f'$ at $\theta_j$,
$\Psi_j(x; \theta) = f' / (\beta + f(x; \theta))$. -/
theorem mScoreVec_mObjective_log_add {p : ℕ} {β : ℝ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : ℝ} {θ : Fin p → ℝ} {j : Fin p} {f' : ℝ}
    (hβ : 0 ≤ β) (hf_pos : 0 < f x θ)
    (hf : HasDerivAt (fun t ↦ f x (Function.update θ j t)) f' (θ j)) :
    mScoreVec (mObjective (fun u ↦ Real.log (β + u)) f) x θ j = f' / (β + f x θ) := by
  have hβf : 0 < β + f x θ := add_pos_of_nonneg_of_pos hβ hf_pos
  have hlin : HasDerivAt (fun u : ℝ ↦ β + u) 1 (f x θ) :=
    (hasDerivAt_id (f x θ)).const_add β
  have hΛ : HasDerivAt (fun u : ℝ ↦ Real.log (β + u)) ((β + f x θ)⁻¹ * 1) (f x θ) :=
    HasDerivAt.comp (f x θ) (Real.hasDerivAt_log hβf.ne') hlin
  rw [mul_one] at hΛ
  rw [mScoreVec_mObjective hΛ hf, inv_mul_eq_div]

/-- Weighted log-score factorization for distorted log-likelihood ($\Lambda(u) = \log(\beta + u)$):
for $\beta \ge 0$ and $f(x; \theta) > 0$,
$\Psi_j(x; \theta) = \frac{f(x; \theta)}{\beta + f(x; \theta)} \cdot \frac{f'}{f(x; \theta)}$. -/
theorem mScoreVec_mObjective_log_add_eq_div_mul_div {p : ℕ} {β : ℝ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : ℝ} {θ : Fin p → ℝ} {j : Fin p} {f' : ℝ}
    (hβ : 0 ≤ β) (hf_pos : 0 < f x θ)
    (hf : HasDerivAt (fun t ↦ f x (Function.update θ j t)) f' (θ j)) :
    mScoreVec (mObjective (fun u ↦ Real.log (β + u)) f) x θ j =
      (f x θ / (β + f x θ)) * (f' / f x θ) := by
  rw [mScoreVec_mObjective_log_add hβ hf_pos hf]
  have hβf : β + f x θ ≠ 0 := (add_pos_of_nonneg_of_pos hβ hf_pos).ne'
  field_simp [hf_pos.ne', hβf]

private lemma continuous_update_coord {p : ℕ} (θ : Fin p → ℝ) (j : Fin p) :
    Continuous (fun t : ℝ ↦ Function.update θ j t) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self]
    exact continuous_id'
  · simp only [Function.update_of_ne hkj]
    exact continuous_const

private lemma differentiableAt_update_coord {p : ℕ} (θ : Fin p → ℝ) (j : Fin p) (t₀ : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Function.update θ j t) t₀ := by
  rw [differentiableAt_pi]
  intro k
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [Function.update_of_ne hkj]

/-- First-order optimality under coordinatewise differentiability: any local extremum
(`IsLocalExtr`) of `sampleMObjective ρ x` at $\hat{\theta} \in \mathbb{R}^p$ is a root of the
estimating equations `IsEstimatingEquationRoot (mScoreVec ρ) x θHat`. -/
theorem isEstimatingEquationRoot_mScoreVec_of_isLocalExtr_coord {n p : ℕ}
    {ρ : ℝ → (Fin p → ℝ) → ℝ} {x : Fin n → ℝ} {θHat : Fin p → ℝ}
    (hdiff : ∀ i : Fin n, ∀ j : Fin p,
      DifferentiableAt ℝ (fun t ↦ ρ (x i) (Function.update θHat j t)) (θHat j))
    (hextr : IsLocalExtr (sampleMObjective ρ x) θHat) :
    IsEstimatingEquationRoot (mScoreVec ρ) x θHat := by
  rw [isEstimatingEquationRoot_iff_forall]
  intro j
  have hcont : ContinuousAt (fun t : ℝ ↦ Function.update θHat j t) (θHat j) :=
    (continuous_update_coord θHat j).continuousAt
  have hextr_upd : IsLocalExtr (sampleMObjective ρ x) (Function.update θHat j (θHat j)) := by
    rw [Function.update_eq_self]
    exact hextr
  have hextr_j : IsLocalExtr (fun t : ℝ ↦ sampleMObjective ρ x (Function.update θHat j t))
      (θHat j) :=
    hextr_upd.comp_continuous hcont
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ sampleMObjective ρ x (Function.update θHat j t))
      (∑ i : Fin n, mScoreVec ρ (x i) θHat j) (θHat j) := by
    simp only [sampleMObjective_apply, mScoreVec_apply]
    exact HasDerivAt.fun_sum fun i _ ↦ (hdiff i j).hasDerivAt
  exact hextr_j.hasDerivAt_eq_zero hsum_deriv

/-- Coordinatewise-differentiable local minimizer version: any `IsLocalMin` of
`sampleMObjective ρ x` satisfies `IsEstimatingEquationRoot (mScoreVec ρ) x θHat`. -/
theorem isEstimatingEquationRoot_mScoreVec_of_isLocalMin_coord {n p : ℕ}
    {ρ : ℝ → (Fin p → ℝ) → ℝ} {x : Fin n → ℝ} {θHat : Fin p → ℝ}
    (hdiff : ∀ i : Fin n, ∀ j : Fin p,
      DifferentiableAt ℝ (fun t ↦ ρ (x i) (Function.update θHat j t)) (θHat j))
    (hmin : IsLocalMin (sampleMObjective ρ x) θHat) :
    IsEstimatingEquationRoot (mScoreVec ρ) x θHat :=
  isEstimatingEquationRoot_mScoreVec_of_isLocalExtr_coord hdiff (Or.inl hmin)

/-- Coordinatewise-differentiable local maximizer version: any `IsLocalMax` of
`sampleMObjective ρ x` satisfies `IsEstimatingEquationRoot (mScoreVec ρ) x θHat`. -/
theorem isEstimatingEquationRoot_mScoreVec_of_isLocalMax_coord {n p : ℕ}
    {ρ : ℝ → (Fin p → ℝ) → ℝ} {x : Fin n → ℝ} {θHat : Fin p → ℝ}
    (hdiff : ∀ i : Fin n, ∀ j : Fin p,
      DifferentiableAt ℝ (fun t ↦ ρ (x i) (Function.update θHat j t)) (θHat j))
    (hmax : IsLocalMax (sampleMObjective ρ x) θHat) :
    IsEstimatingEquationRoot (mScoreVec ρ) x θHat :=
  isEstimatingEquationRoot_mScoreVec_of_isLocalExtr_coord hdiff (Or.inr hmax)

/-- First-order optimality under Fréchet differentiability: if each observation objective
$\theta \mapsto \rho(x_i; \theta)$ is differentiable at an interior local extremum $\hat{\theta}$,
then $\hat{\theta}$ satisfies `IsEstimatingEquationRoot (mScoreVec ρ) x θHat`. -/
theorem isEstimatingEquationRoot_mScoreVec_of_isLocalExtr {n p : ℕ}
    {ρ : ℝ → (Fin p → ℝ) → ℝ} {x : Fin n → ℝ} {θHat : Fin p → ℝ}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (ρ (x i)) θHat)
    (hextr : IsLocalExtr (sampleMObjective ρ x) θHat) :
    IsEstimatingEquationRoot (mScoreVec ρ) x θHat := by
  refine isEstimatingEquationRoot_mScoreVec_of_isLocalExtr_coord (fun i j ↦ ?_) hextr
  have hdi : DifferentiableAt ℝ (ρ (x i)) (Function.update θHat j (θHat j)) := by
    rw [Function.update_eq_self]
    exact hdiff i
  exact DifferentiableAt.comp (θHat j) hdi (differentiableAt_update_coord θHat j (θHat j))

/-- Any interior local minimum (`IsLocalMin`) of `sampleMObjective ρ x` with differentiable
observation objectives $\rho(x_i; \cdot)$ at $\hat{\theta}$ satisfies
`IsEstimatingEquationRoot (mScoreVec ρ) x θHat`. -/
theorem isEstimatingEquationRoot_mScoreVec_of_isLocalMin {n p : ℕ}
    {ρ : ℝ → (Fin p → ℝ) → ℝ} {x : Fin n → ℝ} {θHat : Fin p → ℝ}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (ρ (x i)) θHat)
    (hmin : IsLocalMin (sampleMObjective ρ x) θHat) :
    IsEstimatingEquationRoot (mScoreVec ρ) x θHat :=
  isEstimatingEquationRoot_mScoreVec_of_isLocalExtr hdiff (Or.inl hmin)

/-- Any interior local maximum (`IsLocalMax`) of `sampleMObjective ρ x` with differentiable
observation objectives $\rho(x_i; \cdot)$ at $\hat{\theta}$ satisfies
`IsEstimatingEquationRoot (mScoreVec ρ) x θHat`. -/
theorem isEstimatingEquationRoot_mScoreVec_of_isLocalMax {n p : ℕ}
    {ρ : ℝ → (Fin p → ℝ) → ℝ} {x : Fin n → ℝ} {θHat : Fin p → ℝ}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (ρ (x i)) θHat)
    (hmax : IsLocalMax (sampleMObjective ρ x) θHat) :
    IsEstimatingEquationRoot (mScoreVec ρ) x θHat :=
  isEstimatingEquationRoot_mScoreVec_of_isLocalExtr hdiff (Or.inr hmax)

end MEstimation

end Papers.arxiv_2102_03262
