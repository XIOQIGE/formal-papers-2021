module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Grassberger, "On Generalized
   Sch\"urmann Entropy Estimators", arXiv:2111.11175 (v1), https://arxiv.org/abs/2111.11175.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Multinomial.Marginal
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Definitions for Generalized Schürmann Entropy Estimators

Core mathematical definitions and equational API for Peter Grassberger,
*On Generalized Schürmann Entropy Estimators* (`arXiv:2111.11175v1`).

## Main declarations

* `trinomialProb`: two-box joint marginal trinomial probability mass (Eq. (5)).
* `shannonEntropyBoxes`: Shannon entropy $H = -\sum_i p_i \ln p_i$ on a probability simplex
  (Eq. (3)).
* `boxExpectation`: single-box binomial expectation $\mathbb{E}_{N,p}[f_n]$ over $1 \le n \le N$
  (Eq. (12)).
* `poissonExpectation`: single-box Poisson expectation over $n \ge 1$.
* `grassbergerEstimator`, `generalizedBoxEstimator`, `naiveEntropyEstimator`: Grassberger-type
  entropy estimators (Eqs. (7)–(9)).
* `grassbergerSeq`, `schuermannResidual`, `schuermannSeq`: the Grassberger sequence $G_n$,
  Schürmann residual $g_n(a)$, and one-parameter sequence $G_n(a)$ (Eqs. (17), (19), (30)).
* `grassbergerGEstimator`, `schuermannPoissonEstimator`, `generalizedSchuermannEstimator`:
  the Grassberger estimator $\hat{H}_G$, Poisson Schürmann estimator, and binomial-exact
  generalized Schürmann estimator $\hat{H}_{\mathrm{opt}}$ (Eqs. (18), (22), (27)).
* `optimalSchuermannParam`: bias-optimal box parameter $a_i^* = (1 - p_i) / p_i$ (Eq. (28)).
* `multinomialExpectation`, `multinomialBias`, `multinomialVariance`: expectation, bias, and
  variance under `TauCeti.Probability.multinomialMeasure` (Eq. (4)).

## Source correspondence

* Equations (1)–(12), (17)–(19), (22), (27)–(28), (30) in
  `schuermann.tex` (`arXiv:2111.11175v1`).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_11175

/-- Two-box joint marginal trinomial probability mass for $N$ trials and box probabilities
`p₁, p₂` with counts `n₁, n₂` (Eq. (5)). Evaluates to `0` when
`N < n₁ + n₂`. -/
def trinomialProb (N n₁ n₂ : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  if n₁ + n₂ ≤ N then
    ((N.factorial : ℝ) /
      ((n₁.factorial : ℝ) * (n₂.factorial : ℝ) * ((N - n₁ - n₂).factorial : ℝ))) *
      p₁ ^ n₁ * p₂ ^ n₂ * (1 - p₁ - p₂) ^ (N - n₁ - n₂)
  else 0

/-- Defining formula for `trinomialProb`. -/
theorem trinomialProb_def (N n₁ n₂ : ℕ) (p₁ p₂ : ℝ) :
    trinomialProb N n₁ n₂ p₁ p₂ =
      if n₁ + n₂ ≤ N then
        ((N.factorial : ℝ) /
          ((n₁.factorial : ℝ) * (n₂.factorial : ℝ) * ((N - n₁ - n₂).factorial : ℝ))) *
          p₁ ^ n₁ * p₂ ^ n₂ * (1 - p₁ - p₂) ^ (N - n₁ - n₂)
      else 0 := (rfl)

/-- Evaluation of `trinomialProb` when `n₁ + n₂ ≤ N`. -/
@[simp]
theorem trinomialProb_of_le {N n₁ n₂ : ℕ} (h : n₁ + n₂ ≤ N) (p₁ p₂ : ℝ) :
    trinomialProb N n₁ n₂ p₁ p₂ =
      ((N.factorial : ℝ) /
        ((n₁.factorial : ℝ) * (n₂.factorial : ℝ) * ((N - n₁ - n₂).factorial : ℝ))) *
        p₁ ^ n₁ * p₂ ^ n₂ * (1 - p₁ - p₂) ^ (N - n₁ - n₂) := by
  simp [trinomialProb_def, h]

/-- Evaluation of `trinomialProb` when `N < n₁ + n₂`. -/
@[simp]
theorem trinomialProb_of_gt {N n₁ n₂ : ℕ} (h : N < n₁ + n₂) (p₁ p₂ : ℝ) :
    trinomialProb N n₁ n₂ p₁ p₂ = 0 := by
  simp [trinomialProb_def, not_le.mpr h]

/-- Shannon entropy $H(p) = -\sum_{i} p_i \ln p_i$ in natural units on a finite probability
simplex (Eq. (3)). -/
def shannonEntropyBoxes {ι : Type*} [Fintype ι] (p : StdSimplex NNReal ι) : ℝ :=
  -∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ)

/-- Defining formula for `shannonEntropyBoxes`. -/
theorem shannonEntropyBoxes_def {ι : Type*} [Fintype ι] (p : StdSimplex NNReal ι) :
    shannonEntropyBoxes p = -∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ) := (rfl)

/-- Single-box binomial expectation $\mathbb{E}_{N,p}[f_n] = \sum_{n=1}^N f_n \binom{N}{n}
p^n (1-p)^{N-n}$ (Eq. (12)). -/
def boxExpectation (N : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, f n * (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)

/-- Defining formula for `boxExpectation`. -/
theorem boxExpectation_def (N : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    boxExpectation N p f =
      ∑ n ∈ Finset.Icc 1 N, f n * (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) := (rfl)

/-- Single-box Poisson expectation $\sum_{n=1}^\infty f_n \frac{z^n}{n!} e^{-z}$ over positive
counts $n \ge 1$. -/
def poissonExpectation (z : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, f (n + 1) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)

/-- Defining formula for `poissonExpectation`. -/
theorem poissonExpectation_def (z : ℝ) (f : ℕ → ℝ) :
    poissonExpectation z f =
      ∑' n : ℕ, f (n + 1) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) := (rfl)

/-- Grassberger single-sequence entropy estimator $\hat{H}_\phi = \ln N - \frac{1}{N} \sum_i
n_i \phi(n_i)$ (Eq. (9)). -/
def grassbergerEstimator {ι : Type*} [Fintype ι] (N : ℕ) (φ : ℕ → ℝ) (n : ι → ℕ) : ℝ :=
  Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * φ (n i)

/-- Defining formula for `grassbergerEstimator`. -/
theorem grassbergerEstimator_def {ι : Type*} [Fintype ι] (N : ℕ) (φ : ℕ → ℝ) (n : ι → ℕ) :
    grassbergerEstimator N φ n =
      Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * φ (n i) := (rfl)

/-- Box-dependent generalized entropy estimator $\hat{H}_\Phi = \ln N - \frac{1}{N} \sum_i
n_i \Phi_i(n_i)$. -/
def generalizedBoxEstimator {ι : Type*} [Fintype ι] (N : ℕ) (Φ : ι → ℕ → ℝ) (n : ι → ℕ) : ℝ :=
  Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * Φ i (n i)

/-- Defining formula for `generalizedBoxEstimator`. -/
theorem generalizedBoxEstimator_def {ι : Type*} [Fintype ι]
    (N : ℕ) (Φ : ι → ℕ → ℝ) (n : ι → ℕ) :
    generalizedBoxEstimator N Φ n =
      Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * Φ i (n i) := (rfl)

/-- Naive (maximum-likelihood) entropy estimator $\hat{H}_{\mathrm{naive}} = \ln N -
\frac{1}{N} \sum_i n_i \ln n_i$ (Eq. (7)). -/
def naiveEntropyEstimator {ι : Type*} [Fintype ι] (N : ℕ) (n : ι → ℕ) : ℝ :=
  Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * Real.log (n i : ℝ)

/-- Defining formula for `naiveEntropyEstimator`. -/
theorem naiveEntropyEstimator_def {ι : Type*} [Fintype ι] (N : ℕ) (n : ι → ℕ) :
    naiveEntropyEstimator N n =
      Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * Real.log (n i : ℝ) := (rfl)

/-- Grassberger's sequence $G_n = \psi(n) + (-1)^n \int_0^1 \frac{x^{n-1}}{x+1}\,dx$ for
$n \ge 1$, extended by $G_0 = 0$ (Eq. (17)). -/
def grassbergerSeq (n : ℕ) : ℝ :=
  if n = 0 then 0
  else Real.digamma (n : ℝ) + (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, x ^ (n - 1) / (x + 1)

/-- Defining formula for `grassbergerSeq`. -/
theorem grassbergerSeq_def (n : ℕ) :
    grassbergerSeq n =
      if n = 0 then 0
      else Real.digamma (n : ℝ) + (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, x ^ (n - 1) / (x + 1) :=
  (rfl)

@[simp]
theorem grassbergerSeq_zero : grassbergerSeq 0 = 0 := by
  simp [grassbergerSeq_def]

@[simp]
theorem grassbergerSeq_succ (n : ℕ) :
    grassbergerSeq (n + 1) =
      Real.digamma ((n + 1 : ℕ) : ℝ) +
        (-1 : ℝ) ^ (n + 1) * ∫ x in (0 : ℝ)..1, x ^ n / (x + 1) := by
  simp [grassbergerSeq_def]

/-- Schürmann integral residual $g_n(a) = (-1)^n \int_0^a \frac{x^{n-1}}{x+1}\,dx$ for $n \ge 1$,
extended by $g_0(a) = 0$ (Eqs. (19), (30)). -/
def schuermannResidual (a : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..a, x ^ (n - 1) / (x + 1)

/-- Defining formula for `schuermannResidual`. -/
theorem schuermannResidual_def (a : ℝ) (n : ℕ) :
    schuermannResidual a n =
      if n = 0 then 0
      else (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..a, x ^ (n - 1) / (x + 1) := (rfl)

@[simp]
theorem schuermannResidual_zero (a : ℝ) : schuermannResidual a 0 = 0 := by
  simp [schuermannResidual_def]

@[simp]
theorem schuermannResidual_succ (a : ℝ) (n : ℕ) :
    schuermannResidual a (n + 1) =
      (-1 : ℝ) ^ (n + 1) * ∫ x in (0 : ℝ)..a, x ^ n / (x + 1) := by
  simp [schuermannResidual_def]

/-- Schürmann one-parameter sequence $G_n(a) = \psi(n) + g_n(a)$ for $n \ge 1$, extended by
$G_0(a) = 0$ (Eq. (19)). -/
def schuermannSeq (a : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else Real.digamma (n : ℝ) + schuermannResidual a n

/-- Defining formula for `schuermannSeq`. -/
theorem schuermannSeq_def (a : ℝ) (n : ℕ) :
    schuermannSeq a n =
      if n = 0 then 0
      else Real.digamma (n : ℝ) + schuermannResidual a n := (rfl)

@[simp]
theorem schuermannSeq_zero (a : ℝ) : schuermannSeq a 0 = 0 := by
  simp [schuermannSeq_def]

@[simp]
theorem schuermannSeq_succ (a : ℝ) (n : ℕ) :
    schuermannSeq a (n + 1) = Real.digamma ((n + 1 : ℕ) : ℝ) + schuermannResidual a (n + 1) := by
  simp [schuermannSeq_def]

/-- Grassberger's 2003 entropy estimator $\hat{H}_G = \ln N - \frac{1}{N} \sum_i n_i G_{n_i}$
(Eq. (18)). -/
def grassbergerGEstimator {ι : Type*} [Fintype ι] (N : ℕ) (n : ι → ℕ) : ℝ :=
  grassbergerEstimator N grassbergerSeq n

/-- Defining formula for `grassbergerGEstimator`. -/
theorem grassbergerGEstimator_def {ι : Type*} [Fintype ι] (N : ℕ) (n : ι → ℕ) :
    grassbergerGEstimator N n =
      Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * grassbergerSeq (n i) := (rfl)

/-- Poisson-asymptotic Schürmann estimator $\hat{H}_{\mathrm{Schuermann}} = \ln N -
\frac{1}{N} \sum_i n_i G_{n_i}(a_i)$ (Eq. (22)). -/
def schuermannPoissonEstimator {ι : Type*} [Fintype ι] (N : ℕ) (a : ι → ℝ) (n : ι → ℕ) : ℝ :=
  generalizedBoxEstimator N (fun i ↦ schuermannSeq (a i)) n

/-- Defining formula for `schuermannPoissonEstimator`. -/
theorem schuermannPoissonEstimator_def {ι : Type*} [Fintype ι]
    (N : ℕ) (a : ι → ℝ) (n : ι → ℕ) :
    schuermannPoissonEstimator N a n =
      Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * schuermannSeq (a i) (n i) := (rfl)

/-- Binomial-exact generalized Schürmann entropy estimator $\hat{H}_{\mathrm{opt}} = \psi(N) -
\frac{1}{N} \sum_i n_i G_{n_i}(a_i)$ (Eq. (27)). -/
def generalizedSchuermannEstimator {ι : Type*} [Fintype ι]
    (N : ℕ) (a : ι → ℝ) (n : ι → ℕ) : ℝ :=
  Real.digamma (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * schuermannSeq (a i) (n i)

/-- Defining formula for `generalizedSchuermannEstimator`. -/
theorem generalizedSchuermannEstimator_def {ι : Type*} [Fintype ι]
    (N : ℕ) (a : ι → ℝ) (n : ι → ℕ) :
    generalizedSchuermannEstimator N a n =
      Real.digamma (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * schuermannSeq (a i) (n i) :=
  (rfl)

/-- Bias-optimal Schürmann parameter $a_i^*(p) = (1 - p_i) / p_i$ (Eq. (28)). -/
def optimalSchuermannParam {ι : Type*} (p : StdSimplex NNReal ι) (i : ι) : ℝ :=
  (1 - (p.weights i : ℝ)) / (p.weights i : ℝ)

/-- Defining formula for `optimalSchuermannParam`. -/
theorem optimalSchuermannParam_def {ι : Type*} (p : StdSimplex NNReal ι) (i : ι) :
    optimalSchuermannParam p i = (1 - (p.weights i : ℝ)) / (p.weights i : ℝ) := (rfl)

/-- Expectation of a sample statistic under the multinomial distribution
`multinomialMeasure N p`. -/
def multinomialExpectation {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (F : (ι → ℕ) → ℝ) : ℝ :=
  ∫ k, F k ∂TauCeti.Probability.multinomialMeasure N p

/-- Defining formula for `multinomialExpectation`. -/
theorem multinomialExpectation_def {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (F : (ι → ℕ) → ℝ) :
    multinomialExpectation N p F = ∫ k, F k ∂TauCeti.Probability.multinomialMeasure N p := (rfl)

/-- Bias $\Delta[\hat{H}] = \mathbb{E}[\hat{H}] - H(p)$ of an entropy estimator under
multinomial sampling (Eq. (4)). -/
def multinomialBias {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (Est : (ι → ℕ) → ℝ) : ℝ :=
  multinomialExpectation N p Est - shannonEntropyBoxes p

/-- Defining formula for `multinomialBias`. -/
theorem multinomialBias_def {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (Est : (ι → ℕ) → ℝ) :
    multinomialBias N p Est = multinomialExpectation N p Est - shannonEntropyBoxes p := (rfl)

/-- Variance $\mathrm{Var}[\hat{H}]$ of a sample statistic under multinomial sampling. -/
def multinomialVariance {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (F : (ι → ℕ) → ℝ) : ℝ :=
  ProbabilityTheory.variance F (TauCeti.Probability.multinomialMeasure N p)

/-- Defining formula for `multinomialVariance`. -/
theorem multinomialVariance_def {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (F : (ι → ℕ) → ℝ) :
    multinomialVariance N p F =
      ProbabilityTheory.variance F (TauCeti.Probability.multinomialMeasure N p) := (rfl)

end Papers.arxiv_2111_11175
