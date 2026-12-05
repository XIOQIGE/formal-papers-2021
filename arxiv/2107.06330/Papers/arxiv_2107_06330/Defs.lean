module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Multi-Variance Replica Exchange SGMCMC

Canonical definitions, constants, discrete steps, swapping rate estimators, diffusion matrices,
and smoothness/dissipativity predicates for Lin–Wang–Zhang (`arXiv:2107.06330`).

## Main declarations

* `Papers.arxiv_2107_06330.tempGap`, `Papers.arxiv_2107_06330.swapRate`,
  `Papers.arxiv_2107_06330.clippedSwapRate`, `Papers.arxiv_2107_06330.gibbsDensity`,
  `Papers.arxiv_2107_06330.reLDInvariantDensity`.
* `Papers.arxiv_2107_06330.sgldStep`, `Papers.arxiv_2107_06330.reSGLDSwapEst`.
* `Papers.arxiv_2107_06330.bayesianEnergy`, `Papers.arxiv_2107_06330.miniBatchEnergy`,
  `Papers.arxiv_2107_06330.gaussianLikelihood`,
  `Papers.arxiv_2107_06330.bayesPosteriorUnnorm`.
* `Papers.arxiv_2107_06330.literalMultiVarSwapEst`,
  `Papers.arxiv_2107_06330.multiVarSwapEst`,
  `Papers.arxiv_2107_06330.multiVarSwapProcess`.
* `Papers.arxiv_2107_06330.twoChainDiffMatrix`,
  `Papers.arxiv_2107_06330.IsAlphaSmooth`,
  `Papers.arxiv_2107_06330.IsDissipativeEnergy`.

## Source correspondence

* `main26.tex`:
  Section 2, Section 3, Section 4 (Eq. (14)), and Subsection 4.1 (Eqs. (18)–(19)).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Real
open scoped NNReal InnerProductSpace RealInnerProductSpace

section ReplicaPrelims

/-- Inverse temperature gap $\tau_\delta = \frac{1}{\tau_1} - \frac{1}{\tau_2}$ between the
low-temperature chain ($\tau_1$) and the high-temperature chain ($\tau_2$). -/
def tempGap (τ₁ τ₂ : ℝ) : ℝ := 1 / τ₁ - 1 / τ₂

/-- Definitional unfolding of `tempGap`. -/
theorem tempGap_def (τ₁ τ₂ : ℝ) : tempGap τ₁ τ₂ = 1 / τ₁ - 1 / τ₂ := by rfl

/-- Positivity of `tempGap` whenever `0 < τ₁ < τ₂`. -/
theorem tempGap_pos {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (h₁₂ : τ₁ < τ₂) : 0 < tempGap τ₁ τ₂ := by
  rw [tempGap_def, sub_pos, one_div_lt_one_div (hτ₁.trans h₁₂) hτ₁]
  exact h₁₂

/-- Exact replica-exchange swap rate
$S(\beta_1, \beta_2) = \exp(\tau_\delta (U(\beta_1) - U(\beta_2)))$. -/
def swapRate {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) : ℝ :=
  Real.exp (tempGap τ₁ τ₂ * (U β₁ - U β₂))

/-- Definitional unfolding of `swapRate`. -/
theorem swapRate_def {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    swapRate U τ₁ τ₂ β₁ β₂ = Real.exp (tempGap τ₁ τ₂ * (U β₁ - U β₂)) := by rfl

/-- Positivity of `swapRate`. -/
theorem swapRate_pos {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    0 < swapRate U τ₁ τ₂ β₁ β₂ := Real.exp_pos _

/-- Clipped Metropolis-type replica-exchange swap rate
$\min(1, \exp(\tau_\delta (U(\beta_1) - U(\beta_2)))) \in (0, 1]$. -/
def clippedSwapRate {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) : ℝ :=
  min 1 (swapRate U τ₁ τ₂ β₁ β₂)

/-- Definitional unfolding of `clippedSwapRate`. -/
theorem clippedSwapRate_def {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    clippedSwapRate U τ₁ τ₂ β₁ β₂ = min 1 (swapRate U τ₁ τ₂ β₁ β₂) := by rfl

/-- Positivity of `clippedSwapRate`. -/
theorem clippedSwapRate_pos {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    0 < clippedSwapRate U τ₁ τ₂ β₁ β₂ :=
  lt_min zero_lt_one (swapRate_pos U τ₁ τ₂ β₁ β₂)

/-- Upper bound `clippedSwapRate ≤ 1`. -/
@[simp]
theorem clippedSwapRate_le_one {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    clippedSwapRate U τ₁ τ₂ β₁ β₂ ≤ 1 := min_le_left _ _

/-- Unnormalized Gibbs density $\exp(-U(\beta) / \tau)$ of single-chain Langevin diffusion. -/
def gibbsDensity {E : Type*} (U : E → ℝ) (τ : ℝ) (β : E) : ℝ :=
  Real.exp (-U β / τ)

/-- Definitional unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def {E : Type*} (U : E → ℝ) (τ : ℝ) (β : E) :
    gibbsDensity U τ β = Real.exp (-U β / τ) := by rfl

/-- Positivity of `gibbsDensity`. -/
theorem gibbsDensity_pos {E : Type*} (U : E → ℝ) (τ : ℝ) (β : E) :
    0 < gibbsDensity U τ β := Real.exp_pos _

/-- Joint unnormalized invariant density
$\pi(\beta_1, \beta_2) = \exp(-U(\beta_1)/\tau_1 - U(\beta_2)/\tau_2)$ of two-chain reLD. -/
def reLDInvariantDensity {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) : ℝ :=
  Real.exp (-U β₁ / τ₁ - U β₂ / τ₂)

/-- Definitional unfolding of `reLDInvariantDensity`. -/
theorem reLDInvariantDensity_def {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    reLDInvariantDensity U τ₁ τ₂ β₁ β₂ = Real.exp (-U β₁ / τ₁ - U β₂ / τ₂) := by rfl

/-- Factorization of `reLDInvariantDensity` as a product of single-chain Gibbs densities. -/
theorem reLDInvariantDensity_eq_mul {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    reLDInvariantDensity U τ₁ τ₂ β₁ β₂ =
      gibbsDensity U τ₁ β₁ * gibbsDensity U τ₂ β₂ := by
  rw [reLDInvariantDensity_def, gibbsDensity_def, gibbsDensity_def, ← Real.exp_add]
  congr 1
  ring

/-- One step of stochastic gradient Langevin dynamics (SGLD) in `EuclideanSpace ℝ (Fin d)`:
$b_{k+1} = b_k - \eta \nabla \hat{U}(b_k) + \sqrt{2 \eta \tau} \varepsilon_k$. -/
def sgldStep {d : ℕ} (η τ : ℝ) (gradUhat ε b : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  b - η • gradUhat + Real.sqrt (2 * η * τ) • ε

/-- Definitional unfolding of `sgldStep`. -/
theorem sgldStep_def {d : ℕ} (η τ : ℝ) (gradUhat ε b : EuclideanSpace ℝ (Fin d)) :
    sgldStep η τ gradUhat ε b = b - η • gradUhat + Real.sqrt (2 * η * τ) • ε := by rfl

/-- Unbiased swap-rate estimator in classical single-variance reSGLD (Deng et al. 2020):
$\hat{S} = \exp(\tau_\delta (\hat{U}(b_1) - \hat{U}(b_2) - \tau_\delta \sigma^2))$. -/
def reSGLDSwapEst (τ₁ τ₂ σ uHat₁ uHat₂ : ℝ) : ℝ :=
  Real.exp (tempGap τ₁ τ₂ * (uHat₁ - uHat₂ - tempGap τ₁ τ₂ * σ ^ 2))

/-- Definitional unfolding of `reSGLDSwapEst`. -/
theorem reSGLDSwapEst_def (τ₁ τ₂ σ uHat₁ uHat₂ : ℝ) :
    reSGLDSwapEst τ₁ τ₂ σ uHat₁ uHat₂ =
      Real.exp (tempGap τ₁ τ₂ * (uHat₁ - uHat₂ - tempGap τ₁ τ₂ * σ ^ 2)) := by rfl

end ReplicaPrelims

section BayesianSetup

/-- Full-data Bayesian energy function
$U(\beta) = -\log p(\beta) - \sum_{i=1}^N \log p(d_i \mid \beta)$. -/
def bayesianEnergy {E : Type*} {N : ℕ} (prior : E → ℝ) (lik : Fin N → E → ℝ) (β : E) : ℝ :=
  -Real.log (prior β) - ∑ i : Fin N, Real.log (lik i β)

/-- Definitional unfolding of `bayesianEnergy`. -/
theorem bayesianEnergy_def {E : Type*} {N : ℕ} (prior : E → ℝ) (lik : Fin N → E → ℝ)
    (β : E) :
    bayesianEnergy prior lik β = -Real.log (prior β) - ∑ i : Fin N, Real.log (lik i β) := by rfl

/-- Mini-batch Bayesian energy estimator
$\hat{U}(\beta) = -\log p(\beta) - \frac{N}{n} \sum_{i=1}^n \log p(d_{s_i} \mid \beta)$,
repairing the upper summation index `N` to `n` in eq. (7) (`main26.tex:209`). -/
def miniBatchEnergy {E : Type*} (N n : ℕ) (prior : E → ℝ) (lik : Fin n → E → ℝ)
    (β : E) : ℝ :=
  -Real.log (prior β) - ((N : ℝ) / (n : ℝ)) * ∑ i : Fin n, Real.log (lik i β)

/-- Definitional unfolding of `miniBatchEnergy`. -/
theorem miniBatchEnergy_def {E : Type*} (N n : ℕ) (prior : E → ℝ) (lik : Fin n → E → ℝ)
    (β : E) :
    miniBatchEnergy N n prior lik β =
      -Real.log (prior β) - ((N : ℝ) / (n : ℝ)) * ∑ i : Fin n, Real.log (lik i β) := by rfl

/-- Gaussian forward-model likelihood
$P(y \mid k) \propto \exp(-\|y - \mathcal{F}(k)\|_2^2 / \sigma^2)$ (`main26.tex:250`). -/
def gaussianLikelihood {m : ℕ} (y fwd : EuclideanSpace ℝ (Fin m)) (σ : ℝ) : ℝ :=
  Real.exp (-‖y - fwd‖ ^ 2 / σ ^ 2)

/-- Definitional unfolding of `gaussianLikelihood`. -/
theorem gaussianLikelihood_def {m : ℕ} (y fwd : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    gaussianLikelihood y fwd σ = Real.exp (-‖y - fwd‖ ^ 2 / σ ^ 2) := by rfl

/-- Unnormalized Bayesian posterior $P(y \mid k) \cdot P(k)$ (`main26.tex:242`). -/
def bayesPosteriorUnnorm {E : Type*} (prior lik : E → ℝ) (k : E) : ℝ :=
  lik k * prior k

/-- Definitional unfolding of `bayesPosteriorUnnorm`. -/
theorem bayesPosteriorUnnorm_def {E : Type*} (prior lik : E → ℝ) (k : E) :
    bayesPosteriorUnnorm prior lik k = lik k * prior k := by rfl

end BayesianSetup

section MultiVarSwap

/-- Literal multi-variance swap estimator from eq. (14) (`main26.tex:294`), retaining the
`- a_2 (\hat{U}_2(\beta^1) - \hat{U}_2(\beta^2))` sign typo. -/
def literalMultiVarSwapEst (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) : ℝ :=
  Real.exp (tempGap τ₁ τ₂ * (a₁ * dU₁ - a₂ * dU₂ - (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂))

/-- Definitional unfolding of `literalMultiVarSwapEst`. -/
theorem literalMultiVarSwapEst_def (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) :
    literalMultiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ =
      Real.exp (tempGap τ₁ τ₂ *
        (a₁ * dU₁ - a₂ * dU₂ - (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂)) := by rfl

/-- Repaired multi-variance swap estimator matching the proof (`main26.tex:312-313`):
$\hat{S} = \exp(\tau_\delta (a_1 dU_1 + a_2 dU_2 - (a_1 \sigma_1 + a_2 \sigma_2)^2 \tau_\delta))$.
-/
def multiVarSwapEst (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) : ℝ :=
  Real.exp (tempGap τ₁ τ₂ * (a₁ * dU₁ + a₂ * dU₂ - (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂))

/-- Definitional unfolding of `multiVarSwapEst`. -/
theorem multiVarSwapEst_def (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) :
    multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ =
      Real.exp (tempGap τ₁ τ₂ *
        (a₁ * dU₁ + a₂ * dU₂ - (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂)) := by rfl

/-- Continuous-time stochastic exponential process $\hat{S}_t$ (`main26.tex:317-321`) driven by a
one-dimensional Brownian motion `W`:
$\hat{S}_t = \exp(\tau_\delta (dU - \tau_\delta (a_1 \sigma_1 + a_2 \sigma_2)^2 t
  + \sqrt{2}(a_1 \sigma_1 + a_2 \sigma_2) W_t))$. -/
def multiVarSwapProcess {Ω : Type*} (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  TauCeti.Probability.geometricBrownianMotion (Real.exp (tempGap τ₁ τ₂ * dU)) 0
    (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) W t ω

/-- Explicit exponential expression for `multiVarSwapProcess` matching `main26.tex:317-321`. -/
theorem multiVarSwapProcess_eq_exp {Ω : Type*} (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω =
      Real.exp (tempGap τ₁ τ₂ *
        (dU - tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) ^ 2 * (t : ℝ)
          + Real.sqrt 2 * (a₁ * σ₁ + a₂ * σ₂) * W t ω)) := by
  rw [multiVarSwapProcess, TauCeti.Probability.geometricBrownianMotion_def,
    ← Real.exp_add]
  congr 1
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    tempGap τ₁ τ₂ * dU +
        ((0 - (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2 / 2) * (t : ℝ) +
          Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) * W t ω)
      = tempGap τ₁ τ₂ * dU -
          (Real.sqrt 2) ^ 2 / 2 * (tempGap τ₁ τ₂) ^ 2 * (a₁ * σ₁ + a₂ * σ₂) ^ 2 * (t : ℝ) +
          Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) * W t ω := by ring
    _ = tempGap τ₁ τ₂ *
          (dU - tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) ^ 2 * (t : ℝ)
            + Real.sqrt 2 * (a₁ * σ₁ + a₂ * σ₂) * W t ω) := by
        rw [hsq]; ring

/-- At time `t = 1`, `multiVarSwapProcess` recovers `multiVarSwapEst` when
$dU_i = dU + \sqrt{2} \sigma_i W_1$ and $a_1 + a_2 = 1$. -/
theorem multiVarSwapProcess_one_eq_est {Ω : Type*} {τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ}
    (ha : a₁ + a₂ = 1) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W 1 ω =
      multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * W 1 ω) (dU + Real.sqrt 2 * σ₂ * W 1 ω) := by
  rw [multiVarSwapProcess_eq_exp, multiVarSwapEst_def]
  congr 1
  have h1 : dU = (a₁ + a₂) * dU := by rw [ha, one_mul]
  calc
    tempGap τ₁ τ₂ *
        (dU - tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) ^ 2 * ((1 : ℝ≥0) : ℝ)
          + Real.sqrt 2 * (a₁ * σ₁ + a₂ * σ₂) * W 1 ω)
      = tempGap τ₁ τ₂ *
          ((a₁ + a₂) * dU - tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) ^ 2
            + Real.sqrt 2 * (a₁ * σ₁ + a₂ * σ₂) * W 1 ω) := by
          rw [← h1]; simp only [NNReal.coe_one, mul_one]
    _ = tempGap τ₁ τ₂ *
          (a₁ * (dU + Real.sqrt 2 * σ₁ * W 1 ω) + a₂ * (dU + Real.sqrt 2 * σ₂ * W 1 ω) -
            (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂) := by ring

end MultiVarSwap

section SwitchingAndAssumptions

/-- Diagonal diffusion matrix $M_z$ (`main26.tex:346-353`) indexed by switching state `z : Fin 2`
and dimension `d : ℕ`: `M_0 = diag(√(2τ₁) I_d, √(2τ₂) I_d)` and
`M_1 = diag(√(2τ₂) I_d, √(2τ₁) I_d)`. -/
def twoChainDiffMatrix (d : ℕ) (τ₁ τ₂ : ℝ) (z : Fin 2) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.diagonal fun p : Fin 2 × Fin d ↦
    if p.1 = z then Real.sqrt (2 * τ₁) else Real.sqrt (2 * τ₂)

/-- Definitional unfolding of `twoChainDiffMatrix`. -/
theorem twoChainDiffMatrix_def (d : ℕ) (τ₁ τ₂ : ℝ) (z : Fin 2) :
    twoChainDiffMatrix d τ₁ τ₂ z =
      Matrix.diagonal fun p : Fin 2 × Fin d ↦
        if p.1 = z then Real.sqrt (2 * τ₁) else Real.sqrt (2 * τ₂) := by rfl

/-- Entry formula for `twoChainDiffMatrix`. -/
@[simp]
theorem twoChainDiffMatrix_apply (d : ℕ) (τ₁ τ₂ : ℝ) (z : Fin 2) (p q : Fin 2 × Fin d) :
    twoChainDiffMatrix d τ₁ τ₂ z p q =
      if p = q then (if p.1 = z then Real.sqrt (2 * τ₁) else Real.sqrt (2 * τ₂)) else 0 := by
  rw [twoChainDiffMatrix_def, Matrix.diagonal_apply]

/-- Column vector of `twoChainDiffMatrix` in `EuclideanSpace ℝ (Fin 2 × Fin d)`. -/
def twoChainDiffCol (d : ℕ) (τ₁ τ₂ : ℝ) (z : Fin 2) (j : Fin 2 × Fin d) :
    EuclideanSpace ℝ (Fin 2 × Fin d) :=
  WithLp.toLp 2 fun i ↦ twoChainDiffMatrix d τ₁ τ₂ z i j

/-- Definitional unfolding of `twoChainDiffCol`. -/
theorem twoChainDiffCol_def (d : ℕ) (τ₁ τ₂ : ℝ) (z : Fin 2) (j : Fin 2 × Fin d) :
    twoChainDiffCol d τ₁ τ₂ z j =
      WithLp.toLp 2 fun i ↦ twoChainDiffMatrix d τ₁ τ₂ z i j := by rfl

/-- Coordinate evaluation of `twoChainDiffCol`. -/
@[simp]
theorem twoChainDiffCol_apply (d : ℕ) (τ₁ τ₂ : ℝ) (z : Fin 2) (i j : Fin 2 × Fin d) :
    (twoChainDiffCol d τ₁ τ₂ z j).ofLp i =
      if i = j then (if i.1 = z then Real.sqrt (2 * τ₁) else Real.sqrt (2 * τ₂)) else 0 := by
  simp [twoChainDiffCol_def]

/-- Frobenius squared distance between the two switching diffusion matrices `M_0` and `M_1`:
$\|M_0 - M_1\|_F^2 = 2 d (\sqrt{2\tau_1} - \sqrt{2\tau_2})^2$. -/
theorem twoChainDiffMatrix_sub_norm_sq (d : ℕ) (τ₁ τ₂ : ℝ) :
    (∑ j : Fin 2 × Fin d, ‖twoChainDiffCol d τ₁ τ₂ 0 j - twoChainDiffCol d τ₁ τ₂ 1 j‖ ^ 2) =
      2 * (d : ℝ) * (Real.sqrt (2 * τ₁) - Real.sqrt (2 * τ₂)) ^ 2 := by
  have hterm (j : Fin 2 × Fin d) :
      ‖twoChainDiffCol d τ₁ τ₂ 0 j - twoChainDiffCol d τ₁ τ₂ 1 j‖ ^ 2 =
        (Real.sqrt (2 * τ₁) - Real.sqrt (2 * τ₂)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin 2 × Fin d) :
        ‖(twoChainDiffCol d τ₁ τ₂ 0 j - twoChainDiffCol d τ₁ τ₂ 1 j).ofLp i‖ ^ 2 =
          if i = j then (Real.sqrt (2 * τ₁) - Real.sqrt (2 * τ₂)) ^ 2 else 0 := by
      simp only [PiLp.sub_apply, twoChainDiffCol_apply, Real.norm_eq_abs, sq_abs]
      by_cases hij : i = j
      · subst hij
        have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0]
        · simp only [h1, Fin.isValue, one_ne_zero, ↓reduceIte]
          ring
      · simp [hij]
    simp_rw [hcoord]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- $\alpha$-smoothness assumption (`main26.tex:373`, `\label{assumption1}`):
$\alpha > 0$ and $\|\nabla U(p) - \nabla U(q)\| \le \alpha \|p - q\|$ for all
$p, q \in \mathbb{R}^d$. -/
def IsAlphaSmooth {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ p q : EuclideanSpace ℝ (Fin d), ‖gradient U p - gradient U q‖ ≤ α * ‖p - q‖

/-- Definitional unfolding of `IsAlphaSmooth`. -/
theorem isAlphaSmooth_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    IsAlphaSmooth U α =
      (0 < α ∧ ∀ p q : EuclideanSpace ℝ (Fin d),
        ‖gradient U p - gradient U q‖ ≤ α * ‖p - q‖) := by rfl

/-- $(a, b)$-dissipativity assumption (`main26.tex:377`, `\label{assumption2}`):
$a > 0$, $b \ge 0$, and $\langle p, \nabla U(p) \rangle \ge a \|p\|^2 - b$ for all
$p \in \mathbb{R}^d$. -/
def IsDissipativeEnergy {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 ≤ b ∧ ∀ p : EuclideanSpace ℝ (Fin d), a * ‖p‖ ^ 2 - b ≤ ⟪p, gradient U p⟫_ℝ

/-- Definitional unfolding of `IsDissipativeEnergy`. -/
theorem isDissipativeEnergy_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (a b : ℝ) :
    IsDissipativeEnergy U a b =
      (0 < a ∧ 0 ≤ b ∧
        ∀ p : EuclideanSpace ℝ (Fin d), a * ‖p‖ ^ 2 - b ≤ ⟪p, gradient U p⟫_ℝ) := by rfl

end SwitchingAndAssumptions

end

end

end Papers.arxiv_2107_06330
