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

public import Papers.arxiv_2107_06330.Defs
public import PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Bayesian Framework for Multi-Variance Replica Exchange SGMCMC

Formalization under standard Lean axioms of the preliminary properties of replica exchange
Langevin diffusion (reLD), SGLD mini-batch energy unbiasedness, single-variance reSGLD swap-rate
unbiasedness, and the Bayesian Gaussian-likelihood energy representation from Lin–Wang–Zhang
(`arXiv:2107.06330`).

## Main declarations

* `Papers.«arxiv-2107.06330».langevinFokkerPlanck_gibbsDensity_eq_zero`,
  `Papers.«arxiv-2107.06330».twoChainFokkerPlanck`,
  `Papers.«arxiv-2107.06330».twoChainFokkerPlanck_reLDInvariantDensity_eq_zero`,
  `Papers.«arxiv-2107.06330».reLDInvariantDensity_mul_swapRate`,
  `Papers.«arxiv-2107.06330».swapRate_mul_symm`,
  `Papers.«arxiv-2107.06330».reLDInvariantDensity_mul_clippedSwapRate_comm`,
  `Papers.«arxiv-2107.06330».reLDInvariantDensity_swap_asymm`:
  single-chain and two-chain Fokker–Planck stationarity, Metropolis detailed balance, and
  unclipped swap asymmetry for reLD.
* `Papers.«arxiv-2107.06330».sgldStep_zero_temp`,
  `Papers.«arxiv-2107.06330».miniBatchEnergy_eq_bayesianEnergy_of_full`,
  `Papers.«arxiv-2107.06330».avg_miniBatchEnergy_eq_bayesianEnergy`,
  `Papers.«arxiv-2107.06330».literalMiniBatchEnergy`,
  `Papers.«arxiv-2107.06330».literalMiniBatchEnergy_biased_counterexample`:
  zero-temperature SGLD reduction to gradient descent, mini-batch unbiasedness, and
  counterexample to the literal upper summation index in eq. (6).
* `Papers.«arxiv-2107.06330».integrable_reSGLDSwapEst`,
  `Papers.«arxiv-2107.06330».integral_reSGLDSwapEst_eq_swapRate`,
  `Papers.«arxiv-2107.06330».integral_uncorrected_swapEst_ne_swapRate`:
  exact unbiasedness of the bias-corrected single-variance reSGLD swap estimator and failure of
  unbiasedness without the variance correction.
* `Papers.«arxiv-2107.06330».neg_log_bayesPosteriorUnnorm_gaussian`:
  negative log unnormalized posterior under a Gaussian forward-model likelihood.

## Source correspondence

* `main26.tex`:
  Section 2 (`\label{sec:prelim}`, lines 138–236) and
  Section 3 (`\label{sec:bayes}`, lines 237–263).

## Formalization notes

* Eq. (6) (`main26.tex:209`) sums over `i = 1, ..., N` rather than `i = 1, ..., n` for an
  `n`-element mini-batch `{s_i}_{i=1}^n`. `avg_miniBatchEnergy_eq_bayesianEnergy` establishes
  unbiasedness for the repaired `n`-term sum `miniBatchEnergy`, while
  `literalMiniBatchEnergy_biased_counterexample` proves that the literal `N`-term sum is biased
  when `N = 2` and `n = 1`.
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal InnerProductSpace RealInnerProductSpace

section ReplicaExchangeLangevin

/-- Stationary Fokker–Planck equation for the single-chain Gibbs density
`gibbsDensity U τ` at diffusivity `2 * τ`. -/
theorem langevinFokkerPlanck_gibbsDensity_eq_zero {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (hU : ContDiff ℝ 2 U) (hτ : τ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck U (2 * τ) (gibbsDensity U τ) x = 0 := by
  have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
  have hdens : gibbsDensity U τ = fun y ↦ (1 : ℝ) * Real.exp (-2 * U y / (2 * τ)) := by
    ext y
    rw [gibbsDensity_def, one_mul]
    congr 1
    field_simp
  rw [hdens]
  exact langevinFokkerPlanck_gibbs_eq_zero h2τ hU 1 x

/-- Anisotropic two-chain Fokker–Planck operator acting on a joint density `p` at temperatures
`τ₁` and `τ₂`. -/
def twoChainFokkerPlanck {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ₁ τ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  langevinFokkerPlanck U (2 * τ₁) (fun x ↦ p x β₂) β₁ +
    langevinFokkerPlanck U (2 * τ₂) (fun y ↦ p β₁ y) β₂

/-- Definitional unfolding of `twoChainFokkerPlanck`. -/
theorem twoChainFokkerPlanck_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ₁ τ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    twoChainFokkerPlanck U τ₁ τ₂ p = fun β₁ β₂ ↦
      langevinFokkerPlanck U (2 * τ₁) (fun x ↦ p x β₂) β₁ +
        langevinFokkerPlanck U (2 * τ₂) (fun y ↦ p β₁ y) β₂ := by rfl

/-- Pointwise evaluation of `twoChainFokkerPlanck`. -/
@[simp]
theorem twoChainFokkerPlanck_apply {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ₁ τ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    twoChainFokkerPlanck U τ₁ τ₂ p β₁ β₂ =
      langevinFokkerPlanck U (2 * τ₁) (fun x ↦ p x β₂) β₁ +
        langevinFokkerPlanck U (2 * τ₂) (fun y ↦ p β₁ y) β₂ := by rfl

/-- The joint unnormalized Gibbs density `reLDInvariantDensity U τ₁ τ₂` is annihilated by the
anisotropic two-chain Fokker–Planck operator. -/
theorem twoChainFokkerPlanck_reLDInvariantDensity_eq_zero {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ : ℝ}
    (hU : ContDiff ℝ 2 U) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    twoChainFokkerPlanck U τ₁ τ₂ (reLDInvariantDensity U τ₁ τ₂) β₁ β₂ = 0 := by
  have h1 : (fun x ↦ reLDInvariantDensity U τ₁ τ₂ x β₂) =
      fun x ↦ gibbsDensity U τ₂ β₂ * gibbsDensity U τ₁ x := by
    ext x
    rw [reLDInvariantDensity_eq_mul, mul_comm]
  have h2 : (fun y ↦ reLDInvariantDensity U τ₁ τ₂ β₁ y) =
      fun y ↦ gibbsDensity U τ₁ β₁ * gibbsDensity U τ₂ y := by
    ext y
    exact reLDInvariantDensity_eq_mul U τ₁ τ₂ β₁ y
  rw [twoChainFokkerPlanck_apply, h1, h2, langevinFokkerPlanck_const_mul,
    langevinFokkerPlanck_const_mul, langevinFokkerPlanck_gibbsDensity_eq_zero hU hτ₁ β₁,
    langevinFokkerPlanck_gibbsDensity_eq_zero hU hτ₂ β₂, mul_zero, mul_zero, add_zero]

/-- Multiplicative balance identity relating the joint Gibbs density and the exact swap rate:
`π(β₁, β₂) * S(β₁, β₂) = π(β₂, β₁)`. -/
theorem reLDInvariantDensity_mul_swapRate {E : Type*} (U : E → ℝ) {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (β₁ β₂ : E) :
    reLDInvariantDensity U τ₁ τ₂ β₁ β₂ * swapRate U τ₁ τ₂ β₁ β₂ =
      reLDInvariantDensity U τ₁ τ₂ β₂ β₁ := by
  rw [reLDInvariantDensity_def, swapRate_def, tempGap_def, reLDInvariantDensity_def,
    ← Real.exp_add]
  congr 1
  field_simp [hτ₁, hτ₂]
  ring

/-- Reciprocal symmetry of the exact swap rate: `S(β₁, β₂) * S(β₂, β₁) = 1`. -/
theorem swapRate_mul_symm {E : Type*} (U : E → ℝ) (τ₁ τ₂ : ℝ) (β₁ β₂ : E) :
    swapRate U τ₁ τ₂ β₁ β₂ * swapRate U τ₁ τ₂ β₂ β₁ = 1 := by
  rw [swapRate_def, swapRate_def, ← Real.exp_add]
  have hexp : tempGap τ₁ τ₂ * (U β₁ - U β₂) + tempGap τ₁ τ₂ * (U β₂ - U β₁) = 0 := by ring
  rw [hexp, Real.exp_zero]

/-- Exact Metropolis detailed balance for the clipped swap rate `clippedSwapRate`. -/
theorem reLDInvariantDensity_mul_clippedSwapRate_comm {E : Type*} (U : E → ℝ) {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (β₁ β₂ : E) :
    reLDInvariantDensity U τ₁ τ₂ β₁ β₂ * clippedSwapRate U τ₁ τ₂ β₁ β₂ =
      reLDInvariantDensity U τ₁ τ₂ β₂ β₁ * clippedSwapRate U τ₁ τ₂ β₂ β₁ := by
  have hπ₁ : 0 ≤ reLDInvariantDensity U τ₁ τ₂ β₁ β₂ := by
    rw [reLDInvariantDensity_def]
    positivity
  have hπ₂ : 0 ≤ reLDInvariantDensity U τ₁ τ₂ β₂ β₁ := by
    rw [reLDInvariantDensity_def]
    positivity
  rw [clippedSwapRate_def, clippedSwapRate_def, mul_min_of_nonneg _ _ hπ₁,
    mul_min_of_nonneg _ _ hπ₂, mul_one, mul_one,
    reLDInvariantDensity_mul_swapRate U hτ₁ hτ₂ β₁ β₂,
    reLDInvariantDensity_mul_swapRate U hτ₁ hτ₂ β₂ β₁, min_comm]

/-- Failure of naive unclipped detailed balance when `0 < τ₁ < τ₂` and `U β₁ ≠ U β₂`. -/
theorem reLDInvariantDensity_swap_asymm {E : Type*} {U : E → ℝ} {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (h₁₂ : τ₁ < τ₂) {β₁ β₂ : E} (hU : U β₁ ≠ U β₂) :
    reLDInvariantDensity U τ₁ τ₂ β₁ β₂ * swapRate U τ₁ τ₂ β₁ β₂ ≠
      reLDInvariantDensity U τ₁ τ₂ β₂ β₁ * swapRate U τ₁ τ₂ β₂ β₁ := by
  intro heq
  have hτ₁_ne : τ₁ ≠ 0 := hτ₁.ne'
  have hτ₂_ne : τ₂ ≠ 0 := (hτ₁.trans h₁₂).ne'
  rw [reLDInvariantDensity_mul_swapRate U hτ₁_ne hτ₂_ne β₁ β₂,
    reLDInvariantDensity_mul_swapRate U hτ₁_ne hτ₂_ne β₂ β₁,
    reLDInvariantDensity_def, reLDInvariantDensity_def] at heq
  have hexp := Real.exp_injective heq
  have hgap : tempGap τ₁ τ₂ * (U β₁ - U β₂) = 0 := by
    rw [tempGap_def]
    have hdiff : (-U β₂ / τ₁ - U β₁ / τ₂) - (-U β₁ / τ₁ - U β₂ / τ₂) = 0 := sub_eq_zero.mpr hexp
    linarith [show (1 / τ₁ - 1 / τ₂) * (U β₁ - U β₂) =
      (-U β₂ / τ₁ - U β₁ / τ₂) - (-U β₁ / τ₁ - U β₂ / τ₂) by ring]
  have hgap_pos : 0 < tempGap τ₁ τ₂ := tempGap_pos hτ₁ h₁₂
  rcases mul_eq_zero.mp hgap with h0 | h0
  · exact hgap_pos.ne' h0
  · exact hU (sub_eq_zero.mp h0)

end ReplicaExchangeLangevin

section SGLDAndMiniBatch

/-- At zero temperature `τ = 0`, one SGLD step reduces to deterministic gradient descent. -/
theorem sgldStep_zero_temp {d : ℕ} (η : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε b : EuclideanSpace ℝ (Fin d)) :
    sgldStep η 0 (gradient U b) ε b = b - η • gradient U b := by
  rw [sgldStep_def]
  simp

/-- Full-batch specialization (`n = N`, `s = id`) of `miniBatchEnergy` recovers
`bayesianEnergy`. -/
theorem miniBatchEnergy_eq_bayesianEnergy_of_full {E : Type*} {N : ℕ} (hN : 0 < N)
    (prior : E → ℝ) (lik : Fin N → E → ℝ) (β : E) :
    miniBatchEnergy N N prior lik β = bayesianEnergy prior lik β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [miniBatchEnergy_def, bayesianEnergy_def, div_self hN0, one_mul]

private def evalSplitEquiv (N n : ℕ) (j : Fin n) :
    (Fin n → Fin N) ≃ Fin N × ({k : Fin n // k ≠ j} → Fin N) where
  toFun s := (s j, fun k ↦ s k.1)
  invFun p k := if hk : k = j then p.1 else p.2 ⟨k, hk⟩
  left_inv s := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  right_inv p := by
    ext1
    · simp
    · ext ⟨k, hk⟩
      simp [hk]

private lemma card_subtype_ne_fin (n : ℕ) (j : Fin n) :
    Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
  classical
  change Fintype.card {k : Fin n // ¬k = j} = n - 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

private lemma sum_eval_fin_fun (N n : ℕ) (j : Fin n) (f : Fin N → ℝ) :
    ∑ s : Fin n → Fin N, f (s j) = (N : ℝ) ^ (n - 1) * ∑ i : Fin N, f i := by
  have heq : ∑ s : Fin n → Fin N, f (s j) =
      ∑ p : Fin N × ({k : Fin n // k ≠ j} → Fin N), f p.1 := by
    refine Fintype.sum_equiv (evalSplitEquiv N n j) _ _ fun s ↦ rfl
  rw [heq, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    card_subtype_ne_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [← Finset.mul_sum]

/-- Uniform average of `miniBatchEnergy` over all `N ^ n` mini-batch indexings `s : Fin n → Fin N`
equals the full-data `bayesianEnergy`. -/
theorem avg_miniBatchEnergy_eq_bayesianEnergy {E : Type*} {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (prior : E → ℝ) (lik : Fin N → E → ℝ) (β : E) :
    ((N : ℝ) ^ n)⁻¹ *
        ∑ s : Fin n → Fin N, miniBatchEnergy N n prior (fun j ↦ lik (s j)) β =
      bayesianEnergy prior lik β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hNn0 : (N : ℝ) ^ n ≠ 0 := pow_ne_zero n hN0
  have hNpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  simp_rw [miniBatchEnergy_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∑ j : Fin n, ∑ s : Fin n → Fin N, Real.log (lik (s j) β) =
      (n : ℝ) * ((N : ℝ) ^ (n - 1) * ∑ i : Fin N, Real.log (lik i β)) := by
    have hterm : ∀ j : Fin n, ∑ s : Fin n → Fin N, Real.log (lik (s j) β) =
        (N : ℝ) ^ (n - 1) * ∑ i : Fin N, Real.log (lik i β) :=
      fun j ↦ sum_eval_fin_fun N n j (fun i ↦ Real.log (lik i β))
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, bayesianEnergy_def, mul_sub, inv_mul_cancel_left₀ hNn0]
  congr 1
  rw [hNpow]
  have hNpred0 : (N : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hN0
  field_simp [hN0, hn0, hNpred0]

/-- Literal mini-batch energy expression summing over `Fin N` rather than `Fin n`. -/
def literalMiniBatchEnergy {E : Type*} (N n : ℕ) (prior : E → ℝ)
    (lik : Fin N → E → ℝ) (β : E) : ℝ :=
  -Real.log (prior β) - ((N : ℝ) / (n : ℝ)) * ∑ i : Fin N, Real.log (lik i β)

/-- Definitional unfolding of `literalMiniBatchEnergy`. -/
theorem literalMiniBatchEnergy_def {E : Type*} (N n : ℕ) (prior : E → ℝ)
    (lik : Fin N → E → ℝ) (β : E) :
    literalMiniBatchEnergy N n prior lik β =
      -Real.log (prior β) - ((N : ℝ) / (n : ℝ)) * ∑ i : Fin N, Real.log (lik i β) := by rfl

/-- Counterexample showing that `literalMiniBatchEnergy` is biased when `N = 2` and `n = 1`:
its average over index tuples is `4`, whereas `bayesianEnergy` is `2`. -/
theorem literalMiniBatchEnergy_biased_counterexample :
    let prior : Unit → ℝ := fun _ ↦ 1
    let lik : Fin 2 → Unit → ℝ := fun _ _ ↦ Real.exp (-1)
    ((2 : ℝ) ^ 2)⁻¹ *
        ∑ s : Fin 2 → Fin 2, literalMiniBatchEnergy 2 1 prior (fun j ↦ lik (s j)) () = 4 ∧
      bayesianEnergy prior lik () = 2 ∧
      ((2 : ℝ) ^ 2)⁻¹ *
          ∑ s : Fin 2 → Fin 2, literalMiniBatchEnergy 2 1 prior (fun j ↦ lik (s j)) () ≠
        bayesianEnergy prior lik () := by
  intro prior lik
  have hlit : ∀ s : Fin 2 → Fin 2,
      literalMiniBatchEnergy 2 1 prior (fun j ↦ lik (s j)) () = 4 := by
    intro s
    rw [literalMiniBatchEnergy_def]
    simp [prior, lik, Real.log_one, Real.log_exp]
    norm_num
  have havg : ((2 : ℝ) ^ 2)⁻¹ *
      ∑ s : Fin 2 → Fin 2, literalMiniBatchEnergy 2 1 prior (fun j ↦ lik (s j)) () = 4 := by
    simp_rw [hlit, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hbay : bayesianEnergy prior lik () = 2 := by
    rw [bayesianEnergy_def]
    simp [prior, lik, Real.log_one, Real.log_exp]
  refine ⟨havg, hbay, ?_⟩
  rw [havg, hbay]
  norm_num

end SGLDAndMiniBatch

section ClassicalReSGLDSwap

private lemma hasLaw_sub_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {uHat₁ uHat₂ : Ω → ℝ} {u₁ u₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hind : IndepFun uHat₁ uHat₂ P)
    (hu₁ : HasLaw uHat₁ (gaussianReal u₁ v₁) P)
    (hu₂ : HasLaw uHat₂ (gaussianReal u₂ v₂) P) :
    HasLaw (fun ω ↦ uHat₁ ω - uHat₂ ω) (gaussianReal (u₁ - u₂) (v₁ + v₂)) P where
  aemeasurable := hu₁.aemeasurable.sub hu₂.aemeasurable
  map_eq := by
    have heq : (fun ω ↦ uHat₁ ω - uHat₂ ω) = uHat₁ + (-uHat₂) := by
      ext ω
      simp [sub_eq_add_neg]
    rw [heq, gaussianReal_add_gaussianReal_of_indepFun hind.neg_right hu₁
      (gaussianReal_neg hu₂), ← sub_eq_add_neg]

/-- Integrability of the bias-corrected single-variance reSGLD swap estimator under independent
Gaussian energy noise. -/
theorem integrable_reSGLDSwapEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {uHat₁ uHat₂ : Ω → ℝ} {u₁ u₂ σ : ℝ} (τ₁ τ₂ : ℝ)
    (hind : IndepFun uHat₁ uHat₂ P)
    (hu₁ : HasLaw uHat₁ (gaussianReal u₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hu₂ : HasLaw uHat₂ (gaussianReal u₂ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ reSGLDSwapEst τ₁ τ₂ σ (uHat₁ ω) (uHat₂ ω)) P := by
  have hD := hasLaw_sub_gaussianReal hind hu₁ hu₂
  have hfac : (fun ω ↦ reSGLDSwapEst τ₁ τ₂ σ (uHat₁ ω) (uHat₂ ω)) =
      fun ω ↦ Real.exp (-(tempGap τ₁ τ₂) ^ 2 * σ ^ 2) *
        Real.exp (tempGap τ₁ τ₂ * (uHat₁ ω - uHat₂ ω)) := by
    ext ω
    rw [reSGLDSwapEst_def, ← Real.exp_add]
    congr 1
    ring
  rw [hfac]
  exact (hD.integrable_fun_comp (integrable_exp_mul_gaussianReal (tempGap τ₁ τ₂))).const_mul _

/-- Exact unbiasedness of the bias-corrected single-variance reSGLD swap estimator:
`𝔼[reSGLDSwapEst τ₁ τ₂ σ (uHat₁) (uHat₂)] = exp(tempGap τ₁ τ₂ * (u₁ - u₂))`. -/
theorem integral_reSGLDSwapEst_eq_swapRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {uHat₁ uHat₂ : Ω → ℝ} {u₁ u₂ σ : ℝ} (τ₁ τ₂ : ℝ)
    (hind : IndepFun uHat₁ uHat₂ P)
    (hu₁ : HasLaw uHat₁ (gaussianReal u₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hu₂ : HasLaw uHat₂ (gaussianReal u₂ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, reSGLDSwapEst τ₁ τ₂ σ (uHat₁ ω) (uHat₂ ω) ∂P =
      Real.exp (tempGap τ₁ τ₂ * (u₁ - u₂)) := by
  have hD := hasLaw_sub_gaussianReal hind hu₁ hu₂
  have hfac : (fun ω ↦ reSGLDSwapEst τ₁ τ₂ σ (uHat₁ ω) (uHat₂ ω)) =
      fun ω ↦ Real.exp (-(tempGap τ₁ τ₂) ^ 2 * σ ^ 2) *
        Real.exp (tempGap τ₁ τ₂ * (uHat₁ ω - uHat₂ ω)) := by
    ext ω
    rw [reSGLDSwapEst_def, ← Real.exp_add]
    congr 1
    ring
  rw [hfac, integral_const_mul]
  change Real.exp (-(tempGap τ₁ τ₂) ^ 2 * σ ^ 2) *
      mgf (fun ω ↦ uHat₁ ω - uHat₂ ω) P (tempGap τ₁ τ₂) =
    Real.exp (tempGap τ₁ τ₂ * (u₁ - u₂))
  rw [mgf_gaussianReal hD, ← Real.exp_add]
  congr 1
  have hcast :
      ((⟨σ ^ 2, sq_nonneg σ⟩ + ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = 2 * σ ^ 2 := by
    change σ ^ 2 + σ ^ 2 = 2 * σ ^ 2
    ring
  rw [hcast]
  ring

/-- Without the `- tempGap τ₁ τ₂ * σ ^ 2` bias correction, the naive plug-in swap estimator is
biased whenever `tempGap τ₁ τ₂ ≠ 0` and `σ ≠ 0`. -/
theorem integral_uncorrected_swapEst_ne_swapRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {uHat₁ uHat₂ : Ω → ℝ} {u₁ u₂ σ τ₁ τ₂ : ℝ}
    (hind : IndepFun uHat₁ uHat₂ P)
    (hu₁ : HasLaw uHat₁ (gaussianReal u₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hu₂ : HasLaw uHat₂ (gaussianReal u₂ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hτ : tempGap τ₁ τ₂ ≠ 0) (hσ : σ ≠ 0) :
    ∫ ω, Real.exp (tempGap τ₁ τ₂ * (uHat₁ ω - uHat₂ ω)) ∂P ≠
      Real.exp (tempGap τ₁ τ₂ * (u₁ - u₂)) := by
  have hD := hasLaw_sub_gaussianReal hind hu₁ hu₂
  change mgf (fun ω ↦ uHat₁ ω - uHat₂ ω) P (tempGap τ₁ τ₂) ≠ _
  rw [mgf_gaussianReal hD]
  intro heq
  have hexp := Real.exp_injective heq
  have hcast :
      ((⟨σ ^ 2, sq_nonneg σ⟩ + ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = 2 * σ ^ 2 := by
    change σ ^ 2 + σ ^ 2 = 2 * σ ^ 2
    ring
  rw [hcast] at hexp
  have hsq : (tempGap τ₁ τ₂) ^ 2 * σ ^ 2 = 0 := by
    calc (tempGap τ₁ τ₂) ^ 2 * σ ^ 2
        = ((u₁ - u₂) * tempGap τ₁ τ₂ + 2 * σ ^ 2 * (tempGap τ₁ τ₂) ^ 2 / 2) -
            tempGap τ₁ τ₂ * (u₁ - u₂) := by ring
      _ = 0 := sub_eq_zero.mpr hexp
  have hpos : 0 < (tempGap τ₁ τ₂) ^ 2 * σ ^ 2 := by positivity
  exact hpos.ne' hsq

end ClassicalReSGLDSwap

section BayesianInverseEnergy

/-- Negative logarithm of the unnormalized Bayesian posterior under a Gaussian forward-model
likelihood equals the negative log prior plus the scaled squared data misfit. -/
theorem neg_log_bayesPosteriorUnnorm_gaussian {E : Type*} {m : ℕ}
    (prior : E → ℝ) (F : E → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (σ : ℝ) {k : E} (hprior : 0 < prior k) :
    -Real.log (bayesPosteriorUnnorm prior (fun x ↦ gaussianLikelihood y (F x) σ) k) =
      -Real.log (prior k) + ‖y - F k‖ ^ 2 / σ ^ 2 := by
  rw [bayesPosteriorUnnorm_def, gaussianLikelihood_def,
    Real.log_mul (Real.exp_pos _).ne' hprior.ne', Real.log_exp]
  ring

end BayesianInverseEnergy

end

end

end Papers.arxiv_2107_06330
