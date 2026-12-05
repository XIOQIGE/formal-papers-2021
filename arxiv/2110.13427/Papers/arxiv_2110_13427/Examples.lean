
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. G. Nogales, "Optimal Bayesian Estimation
   of a Regression Curve, a Conditional Density and a Conditional Distribution",
   arXiv:2110.13427v1, https://arxiv.org/abs/2110.13427v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13427.Framework
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Conjugate Bayesian Examples (Section 7)

This module formalizes Section 7 (Examples, lines 395–652) of A. G. Nogales,
*Optimal Bayesian Estimation of a Regression Curve, a Conditional Density and a Conditional
Distribution* (`arXiv:2110.13427v1`), deriving closed-form posterior predictive densities,
Bayes conditional densities, Bayes conditional distributions, and Bayes regression curves
in three conjugate parametric models:

1. **Example 1 (Gamma–Gamma model, lines 397–452)**: $X_1 \mid \theta \sim G(1, \theta^{-1})$,
   $X_2 \mid (X_1 = x_1, \theta) \sim G(1, (\theta x_1)^{-1})$, and prior
   $\theta \sim G(1, \lambda^{-1})$, yielding a Lomax/shifted-Pareto posterior predictive
   conditional density, closed-form CDF $1 - (1 + x_1 t / a_n(x', x_1))^{-(2n+2)}$, and
   regression curve $a_n(x', x_1) / ((2n+1) x_1)$.
2. **Example 2 (Bernoulli–Beta sequential coin model, lines 454–510)**:
   $X_1 \mid \theta \sim \mathrm{Bi}(1, \theta)$,
   $X_2 \mid (X_1 = k_1, \theta) \sim \mathrm{Bi}(1, k_1 + (1 - 2k_1)(1 - \theta))$, and uniform
   prior $\theta \sim \mathrm{Beta}(1, 1)$ on $(0, 1)$, yielding exact Beta posterior predictive
   PMFs and Bayes conditional probabilities with denominators $2n + 3$.
3. **Example 3 (Bivariate Normal conjugate model, lines 515–652)**: $(X_1, X_2) \mid \theta$
   equicorrelated bivariate Gaussian with known $\sigma > 0$, $\rho \in (-1, 1)$ and prior
   $\theta \sim N(\mu, \tau^2)$, yielding exact Gaussian conditional distributions and linear
   shrinkage regression curves $(1 - \rho_1) m_1(x') + \rho_1 x_1$.

## Source correspondence

- `main.tex` (`arXiv:2110.13427v1`), Section 7 (`Examples`,
  lines 395–652): Example 1 (lines 397–452), Example 2 (lines 454–510), and Example 3
  (lines 515–652).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_13427

/-! ### Example 1: Gamma–Gamma Model -/

section GammaGamma

/-- Exponential prior distribution $Q = G(1, \lambda^{-1})$ (shape $1$, rate $\lambda > 0$). -/
@[expose] noncomputable def gammaPrior (rate : ℝ) : Measure ℝ := gammaMeasure 1 rate

lemma gammaPrior_def (rate : ℝ) : gammaPrior rate = gammaMeasure 1 rate := rfl

lemma isProbabilityMeasure_gammaPrior {rate : ℝ} (hrate : 0 < rate) :
    IsProbabilityMeasure (gammaPrior rate) :=
  isProbabilityMeasure_gammaMeasure zero_lt_one hrate

lemma gammaPrior_density_pos (rate : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    gammaPDFReal 1 rate θ = rate * Real.exp (-rate * θ) := by
  rw [gammaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hθ.le h]
  simp [neg_mul]

/-- Joint density
$f_\theta(x_1, x_2) = \theta^2 x_1 \exp(-\theta x_1(1 + x_2)) \mathbf{1}_{(0,\infty)^2}(x_1, x_2)$
of $(X_1, X_2)$ under $X_1 \sim G(1, \theta^{-1})$ and
$X_2 \mid X_1 = x_1 \sim G(1, (\theta x_1)^{-1})$. -/
@[expose] noncomputable def gammaJointDensity (θ x₁ x₂ : ℝ) : ℝ :=
  if 0 < x₁ ∧ 0 < x₂ then θ ^ 2 * x₁ * Real.exp (-θ * x₁ * (1 + x₂)) else 0

lemma gammaJointDensity_def (θ x₁ x₂ : ℝ) :
    gammaJointDensity θ x₁ x₂ =
      if 0 < x₁ ∧ 0 < x₂ then θ ^ 2 * x₁ * Real.exp (-θ * x₁ * (1 + x₂)) else 0 := rfl

@[simp, grind =] lemma gammaJointDensity_of_pos (θ : ℝ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    gammaJointDensity θ x₁ x₂ = θ ^ 2 * x₁ * Real.exp (-θ * x₁ * (1 + x₂)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx₁, hx₂⟩ h

@[simp, grind =] lemma gammaJointDensity_of_not_pos (θ x₁ x₂ : ℝ) (h : ¬(0 < x₁ ∧ 0 < x₂)) :
    gammaJointDensity θ x₁ x₂ = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

lemma gammaJointDensity_nonneg (θ x₁ x₂ : ℝ) : 0 ≤ gammaJointDensity θ x₁ x₂ := by
  rw [gammaJointDensity_def]
  split_ifs with h
  · obtain ⟨hx₁, _⟩ := h; positivity
  · exact le_rfl

/-- Conditional density
$f_\theta^{X_2 \mid X_1 = x_1}(x_2) =
\theta x_1 \exp(-\theta x_1 x_2) \mathbf{1}_{(0,\infty)}(x_2)$. -/
@[expose] noncomputable def gammaCondDensity (θ x₁ x₂ : ℝ) : ℝ :=
  if 0 < x₂ then θ * x₁ * Real.exp (-θ * x₁ * x₂) else 0

lemma gammaCondDensity_def (θ x₁ x₂ : ℝ) :
    gammaCondDensity θ x₁ x₂ = if 0 < x₂ then θ * x₁ * Real.exp (-θ * x₁ * x₂) else 0 := rfl

@[simp, grind =] lemma gammaCondDensity_of_pos (θ x₁ : ℝ) {x₂ : ℝ} (hx₂ : 0 < x₂) :
    gammaCondDensity θ x₁ x₂ = θ * x₁ * Real.exp (-θ * x₁ * x₂) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx₂ h

@[simp, grind =] lemma gammaCondDensity_of_not_pos (θ x₁ : ℝ) {x₂ : ℝ} (hx₂ : ¬0 < x₂) :
    gammaCondDensity θ x₁ x₂ = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp hx₂

lemma gammaJointDensity_eq_marginal_mul_cond (θ : ℝ) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    gammaJointDensity θ x₁ x₂ = (θ * Real.exp (-θ * x₁)) * gammaCondDensity θ x₁ x₂ := by
  rw [gammaJointDensity_of_pos θ hx₁ hx₂, gammaCondDensity_of_pos θ x₁ hx₂]
  have hexp : Real.exp (-θ * x₁ * (1 + x₂)) =
      Real.exp (-θ * x₁) * Real.exp (-θ * x₁ * x₂) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Sample joint density $f_{n,\theta}(x') = \prod_{i=1}^n f_\theta(x'_{i1}, x'_{i2})$. -/
@[expose] noncomputable def gammaSampleDensity (n : ℕ) (θ : ℝ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i, gammaJointDensity θ (x' i).1 (x' i).2

lemma gammaSampleDensity_def (n : ℕ) (θ : ℝ) (x' : Fin n → ℝ × ℝ) :
    gammaSampleDensity n θ x' = ∏ i, gammaJointDensity θ (x' i).1 (x' i).2 := rfl

lemma gammaSampleDensity_eq_of_pos (n : ℕ) (θ : ℝ) (x' : Fin n → ℝ × ℝ)
    (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) :
    gammaSampleDensity n θ x' =
      θ ^ (2 * n) * (∏ i, (x' i).1) * Real.exp (-θ * ∑ i, (x' i).1 * (1 + (x' i).2)) := by
  rw [gammaSampleDensity_def]
  have hterm : ∀ i : Fin n, gammaJointDensity θ (x' i).1 (x' i).2 =
      (θ ^ 2 * (x' i).1) * Real.exp (-θ * (x' i).1 * (1 + (x' i).2)) := fun i ↦
    gammaJointDensity_of_pos θ (hx' i).1 (hx' i).2
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← Real.exp_sum, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Shifted scale parameter
$a_n(x', x_1) = \lambda + x_1 + \sum_{i=1}^n x'_{i1}(1 + x'_{i2})$. -/
@[expose] def gammaShiftParam (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) : ℝ :=
  rate + x₁ + ∑ i, (x' i).1 * (1 + (x' i).2)

lemma gammaShiftParam_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    gammaShiftParam rate n x' x₁ = rate + x₁ + ∑ i, (x' i).1 * (1 + (x' i).2) := rfl

lemma gammaShiftParam_pos {rate : ℝ} (hrate : 0 < rate) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    0 < gammaShiftParam rate n x' x₁ := by
  rw [gammaShiftParam_def]
  have hsum : 0 ≤ ∑ i, (x' i).1 * (1 + (x' i).2) :=
    Finset.sum_nonneg fun i _ ↦ by obtain ⟨h1, h2⟩ := hx' i; positivity
  linarith

/-- Key Gamma integral identity:
$\int_0^\infty \theta^m e^{-a \theta}\,d\theta = \frac{m!}{a^{m+1}}$
for $m \in \mathbb{N}$ and $a > 0$. -/
lemma integral_pow_mul_exp_neg_mul_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ θ in Set.Ioi (0 : ℝ), θ ^ m * Real.exp (-a * θ) =
      (Nat.factorial m : ℝ) / a ^ (m + 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcongr : Set.EqOn (fun θ : ℝ ↦ θ ^ m * Real.exp (-a * θ))
      (fun θ : ℝ ↦ θ ^ (((m : ℝ) + 1) - 1) * Real.exp (-(a * θ))) (Set.Ioi (0 : ℝ)) := by
    intro θ _; simp [Real.rpow_natCast, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hm1 ha, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow, inv_mul_eq_div]

/-- Posterior normalization constant
$K(x') = \big[\int_0^\infty f_{n,\theta}(x')\,dQ(\theta)\big]^{-1}$. -/
@[expose] noncomputable def gammaNormConst (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  (rate + ∑ i, (x' i).1 * (1 + (x' i).2)) ^ (2 * n + 1) /
    ((Nat.factorial (2 * n) : ℝ) * rate * ∏ i, (x' i).1)

lemma gammaNormConst_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    gammaNormConst rate n x' =
      (rate + ∑ i, (x' i).1 * (1 + (x' i).2)) ^ (2 * n + 1) /
        ((Nat.factorial (2 * n) : ℝ) * rate * ∏ i, (x' i).1) := rfl

lemma gammaNormConst_pos {rate : ℝ} (hrate : 0 < rate) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) :
    0 < gammaNormConst rate n x' := by
  rw [gammaNormConst_def]
  have hsum : 0 ≤ ∑ i, (x' i).1 * (1 + (x' i).2) :=
    Finset.sum_nonneg fun i _ ↦ by obtain ⟨h1, h2⟩ := hx' i; positivity
  have hprod : 0 < ∏ i, (x' i).1 := Finset.prod_pos fun i _ ↦ (hx' i).1
  have hfac : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma gammaNormConst_mul_integral {rate : ℝ} (hrate : 0 < rate) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) :
    gammaNormConst rate n x' *
      (∫ θ in Set.Ioi (0 : ℝ), gammaSampleDensity n θ x' * gammaPDFReal 1 rate θ) = 1 := by
  set S := ∑ i, (x' i).1 * (1 + (x' i).2)
  set P := ∏ i, (x' i).1
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by obtain ⟨h1, h2⟩ := hx' i; positivity
  have ha : 0 < rate + S := by linarith
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ (hx' i).1
  have hfac : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcongr : Set.EqOn (fun θ ↦ gammaSampleDensity n θ x' * gammaPDFReal 1 rate θ)
      (fun θ ↦ (rate * P) * (θ ^ (2 * n) * Real.exp (-(rate + S) * θ))) (Set.Ioi (0 : ℝ)) := by
    intro θ (hθ : 0 < θ)
    simp only [gammaSampleDensity_eq_of_pos n θ x' hx', gammaPrior_density_pos rate hθ]
    have hexp : Real.exp (-θ * S) * Real.exp (-rate * θ) = Real.exp (-(rate + S) * θ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc θ ^ (2 * n) * P * Real.exp (-θ * S) * (rate * Real.exp (-rate * θ))
      _ = (rate * P) * (θ ^ (2 * n) * (Real.exp (-θ * S) * Real.exp (-rate * θ))) := by ring
      _ = (rate * P) * (θ ^ (2 * n) * Real.exp (-(rate + S) * θ)) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi (2 * n) ha, gammaNormConst_def]
  change (rate + S) ^ (2 * n + 1) / ((Nat.factorial (2 * n) : ℝ) * rate * P) *
      ((rate * P) * ((Nat.factorial (2 * n) : ℝ) / (rate + S) ^ (2 * n + 1))) = 1
  field_simp [ha.ne', hP.ne', hrate.ne', hfac.ne']

/-- Posterior $Q$-density $r_{n,x'}^*(\theta) = K(x') f_{n,\theta}(x')$. -/
@[expose] noncomputable def gammaPostDensity (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (θ : ℝ) : ℝ :=
  gammaNormConst rate n x' * gammaSampleDensity n θ x'

lemma gammaPostDensity_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (θ : ℝ) :
    gammaPostDensity rate n x' θ = gammaNormConst rate n x' * gammaSampleDensity n θ x' := rfl

lemma integral_gammaPostDensity_eq_one {rate : ℝ} (hrate : 0 < rate) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) :
    ∫ θ in Set.Ioi (0 : ℝ), gammaPostDensity rate n x' θ * gammaPDFReal 1 rate θ = 1 := by
  simp_rw [gammaPostDensity_def, mul_assoc]
  rw [integral_const_mul]
  exact gammaNormConst_mul_integral hrate n x' hx'

/-- Posterior predictive density $f_{n,x'}^*(x_1, x_2)$ for the Gamma–Gamma model. -/
@[expose] noncomputable def gammaPostPredDensity (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  if 0 < x₁ ∧ 0 < x₂ then
    ((Nat.factorial (2 * n + 2) : ℝ) * rate * gammaNormConst rate n x' * x₁ * ∏ i, (x' i).1) /
      (x₁ * x₂ + gammaShiftParam rate n x' x₁) ^ (2 * n + 3)
  else 0

lemma gammaPostPredDensity_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ x₂ : ℝ) :
    gammaPostPredDensity rate n x' x₁ x₂ =
      if 0 < x₁ ∧ 0 < x₂ then
        ((Nat.factorial (2 * n + 2) : ℝ) * rate * gammaNormConst rate n x' * x₁ * ∏ i, (x' i).1) /
          (x₁ * x₂ + gammaShiftParam rate n x' x₁) ^ (2 * n + 3)
      else 0 := rfl

@[simp, grind =] lemma gammaPostPredDensity_of_pos (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    gammaPostPredDensity rate n x' x₁ x₂ =
      ((Nat.factorial (2 * n + 2) : ℝ) * rate * gammaNormConst rate n x' * x₁ * ∏ i, (x' i).1) /
        (x₁ * x₂ + gammaShiftParam rate n x' x₁) ^ (2 * n + 3) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx₁, hx₂⟩ h

@[simp, grind =] lemma gammaPostPredDensity_of_not_pos (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ x₂ : ℝ) (h : ¬(0 < x₁ ∧ 0 < x₂)) :
    gammaPostPredDensity rate n x' x₁ x₂ = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

lemma gammaPostPredDensity_eq_integral {rate : ℝ} (hrate : 0 < rate) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ∫ θ in Set.Ioi (0 : ℝ),
        gammaJointDensity θ x₁ x₂ * gammaPostDensity rate n x' θ * gammaPDFReal 1 rate θ =
      gammaPostPredDensity rate n x' x₁ x₂ := by
  set S := ∑ i, (x' i).1 * (1 + (x' i).2)
  set P := ∏ i, (x' i).1
  set a := x₁ * x₂ + gammaShiftParam rate n x' x₁
  have ha : 0 < a := by
    have hshift := gammaShiftParam_pos hrate n x' hx' hx₁
    dsimp only [a]; positivity
  have hcongr : Set.EqOn
      (fun θ ↦ gammaJointDensity θ x₁ x₂ * gammaPostDensity rate n x' θ * gammaPDFReal 1 rate θ)
      (fun θ ↦ (rate * gammaNormConst rate n x' * x₁ * P) *
        (θ ^ (2 * n + 2) * Real.exp (-a * θ)))
      (Set.Ioi (0 : ℝ)) := by
    intro θ (hθ : 0 < θ)
    simp only [gammaJointDensity_of_pos θ hx₁ hx₂, gammaPostDensity_def,
      gammaSampleDensity_eq_of_pos n θ x' hx', gammaPrior_density_pos rate hθ]
    have hpow : θ ^ 2 * θ ^ (2 * n) = θ ^ (2 * n + 2) := by rw [← pow_add]; congr 1; omega
    have hexp : Real.exp (-θ * x₁ * (1 + x₂)) * Real.exp (-θ * S) * Real.exp (-rate * θ) =
        Real.exp (-a * θ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp only [a, S]; rw [gammaShiftParam_def]; ring
    calc θ ^ 2 * x₁ * Real.exp (-θ * x₁ * (1 + x₂)) *
          (gammaNormConst rate n x' * (θ ^ (2 * n) * P * Real.exp (-θ * S))) *
          (rate * Real.exp (-rate * θ))
      _ = (rate * gammaNormConst rate n x' * x₁ * P) *
            ((θ ^ 2 * θ ^ (2 * n)) *
              (Real.exp (-θ * x₁ * (1 + x₂)) * Real.exp (-θ * S) * Real.exp (-rate * θ))) := by
        ring
      _ = (rate * gammaNormConst rate n x' * x₁ * P) *
            (θ ^ (2 * n + 2) * Real.exp (-a * θ)) := by
        rw [hpow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi (2 * n + 2) ha, gammaPostPredDensity_of_pos rate n x' hx₁ hx₂]
  dsimp only [a, P]; ring

/-- First marginal $f_{n,x',1}^*(x_1) = \int_{\mathbb{R}} f_{n,x'}^*(x_1, x_2)\,dx_2$. -/
@[expose] noncomputable def gammaPostPredMarginal (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ : ℝ) : ℝ :=
  if 0 < x₁ then
    ((Nat.factorial (2 * n + 2) : ℝ) * rate * gammaNormConst rate n x' * x₁ * ∏ i, (x' i).1) /
      ((2 * n + 2 : ℝ) * x₁ * (gammaShiftParam rate n x' x₁) ^ (2 * n + 2))
  else 0

lemma gammaPostPredMarginal_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    gammaPostPredMarginal rate n x' x₁ =
      if 0 < x₁ then
        ((Nat.factorial (2 * n + 2) : ℝ) * rate * gammaNormConst rate n x' * x₁ * ∏ i, (x' i).1) /
          ((2 * n + 2 : ℝ) * x₁ * (gammaShiftParam rate n x' x₁) ^ (2 * n + 2))
      else 0 := rfl

@[simp, grind =] lemma gammaPostPredMarginal_of_pos (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    {x₁ : ℝ} (hx₁ : 0 < x₁) :
    gammaPostPredMarginal rate n x' x₁ =
      ((Nat.factorial (2 * n + 2) : ℝ) * rate * gammaNormConst rate n x' * x₁ * ∏ i, (x' i).1) /
        ((2 * n + 2 : ℝ) * x₁ * (gammaShiftParam rate n x' x₁) ^ (2 * n + 2)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx₁ h

lemma gammaPostPredMarginal_pos {rate : ℝ} (hrate : 0 < rate) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    0 < gammaPostPredMarginal rate n x' x₁ := by
  rw [gammaPostPredMarginal_of_pos rate n x' hx₁]
  have hK := gammaNormConst_pos hrate n x' hx'
  have hshift := gammaShiftParam_pos hrate n x' hx' hx₁
  have hP : 0 < ∏ i, (x' i).1 := Finset.prod_pos fun i _ ↦ (hx' i).1
  have hfac : (0 : ℝ) < (Nat.factorial (2 * n + 2) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma hasDerivAt_inv_affine_pow (k : ℕ) {B C x : ℝ} (hB : B ≠ 0) (hx : B * x + C ≠ 0) :
    HasDerivAt (fun t ↦ -(1 / (((k : ℝ) + 1) * B * (B * t + C) ^ (k + 1))))
      (1 / (B * x + C) ^ (k + 2)) x := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have haff : HasDerivAt (fun t ↦ B * t + C) B x := by
    simpa using (hasDerivAt_id x |>.const_mul B).add_const C
  have hpow : HasDerivAt (fun t ↦ (B * t + C) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (B * x + C) ^ k * B) x := by
    convert haff.pow (k + 1) using 1
    simp
  have hinv : HasDerivAt (fun t ↦ ((B * t + C) ^ (k + 1))⁻¹)
      (-(((k + 1 : ℕ) : ℝ) * (B * x + C) ^ k * B) / ((B * x + C) ^ (k + 1)) ^ 2) x :=
    hpow.inv (pow_ne_zero (k + 1) hx)
  have hdiv := hinv.neg.div_const (((k : ℝ) + 1) * B)
  have hfn : (fun t ↦ -(1 / (((k : ℝ) + 1) * B * (B * t + C) ^ (k + 1)))) =
      fun t ↦ -((B * t + C) ^ (k + 1))⁻¹ / (((k : ℝ) + 1) * B) := by
    ext t; field_simp [hk1, hB]
  rw [hfn]
  refine hdiv.congr_deriv ?_
  push_cast
  have hpow2 : (B * x + C) ^ (k + 2) = (B * x + C) ^ k * (B * x + C) ^ 2 := by rw [← pow_add]
  rw [hpow2]
  field_simp [hk1, hB, hx]
  ring

private lemma tendsto_inv_affine_pow_atTop (k : ℕ) {B C : ℝ} (hB : 0 < B) (_hC : 0 < C) :
    Tendsto (fun t : ℝ ↦ -(1 / (((k : ℝ) + 1) * B * (B * t + C) ^ (k + 1)))) atTop (𝓝 0) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlin : Tendsto (fun t : ℝ ↦ B * t + C) atTop atTop :=
    (tendsto_id.const_mul_atTop hB).atTop_add tendsto_const_nhds
  have hpow : Tendsto (fun t : ℝ ↦ (B * t + C) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp hlin
  have hmul : Tendsto (fun t : ℝ ↦ ((k : ℝ) + 1) * B * (B * t + C) ^ (k + 1)) atTop atTop :=
    hpow.const_mul_atTop (mul_pos hk1 hB)
  have hinv : Tendsto (fun t : ℝ ↦ (((k : ℝ) + 1) * B * (B * t + C) ^ (k + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hmul
  simpa [one_div] using hinv.neg

private lemma integral_Ioi_inv_affine_pow (k : ℕ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    ∫ t in Set.Ioi (0 : ℝ), 1 / (B * t + C) ^ (k + 2) =
      1 / (((k : ℝ) + 1) * B * C ^ (k + 1)) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / (((k : ℝ) + 1) * B * (B * t + C) ^ (k + 1)))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (1 / (B * t + C) ^ (k + 2)) t := by
    intro t (ht : 0 ≤ t)
    have hpos : 0 < B * t + C := by nlinarith
    exact hasDerivAt_inv_affine_pow k hB.ne' hpos.ne'
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (B * t + C) ^ (k + 2) := by
    intro t (ht : 0 < t)
    have haff : 0 < B * t + C := by nlinarith
    positivity
  have htend : Tendsto F atTop (𝓝 0) := tendsto_inv_affine_pow_atTop k hB hC
  have hint : IntegrableOn (fun t ↦ 1 / (B * t + C) ^ (k + 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp only [F]; simp

lemma integral_gammaPostPredDensity_eq_marginal {rate : ℝ} (hrate : 0 < rate) (n : ℕ)
    (x' : Fin n → ℝ × ℝ) (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ∫ x₂ in Set.Ioi (0 : ℝ), gammaPostPredDensity rate n x' x₁ x₂ =
      gammaPostPredMarginal rate n x' x₁ := by
  set A := (Nat.factorial (2 * n + 2) : ℝ) * rate * gammaNormConst rate n x' * x₁ * ∏ i, (x' i).1
  set C := gammaShiftParam rate n x' x₁
  have hC : 0 < C := gammaShiftParam_pos hrate n x' hx' hx₁
  have hcongr : Set.EqOn (fun x₂ ↦ gammaPostPredDensity rate n x' x₁ x₂)
      (fun x₂ ↦ A * (1 / (x₁ * x₂ + C) ^ ((2 * n + 1) + 2))) (Set.Ioi (0 : ℝ)) := by
    intro x₂ (hx₂ : 0 < x₂)
    simp only [gammaPostPredDensity_of_pos rate n x' hx₁ hx₂]; dsimp only [A, C]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_inv_affine_pow (2 * n + 1) hx₁ hC, gammaPostPredMarginal_of_pos rate n x' hx₁]
  dsimp only [A, C]; push_cast; ring

/-- Bayes estimator ${f_{n,x'}^*}^{X_2 \mid X_1 = x_1}(x_2)$ of the conditional density in the
Gamma–Gamma model (Display in Example 1, line 431). -/
@[expose] noncomputable def gammaBayesCondDensity (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  if 0 < x₂ then
    (2 * n + 2 : ℝ) * x₁ * (gammaShiftParam rate n x' x₁) ^ (2 * n + 2) /
      (x₁ * x₂ + gammaShiftParam rate n x' x₁) ^ (2 * n + 3)
  else 0

lemma gammaBayesCondDensity_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ x₂ : ℝ) :
    gammaBayesCondDensity rate n x' x₁ x₂ =
      if 0 < x₂ then
        (2 * n + 2 : ℝ) * x₁ * (gammaShiftParam rate n x' x₁) ^ (2 * n + 2) /
          (x₁ * x₂ + gammaShiftParam rate n x' x₁) ^ (2 * n + 3)
      else 0 := rfl

@[simp, grind =] lemma gammaBayesCondDensity_of_pos (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ : ℝ) {x₂ : ℝ} (hx₂ : 0 < x₂) :
    gammaBayesCondDensity rate n x' x₁ x₂ =
      (2 * n + 2 : ℝ) * x₁ * (gammaShiftParam rate n x' x₁) ^ (2 * n + 2) /
        (x₁ * x₂ + gammaShiftParam rate n x' x₁) ^ (2 * n + 3) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx₂ h

@[simp, grind =] lemma gammaBayesCondDensity_of_not_pos (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ : ℝ) {x₂ : ℝ} (hx₂ : ¬0 < x₂) :
    gammaBayesCondDensity rate n x' x₁ x₂ = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp hx₂

lemma gammaPostPredDensity_div_marginal_eq {rate : ℝ} (hrate : 0 < rate) (n : ℕ)
    (x' : Fin n → ℝ × ℝ) (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    gammaPostPredDensity rate n x' x₁ x₂ / gammaPostPredMarginal rate n x' x₁ =
      gammaBayesCondDensity rate n x' x₁ x₂ := by
  rw [gammaPostPredDensity_of_pos rate n x' hx₁ hx₂, gammaPostPredMarginal_of_pos rate n x' hx₁,
    gammaBayesCondDensity_of_pos rate n x' x₁ hx₂]
  have hK : gammaNormConst rate n x' ≠ 0 := (gammaNormConst_pos hrate n x' hx').ne'
  have hC : gammaShiftParam rate n x' x₁ ≠ 0 := (gammaShiftParam_pos hrate n x' hx' hx₁).ne'
  have hP : (∏ i, (x' i).1) ≠ 0 := (Finset.prod_pos fun i _ ↦ (hx' i).1).ne'
  have hfac : (Nat.factorial (2 * n + 2) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hden : (x₁ * x₂ + gammaShiftParam rate n x' x₁) ^ (2 * n + 3) ≠ 0 := by
    have : 0 < x₁ * x₂ + gammaShiftParam rate n x' x₁ := by
      have := gammaShiftParam_pos hrate n x' hx' hx₁; positivity
    positivity
  have h2n2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hK, hC, hP, hfac, hden, h2n2, hrate.ne', hx₁.ne']

/-- The Bayes conditional density in Example 1 integrates to $1$ over $(0, \infty)$. -/
theorem integral_gammaBayesCondDensity_Ioi_eq_one {rate : ℝ} (hrate : 0 < rate) (n : ℕ)
    (x' : Fin n → ℝ × ℝ) (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ∫ x₂ in Set.Ioi (0 : ℝ), gammaBayesCondDensity rate n x' x₁ x₂ = 1 := by
  set C := gammaShiftParam rate n x' x₁
  have hC : 0 < C := gammaShiftParam_pos hrate n x' hx' hx₁
  have hcongr : Set.EqOn (fun x₂ ↦ gammaBayesCondDensity rate n x' x₁ x₂)
      (fun x₂ ↦ ((2 * n + 2 : ℝ) * x₁ * C ^ (2 * n + 2)) *
        (1 / (x₁ * x₂ + C) ^ ((2 * n + 1) + 2))) (Set.Ioi (0 : ℝ)) := by
    intro x₂ (hx₂ : 0 < x₂); simp only [gammaBayesCondDensity_of_pos rate n x' x₁ hx₂]
    dsimp only [C]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_inv_affine_pow (2 * n + 1) hx₁ hC]
  have hexp : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 := by push_cast; ring
  rw [hexp]
  have h2n2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h2n2, hx₁.ne', hC.ne']

/-- Bayes estimator $F_n^*(x', x_1, t) = 1 - \big(1 + \frac{x_1 t}{a_n(x', x_1)}\big)^{-2n-2}$
of the conditional distribution function for $t > 0$ (Example 1, line 446). -/
@[expose] noncomputable def gammaBayesCondCDF (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ t : ℝ) : ℝ :=
  1 - (1 + x₁ * t / gammaShiftParam rate n x' x₁) ^ (-(2 * (n : ℤ) + 2))

lemma gammaBayesCondCDF_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ t : ℝ) :
    gammaBayesCondCDF rate n x' x₁ t =
      1 - (1 + x₁ * t / gammaShiftParam rate n x' x₁) ^ (-(2 * (n : ℤ) + 2)) := rfl

/-- Exact evaluation $\int_0^t {f_{n,x'}^*}^{X_2 \mid X_1 = x_1}(x_2)\,dx_2 = F_n^*(x', x_1, t)$
for $t > 0$. -/
theorem integral_gammaBayesCondDensity_Ioc_eq_cdf {rate : ℝ} (hrate : 0 < rate) (n : ℕ)
    (x' : Fin n → ℝ × ℝ) (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2)
    {x₁ t : ℝ} (hx₁ : 0 < x₁) (ht : 0 < t) :
    ∫ x₂ in Set.Ioc 0 t, gammaBayesCondDensity rate n x' x₁ x₂ =
      gammaBayesCondCDF rate n x' x₁ t := by
  set C := gammaShiftParam rate n x' x₁
  have hC : 0 < C := gammaShiftParam_pos hrate n x' hx' hx₁
  let f : ℝ → ℝ := fun x₂ ↦
    (2 * n + 2 : ℝ) * x₁ * C ^ (2 * n + 2) / (x₁ * x₂ + C) ^ (2 * n + 3)
  let F : ℝ → ℝ := fun x₂ ↦ -(C ^ (2 * n + 2) / (x₁ * x₂ + C) ^ (2 * n + 2))
  have hcongr : Set.EqOn (fun x₂ ↦ gammaBayesCondDensity rate n x' x₁ x₂) f (Set.Ioc 0 t) :=
    fun _ hx₂ ↦ gammaBayesCondDensity_of_pos rate n x' x₁ hx₂.1
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le ht.le]
  have hderiv : ∀ x₂ ∈ Set.uIcc 0 t, HasDerivAt F (f x₂) x₂ := by
    intro x₂ hx₂
    rw [Set.uIcc_of_le ht.le] at hx₂
    have hpos : 0 < x₁ * x₂ + C := by nlinarith [hx₂.1]
    have h0 := (hasDerivAt_inv_affine_pow (2 * n + 1) hx₁.ne' hpos.ne').const_mul
      ((2 * n + 2 : ℝ) * x₁ * C ^ (2 * n + 2))
    have hF_eq : F = fun y ↦ ((2 * n + 2 : ℝ) * x₁ * C ^ (2 * n + 2)) *
        (-(1 / ((((2 * n + 1 : ℕ) : ℝ) + 1) * x₁ * (x₁ * y + C) ^ ((2 * n + 1) + 1)))) := by
      ext y; dsimp only [F]
      have hexp : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 := by push_cast; ring
      have hexp2 : (2 * n + 1) + 1 = 2 * n + 2 := by omega
      rw [hexp, hexp2]
      have h2n2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [h2n2, hx₁.ne']
    rw [hF_eq]; refine h0.congr_deriv ?_; dsimp only [f]; ring
  have hint : IntervalIntegrable f volume 0 t := by
    refine ContinuousOn.intervalIntegrable fun x₂ hx₂ ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hx₂
    have hpos : 0 < x₁ * x₂ + C := by nlinarith [hx₂.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, gammaBayesCondCDF_def]
  dsimp only [F, C]
  simp only [mul_zero, zero_add, sub_neg_eq_add]
  have hbase : 1 + x₁ * t / gammaShiftParam rate n x' x₁ =
      (x₁ * t + gammaShiftParam rate n x' x₁) / gammaShiftParam rate n x' x₁ := by
    rw [one_add_div hC.ne']; ring
  have hexp : 2 * (n : ℤ) + 2 = ((2 * n + 2 : ℕ) : ℤ) := by omega
  rw [hbase, div_zpow, zpow_neg, zpow_neg, inv_div_inv, hexp, zpow_natCast, zpow_natCast]
  have hpowC : gammaShiftParam rate n x' x₁ ^ (2 * n + 2) ≠ 0 := pow_ne_zero _ hC.ne'
  field_simp [hpowC]
  ring

/-- Bayes estimator $m_n^*(x', x_1) = \frac{a_n(x', x_1)}{(2n+1) x_1}$ of the regression curve
$r_\theta(x_1) = \frac{1}{\theta x_1}$ in the Gamma–Gamma model (Example 1, line 450). -/
@[expose] noncomputable def gammaBayesRegression (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ : ℝ) : ℝ :=
  gammaShiftParam rate n x' x₁ / ((2 * n + 1 : ℝ) * x₁)

lemma gammaBayesRegression_def (rate : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    gammaBayesRegression rate n x' x₁ =
      gammaShiftParam rate n x' x₁ / ((2 * n + 1 : ℝ) * x₁) := rfl

private lemma hasDerivAt_gammaRegression_antideriv (n : ℕ) {x₁ C x : ℝ}
    (hx₁ : 0 < x₁) (hC : 0 < C) (hx : 0 ≤ x) :
    HasDerivAt
      (fun t ↦ C ^ (2 * n + 2) *
        ((2 * n + 2 : ℝ) *
            (-(1 / ((((2 * n : ℕ) : ℝ) + 1) * x₁ * (x₁ * t + C) ^ (2 * n + 1)))) +
          (-C * (2 * n + 2 : ℝ)) *
            (-(1 / ((((2 * n + 1 : ℕ) : ℝ) + 1) * x₁ *
              (x₁ * t + C) ^ ((2 * n + 1) + 1))))))
      (x * ((2 * n + 2 : ℝ) * x₁ * C ^ (2 * n + 2) / (x₁ * x + C) ^ (2 * n + 3))) x := by
  have hpos : 0 < x₁ * x + C := by nlinarith
  have hd1 := (hasDerivAt_inv_affine_pow (2 * n) hx₁.ne' hpos.ne').const_mul (2 * n + 2 : ℝ)
  have hd2 := (hasDerivAt_inv_affine_pow (2 * n + 1) hx₁.ne' hpos.ne').const_mul
    (-C * (2 * n + 2 : ℝ))
  refine ((hd1.add hd2).const_mul (C ^ (2 * n + 2))).congr_deriv ?_
  have hexp : (2 * n + 1) + 2 = 2 * n + 3 := by omega
  have hp1 : (x₁ * x + C) ^ (2 * n + 3) = (x₁ * x + C) ^ (2 * n + 2) * (x₁ * x + C) := by
    rw [pow_succ]
  rw [hexp, hp1]
  field_simp [hpos.ne']
  ring

/-- Exact evaluation $\int_0^\infty x_2 \cdot {f_{n,x'}^*}^{X_2 \mid X_1 = x_1}(x_2)\,dx_2 =
m_n^*(x', x_1)$ of the Bayes regression curve in Example 1. -/
theorem integral_mul_gammaBayesCondDensity_Ioi_eq_regression {rate : ℝ} (hrate : 0 < rate) (n : ℕ)
    (x' : Fin n → ℝ × ℝ) (hx' : ∀ i, 0 < (x' i).1 ∧ 0 < (x' i).2) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ∫ x₂ in Set.Ioi (0 : ℝ), x₂ * gammaBayesCondDensity rate n x' x₁ x₂ =
      gammaBayesRegression rate n x' x₁ := by
  set C := gammaShiftParam rate n x' x₁
  have hC : 0 < C := gammaShiftParam_pos hrate n x' hx' hx₁
  let g : ℝ → ℝ := fun x₂ ↦
    x₂ * ((2 * n + 2 : ℝ) * x₁ * C ^ (2 * n + 2) / (x₁ * x₂ + C) ^ (2 * n + 3))
  let G : ℝ → ℝ := fun x₂ ↦ C ^ (2 * n + 2) *
    ((2 * n + 2 : ℝ) *
        (-(1 / ((((2 * n : ℕ) : ℝ) + 1) * x₁ * (x₁ * x₂ + C) ^ (2 * n + 1)))) +
      (-C * (2 * n + 2 : ℝ)) *
        (-(1 / ((((2 * n + 1 : ℕ) : ℝ) + 1) * x₁ *
          (x₁ * x₂ + C) ^ ((2 * n + 1) + 1)))))
  have hcongr : Set.EqOn (fun x₂ ↦ x₂ * gammaBayesCondDensity rate n x' x₁ x₂) g
      (Set.Ioi (0 : ℝ)) := fun _ hx₂ ↦ by
    simp only [gammaBayesCondDensity_of_pos rate n x' x₁ hx₂]; rfl
  have hderiv : ∀ x₂ ∈ Set.Ici (0 : ℝ), HasDerivAt G (g x₂) x₂ :=
    fun x₂ hx₂ ↦ hasDerivAt_gammaRegression_antideriv n hx₁ hC hx₂
  have hg_nonneg : ∀ x₂ ∈ Set.Ioi (0 : ℝ), 0 ≤ g x₂ := by
    intro x₂ (hx₂ : 0 < x₂); dsimp only [g]
    have hpos : 0 < x₁ * x₂ + C := by nlinarith
    positivity
  have htend : Tendsto G atTop (𝓝 0) := by
    have h1 := (tendsto_inv_affine_pow_atTop (2 * n) hx₁ hC).const_mul (2 * n + 2 : ℝ)
    have h2 := (tendsto_inv_affine_pow_atTop (2 * n + 1) hx₁ hC).const_mul (-C * (2 * n + 2 : ℝ))
    simpa [G] using (h1.add h2).const_mul (C ^ (2 * n + 2))
  have hint : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg_nonneg htend
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, gammaBayesRegression_def]
  dsimp only [G, C]
  have hexp : (2 * n + 1) + 1 = 2 * n + 2 := by omega
  simp only [hexp, mul_zero, zero_add]; push_cast
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h2n2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hCpow : gammaShiftParam rate n x' x₁ ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hC.ne'
  have hsplit : gammaShiftParam rate n x' x₁ ^ (2 * n + 2) =
      gammaShiftParam rate n x' x₁ ^ (2 * n + 1) * gammaShiftParam rate n x' x₁ := by
    rw [pow_succ]
  rw [hsplit]
  have hC' : gammaShiftParam rate n x' x₁ ≠ 0 := hC.ne'
  field_simp [h2n1, h2n2, hx₁.ne', hC', hCpow]
  ring

end GammaGamma

/-! ### Example 2: Bernoulli–Beta Sequential Coin Model -/

section BernoulliBeta

/-- Uniform prior distribution $Q = \mathrm{Beta}(1, 1)$ on $(0, 1)$. -/
@[expose] noncomputable def coinPrior : Measure ℝ := betaMeasure 1 1

lemma coinPrior_def : coinPrior = betaMeasure 1 1 := rfl

lemma isProbabilityMeasure_coinPrior : IsProbabilityMeasure coinPrior :=
  isProbabilityMeasureBeta zero_lt_one zero_lt_one

/-- Joint probability mass function $f_\theta(k_1, k_2)$ on $\mathrm{Bool} \times \mathrm{Bool}$
where $X_1 \sim \mathrm{Bi}(1, \theta)$, $X_2 \mid X_1 = 0 \sim \mathrm{Bi}(1, 1 - \theta)$,
and $X_2 \mid X_1 = 1 \sim \mathrm{Bi}(1, \theta)$ (Example 2, lines 458–461). -/
@[expose] def coinJointPMF (θ : ℝ) (k₁ k₂ : Bool) : ℝ :=
  match k₁, k₂ with
  | false, false => θ * (1 - θ)
  | false, true  => (1 - θ) ^ 2
  | true, false  => θ * (1 - θ)
  | true, true   => θ ^ 2

lemma coinJointPMF_def (θ : ℝ) (k₁ k₂ : Bool) :
    coinJointPMF θ k₁ k₂ =
      match k₁, k₂ with
      | false, false => θ * (1 - θ)
      | false, true  => (1 - θ) ^ 2
      | true, false  => θ * (1 - θ)
      | true, true   => θ ^ 2 := rfl

@[simp, grind =] lemma coinJointPMF_false_false (θ : ℝ) :
    coinJointPMF θ false false = θ * (1 - θ) := rfl

@[simp, grind =] lemma coinJointPMF_false_true (θ : ℝ) :
    coinJointPMF θ false true = (1 - θ) ^ 2 := rfl

@[simp, grind =] lemma coinJointPMF_true_false (θ : ℝ) :
    coinJointPMF θ true false = θ * (1 - θ) := rfl

@[simp, grind =] lemma coinJointPMF_true_true (θ : ℝ) :
    coinJointPMF θ true true = θ ^ 2 := rfl

lemma coinJointPMF_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (k₁ k₂ : Bool) :
    0 ≤ coinJointPMF θ k₁ k₂ := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  cases k₁ <;> cases k₂ <;> simp only [coinJointPMF_false_false, coinJointPMF_false_true,
    coinJointPMF_true_false, coinJointPMF_true_true] <;> positivity

lemma sum_coinJointPMF_eq_one (θ : ℝ) :
    ∑ k : Bool × Bool, coinJointPMF θ k.1 k.2 = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinJointPMF_false_false,
    coinJointPMF_false_true, coinJointPMF_true_false, coinJointPMF_true_true]
  ring

lemma sum_coinJointPMF_snd_false (θ : ℝ) :
    coinJointPMF θ false false + coinJointPMF θ false true = 1 - θ := by
  simp only [coinJointPMF_false_false, coinJointPMF_false_true]; ring

lemma sum_coinJointPMF_snd_true (θ : ℝ) :
    coinJointPMF θ true false + coinJointPMF θ true true = θ := by
  simp only [coinJointPMF_true_false, coinJointPMF_true_true]; ring

/-- Count $n_{00}(k')$ of sample pairs equal to `(false, false)`. -/
@[expose] def count00 {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ k' i = (false, false)).card

/-- Count $n_{01}(k')$ of sample pairs equal to `(false, true)`. -/
@[expose] def count01 {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ k' i = (false, true)).card

/-- Count $n_{10}(k')$ of sample pairs equal to `(true, false)`. -/
@[expose] def count10 {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ k' i = (true, false)).card

/-- Count $n_{11}(k')$ of sample pairs equal to `(true, true)`. -/
@[expose] def count11 {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ k' i = (true, true)).card

/-- Count $n_{0+}(k') = n_{00}(k') + n_{01}(k')$ of samples with first coordinate `false`. -/
@[expose] def countFstFalse {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ := count00 k' + count01 k'

/-- Count $n_{+0}(k') = n_{00}(k') + n_{10}(k')$ of samples with second coordinate `false`. -/
@[expose] def countSndFalse {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ := count00 k' + count10 k'

/-- Posterior $\theta$-exponent $a_n(k') = n_{+0}(k') + 2 n_{11}(k')$ (Example 2, line 467). -/
@[expose] def coinAlpha {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ := countSndFalse k' + 2 * count11 k'

/-- Posterior $(1 - \theta)$-exponent $b_n(k') = n_{+0}(k') + 2 n_{01}(k')$
(Example 2, line 467). -/
@[expose] def coinBeta {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ := countSndFalse k' + 2 * count01 k'

lemma count00_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    count00 k' = (Finset.univ.filter fun i ↦ k' i = (false, false)).card := rfl

lemma count01_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    count01 k' = (Finset.univ.filter fun i ↦ k' i = (false, true)).card := rfl

lemma count10_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    count10 k' = (Finset.univ.filter fun i ↦ k' i = (true, false)).card := rfl

lemma count11_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    count11 k' = (Finset.univ.filter fun i ↦ k' i = (true, true)).card := rfl

lemma countFstFalse_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    countFstFalse k' = count00 k' + count01 k' := rfl

lemma countSndFalse_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    countSndFalse k' = count00 k' + count10 k' := rfl

lemma coinAlpha_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    coinAlpha k' = countSndFalse k' + 2 * count11 k' := rfl

lemma coinBeta_def {n : ℕ} (k' : Fin n → Bool × Bool) :
    coinBeta k' = countSndFalse k' + 2 * count01 k' := rfl

private lemma count_fin_succ {n : ℕ} (k' : Fin (n + 1) → Bool × Bool) (p : Bool × Bool) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ k' i = p).card =
      (if k' 0 = p then 1 else 0) +
        (Finset.univ.filter fun i : Fin n ↦ k' i.succ = p).card := by
  simp only [Finset.card_filter]
  exact Fin.sum_univ_succ (f := fun i : Fin (n + 1) ↦ if k' i = p then 1 else 0)

lemma count00_add_count01_add_count10_add_count11 {n : ℕ} (k' : Fin n → Bool × Bool) :
    count00 k' + count01 k' + count10 k' + count11 k' = n := by
  induction n with
  | zero => simp [count00, count01, count10, count11]
  | succ n ih =>
    simp only [count00_def, count01_def, count10_def, count11_def, count_fin_succ]
    have htail := ih (fun i ↦ k' i.succ)
    simp only [count00_def, count01_def, count10_def, count11_def] at htail
    rcases k' 0 with ⟨_ | _, _ | _⟩ <;> simp <;> omega

/-- Identity $a_n(k') + b_n(k') = 2n$ (Example 2, line 469). -/
theorem coinAlpha_add_coinBeta {n : ℕ} (k' : Fin n → Bool × Bool) :
    coinAlpha k' + coinBeta k' = 2 * n := by
  have hsum := count00_add_count01_add_count10_add_count11 k'
  rw [coinAlpha_def, coinBeta_def, countSndFalse_def]; omega

/-- Sample likelihood factorization $f_{n,\theta}(k') = \theta^{a_n(k')}(1 - \theta)^{b_n(k')}$
(Example 2, line 464). -/
theorem prod_coinJointPMF_eq (θ : ℝ) {n : ℕ} (k' : Fin n → Bool × Bool) :
    ∏ i, coinJointPMF θ (k' i).1 (k' i).2 = θ ^ coinAlpha k' * (1 - θ) ^ coinBeta k' := by
  induction n with
  | zero => simp [coinAlpha, coinBeta, countSndFalse, count00, count01, count10, count11]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ k' i.succ)]
    have ha : coinAlpha k' =
        (match k' 0 with
          | (false, false) => 1 | (false, true) => 0
          | (true, false) => 1 | (true, true) => 2) + coinAlpha (fun i ↦ k' i.succ) := by
      simp only [coinAlpha_def, countSndFalse_def, count00_def, count10_def, count11_def,
        count_fin_succ]
      rcases k' 0 with ⟨_ | _, _ | _⟩ <;> simp <;> omega
    have hb : coinBeta k' =
        (match k' 0 with
          | (false, false) => 1 | (false, true) => 2
          | (true, false) => 1 | (true, true) => 0) + coinBeta (fun i ↦ k' i.succ) := by
      simp only [coinBeta_def, countSndFalse_def, count00_def, count10_def, count01_def,
        count_fin_succ]
      rcases k' 0 with ⟨_ | _, _ | _⟩ <;> simp <;> omega
    rw [ha, hb, pow_add, pow_add]
    rcases k' 0 with ⟨_ | _, _ | _⟩ <;> simp <;> ring

private lemma beta_eq_real_gamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta α β = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  rw [beta_eq_betaIntegralReal α β hα hβ,
    Complex.betaIntegral_eq_Gamma_mul_div α β (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma beta_add_one_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta (α + 1) β = (α / (α + β)) * ProbabilityTheory.beta α β := by
  rw [beta_eq_real_gamma (by positivity) hβ, beta_eq_real_gamma hα hβ,
    Real.Gamma_add_one hα.ne', add_right_comm, Real.Gamma_add_one (by positivity)]
  have hG1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hG2 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hG12 : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG1, hG2, hG12, (add_pos hα hβ).ne']

private lemma beta_add_one_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta α (β + 1) = (β / (α + β)) * ProbabilityTheory.beta α β := by
  rw [beta_eq_real_gamma hα (by positivity), beta_eq_real_gamma hα hβ,
    Real.Gamma_add_one hβ.ne', ← add_assoc, Real.Gamma_add_one (by positivity)]
  have hG1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hG2 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hG12 : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG1, hG2, hG12, (add_pos hα hβ).ne']

private lemma beta_pascal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta (α + 1) β + ProbabilityTheory.beta α (β + 1) =
      ProbabilityTheory.beta α β := by
  rw [beta_add_one_left hα hβ, beta_add_one_right hα hβ]
  have hab : α + β ≠ 0 := (add_pos hα hβ).ne'
  field_simp [hab]

private lemma integral_pow_mul_one_sub_pow_Ioo (m k : ℕ) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, θ ^ m * (1 - θ) ^ k =
      ProbabilityTheory.beta ((m : ℝ) + 1) ((k : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hB : 0 < ProbabilityTheory.beta ((m : ℝ) + 1) ((k : ℝ) + 1) := beta_pos hm hk
  have h1 : ∫⁻ θ, betaPDF ((m : ℝ) + 1) ((k : ℝ) + 1) θ = 1 := lintegral_betaPDF_eq_one hm hk
  rw [lintegral_betaPDF, ← ENNReal.toReal_eq_one_iff, ← integral_eq_lintegral_of_nonneg_ae] at h1
  · have hcongr : Set.EqOn
        (fun θ ↦ 1 / ProbabilityTheory.beta ((m : ℝ) + 1) ((k : ℝ) + 1) *
          θ ^ (((m : ℝ) + 1) - 1) * (1 - θ) ^ (((k : ℝ) + 1) - 1))
        (fun θ ↦ (1 / ProbabilityTheory.beta ((m : ℝ) + 1) ((k : ℝ) + 1)) *
          (θ ^ m * (1 - θ) ^ k)) (Set.Ioo (0 : ℝ) 1) := by
      intro θ _; simp [Real.rpow_natCast, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul] at h1
    field_simp [hB.ne'] at h1; exact h1
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun θ ⟨h0, h1'⟩ ↦ ?_
    have h1m : 0 ≤ 1 - θ := by linarith
    positivity
  · exact Measurable.aestronglyMeasurable (by fun_prop)

/-- Posterior Beta density
$r_{n,k'}^*(\theta) = \frac{\theta^{a_n(k')}(1-\theta)^{b_n(k')}}{B(a_n(k')+1, b_n(k')+1)}$
on $(0, 1)$ (Example 2, line 473). -/
@[expose] noncomputable def coinPostDensity {n : ℕ} (k' : Fin n → Bool × Bool) (θ : ℝ) : ℝ :=
  (1 / ProbabilityTheory.beta (coinAlpha k' + 1) (coinBeta k' + 1)) *
    θ ^ coinAlpha k' * (1 - θ) ^ coinBeta k'

lemma coinPostDensity_def {n : ℕ} (k' : Fin n → Bool × Bool) (θ : ℝ) :
    coinPostDensity k' θ =
      (1 / ProbabilityTheory.beta (coinAlpha k' + 1) (coinBeta k' + 1)) *
        θ ^ coinAlpha k' * (1 - θ) ^ coinBeta k' := rfl

lemma integral_coinPostDensity_Ioo_eq_one {n : ℕ} (k' : Fin n → Bool × Bool) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, coinPostDensity k' θ = 1 := by
  have ha : (0 : ℝ) < (coinAlpha k' : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (coinBeta k' : ℝ) + 1 := by positivity
  have hB : ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 1) ≠ 0 :=
    (beta_pos ha hb).ne'
  simp_rw [coinPostDensity_def, mul_assoc]
  rw [integral_const_mul, integral_pow_mul_one_sub_pow_Ioo]
  field_simp [hB]

/-- Exact posterior predictive PMF
$f_{n,k'}^*(k_1, k_2) = \int_0^1 f_\theta(k_1, k_2) r_{n,k'}^*(\theta)\,d\theta$
expressed via `ProbabilityTheory.beta` (Example 2, line 485). -/
@[expose] noncomputable def coinPostPredPMF {n : ℕ} (k' : Fin n → Bool × Bool)
    (k₁ k₂ : Bool) : ℝ :=
  let a : ℝ := coinAlpha k'
  let b : ℝ := coinBeta k'
  (1 / ProbabilityTheory.beta (a + 1) (b + 1)) *
    match k₁, k₂ with
    | false, false => ProbabilityTheory.beta (a + 2) (b + 2)
    | false, true  => ProbabilityTheory.beta (a + 1) (b + 3)
    | true, false  => ProbabilityTheory.beta (a + 2) (b + 2)
    | true, true   => ProbabilityTheory.beta (a + 3) (b + 1)

lemma coinPostPredPMF_def {n : ℕ} (k' : Fin n → Bool × Bool) (k₁ k₂ : Bool) :
    coinPostPredPMF k' k₁ k₂ =
      let a : ℝ := coinAlpha k'
      let b : ℝ := coinBeta k'
      (1 / ProbabilityTheory.beta (a + 1) (b + 1)) *
        match k₁, k₂ with
        | false, false => ProbabilityTheory.beta (a + 2) (b + 2)
        | false, true  => ProbabilityTheory.beta (a + 1) (b + 3)
        | true, false  => ProbabilityTheory.beta (a + 2) (b + 2)
        | true, true   => ProbabilityTheory.beta (a + 3) (b + 1) := rfl

theorem coinPostPredPMF_eq_integral {n : ℕ} (k' : Fin n → Bool × Bool) (k₁ k₂ : Bool) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, coinJointPMF θ k₁ k₂ * coinPostDensity k' θ =
      coinPostPredPMF k' k₁ k₂ := by
  set K := 1 / ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 1)
  cases k₁ <;> cases k₂
  · have hcongr : Set.EqOn (fun θ ↦ coinJointPMF θ false false * coinPostDensity k' θ)
        (fun θ ↦ K * (θ ^ (coinAlpha k' + 1) * (1 - θ) ^ (coinBeta k' + 1)))
        (Set.Ioo (0 : ℝ) 1) := fun _ _ ↦ by
      simp only [coinJointPMF_false_false, coinPostDensity_def]
      dsimp only [K]; rw [pow_succ, pow_succ]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_pow_mul_one_sub_pow_Ioo, coinPostPredPMF_def]
    dsimp only [K]; push_cast; ring_nf
  · have hcongr : Set.EqOn (fun θ ↦ coinJointPMF θ false true * coinPostDensity k' θ)
        (fun θ ↦ K * (θ ^ (coinAlpha k') * (1 - θ) ^ (coinBeta k' + 2)))
        (Set.Ioo (0 : ℝ) 1) := fun _ _ ↦ by
      simp only [coinJointPMF_false_true, coinPostDensity_def]
      dsimp only [K]; rw [pow_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_pow_mul_one_sub_pow_Ioo, coinPostPredPMF_def]
    dsimp only [K]; push_cast; ring_nf
  · have hcongr : Set.EqOn (fun θ ↦ coinJointPMF θ true false * coinPostDensity k' θ)
        (fun θ ↦ K * (θ ^ (coinAlpha k' + 1) * (1 - θ) ^ (coinBeta k' + 1)))
        (Set.Ioo (0 : ℝ) 1) := fun _ _ ↦ by
      simp only [coinJointPMF_true_false, coinPostDensity_def]
      dsimp only [K]; rw [pow_succ, pow_succ]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_pow_mul_one_sub_pow_Ioo, coinPostPredPMF_def]
    dsimp only [K]; push_cast; ring_nf
  · have hcongr : Set.EqOn (fun θ ↦ coinJointPMF θ true true * coinPostDensity k' θ)
        (fun θ ↦ K * (θ ^ (coinAlpha k' + 2) * (1 - θ) ^ (coinBeta k')))
        (Set.Ioo (0 : ℝ) 1) := fun _ _ ↦ by
      simp only [coinJointPMF_true_true, coinPostDensity_def]
      dsimp only [K]; rw [pow_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_pow_mul_one_sub_pow_Ioo, coinPostPredPMF_def]
    dsimp only [K]; push_cast; ring_nf

/-- First marginal
$f_{n,k',1}^*(k_1) = f_{n,k'}^*(k_1, \mathrm{false}) + f_{n,k'}^*(k_1, \mathrm{true})$
of the posterior predictive PMF in Example 2. -/
@[expose] noncomputable def coinPostPredMarginal {n : ℕ} (k' : Fin n → Bool × Bool)
    (k₁ : Bool) : ℝ :=
  coinPostPredPMF k' k₁ false + coinPostPredPMF k' k₁ true

lemma coinPostPredMarginal_def {n : ℕ} (k' : Fin n → Bool × Bool) (k₁ : Bool) :
    coinPostPredMarginal k' k₁ =
      coinPostPredPMF k' k₁ false + coinPostPredPMF k' k₁ true := rfl

lemma coinPostPredMarginal_false_eq {n : ℕ} (k' : Fin n → Bool × Bool) :
    coinPostPredMarginal k' false =
      ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 2) /
        ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 1) := by
  rw [coinPostPredMarginal_def, coinPostPredPMF_def, coinPostPredPMF_def]
  dsimp only
  have ha : (0 : ℝ) < (coinAlpha k' : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (coinBeta k' : ℝ) + 2 := by positivity
  have hp := beta_pascal ha hb
  have h1 : (coinAlpha k' : ℝ) + 1 + 1 = (coinAlpha k' : ℝ) + 2 := by ring
  have h2 : (coinBeta k' : ℝ) + 2 + 1 = (coinBeta k' : ℝ) + 3 := by ring
  rw [h1, h2] at hp; rw [← mul_add, hp, one_div_mul_eq_div]

lemma coinPostPredMarginal_true_eq {n : ℕ} (k' : Fin n → Bool × Bool) :
    coinPostPredMarginal k' true =
      ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 2) ((coinBeta k' : ℝ) + 1) /
        ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 1) := by
  rw [coinPostPredMarginal_def, coinPostPredPMF_def, coinPostPredPMF_def]
  dsimp only
  have ha : (0 : ℝ) < (coinAlpha k' : ℝ) + 2 := by positivity
  have hb : (0 : ℝ) < (coinBeta k' : ℝ) + 1 := by positivity
  have hp := beta_pascal ha hb
  have h1 : (coinAlpha k' : ℝ) + 2 + 1 = (coinAlpha k' : ℝ) + 3 := by ring
  have h2 : (coinBeta k' : ℝ) + 1 + 1 = (coinBeta k' : ℝ) + 2 := by ring
  rw [h1, h2] at hp
  rw [← mul_add, add_comm (ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 2) ((coinBeta k' : ℝ) + 2)),
    hp, one_div_mul_eq_div]

lemma sum_coinPostPredPMF_eq_one {n : ℕ} (k' : Fin n → Bool × Bool) :
    ∑ k : Bool × Bool, coinPostPredPMF k' k.1 k.2 = 1 := by
  have hsplit : ∑ k : Bool × Bool, coinPostPredPMF k' k.1 k.2 =
      coinPostPredMarginal k' false + coinPostPredMarginal k' true := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinPostPredMarginal_def]; ring
  rw [hsplit, coinPostPredMarginal_false_eq, coinPostPredMarginal_true_eq, ← add_div]
  have ha : (0 : ℝ) < (coinAlpha k' : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (coinBeta k' : ℝ) + 1 := by positivity
  have hp := beta_pascal ha hb
  have h1 : (coinAlpha k' : ℝ) + 1 + 1 = (coinAlpha k' : ℝ) + 2 := by ring
  have h2 : (coinBeta k' : ℝ) + 1 + 1 = (coinBeta k' : ℝ) + 2 := by ring
  rw [h1, h2] at hp
  rw [add_comm (ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 2)), hp,
    div_self (beta_pos ha hb).ne']

/-- Exact Bayes estimator ${f_{n,k'}^*}^{X_2 \mid X_1 = k_1}(k_2)$ of the conditional PMF in the
Bernoulli–Beta sequential coin model (repairing the paper's numerator/denominator slip in
Example 2, lines 497–502, so that conditional probabilities sum to $1$ for each $k_1$). -/
@[expose] noncomputable def coinBayesCondPMF (n : ℕ) (k' : Fin n → Bool × Bool)
    (k₁ k₂ : Bool) : ℝ :=
  match k₁, k₂ with
  | false, false => (coinAlpha k' + 1 : ℝ) / (2 * n + 3)
  | false, true  => (coinBeta k' + 2 : ℝ) / (2 * n + 3)
  | true, false  => (coinBeta k' + 1 : ℝ) / (2 * n + 3)
  | true, true   => (coinAlpha k' + 2 : ℝ) / (2 * n + 3)

lemma coinBayesCondPMF_def (n : ℕ) (k' : Fin n → Bool × Bool) (k₁ k₂ : Bool) :
    coinBayesCondPMF n k' k₁ k₂ =
      match k₁, k₂ with
      | false, false => (coinAlpha k' + 1 : ℝ) / (2 * n + 3)
      | false, true  => (coinBeta k' + 2 : ℝ) / (2 * n + 3)
      | true, false  => (coinBeta k' + 1 : ℝ) / (2 * n + 3)
      | true, true   => (coinAlpha k' + 2 : ℝ) / (2 * n + 3) := rfl

@[simp, grind =] lemma coinBayesCondPMF_false_false (n : ℕ) (k' : Fin n → Bool × Bool) :
    coinBayesCondPMF n k' false false = (coinAlpha k' + 1 : ℝ) / (2 * n + 3) := rfl

@[simp, grind =] lemma coinBayesCondPMF_false_true (n : ℕ) (k' : Fin n → Bool × Bool) :
    coinBayesCondPMF n k' false true = (coinBeta k' + 2 : ℝ) / (2 * n + 3) := rfl

@[simp, grind =] lemma coinBayesCondPMF_true_false (n : ℕ) (k' : Fin n → Bool × Bool) :
    coinBayesCondPMF n k' true false = (coinBeta k' + 1 : ℝ) / (2 * n + 3) := rfl

@[simp, grind =] lemma coinBayesCondPMF_true_true (n : ℕ) (k' : Fin n → Bool × Bool) :
    coinBayesCondPMF n k' true true = (coinAlpha k' + 2 : ℝ) / (2 * n + 3) := rfl

/-- Exact quotient verification
$f_{n,k'}^*(k_1, k_2) / f_{n,k',1}^*(k_1) = \mathrm{coinBayesCondPMF}\,n\,k'\,k_1\,k_2$. -/
theorem coinPostPredPMF_div_marginal_eq {n : ℕ} (k' : Fin n → Bool × Bool) (k₁ k₂ : Bool) :
    coinPostPredPMF k' k₁ k₂ / coinPostPredMarginal k' k₁ = coinBayesCondPMF n k' k₁ k₂ := by
  have hab : (coinAlpha k' : ℝ) + (coinBeta k' : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast coinAlpha_add_coinBeta k'
  have ha1 : (0 : ℝ) < (coinAlpha k' : ℝ) + 1 := by positivity
  have hb1 : (0 : ℝ) < (coinBeta k' : ℝ) + 1 := by positivity
  have ha2 : (0 : ℝ) < (coinAlpha k' : ℝ) + 2 := by positivity
  have hb2 : (0 : ℝ) < (coinBeta k' : ℝ) + 2 := by positivity
  have hB1 : ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 1) ≠ 0 :=
    (beta_pos ha1 hb1).ne'
  cases k₁ <;> cases k₂
  · rw [coinPostPredMarginal_false_eq, coinPostPredPMF_def, coinBayesCondPMF_false_false]
    dsimp only
    have hrec := beta_add_one_left ha1 hb2
    have h1 : (coinAlpha k' : ℝ) + 1 + 1 = (coinAlpha k' : ℝ) + 2 := by ring
    rw [h1] at hrec; rw [hrec]
    have hB2 : ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 2) ≠ 0 :=
      (beta_pos ha1 hb2).ne'
    have hden : (coinAlpha k' : ℝ) + 1 + ((coinBeta k' : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hB1, hB2, hden]; linarith
  · rw [coinPostPredMarginal_false_eq, coinPostPredPMF_def, coinBayesCondPMF_false_true]
    dsimp only
    have hrec := beta_add_one_right ha1 hb2
    have h1 : (coinBeta k' : ℝ) + 2 + 1 = (coinBeta k' : ℝ) + 3 := by ring
    rw [h1] at hrec; rw [hrec]
    have hB2 : ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 1) ((coinBeta k' : ℝ) + 2) ≠ 0 :=
      (beta_pos ha1 hb2).ne'
    have hden : (coinAlpha k' : ℝ) + 1 + ((coinBeta k' : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hB1, hB2, hden]; linarith
  · rw [coinPostPredMarginal_true_eq, coinPostPredPMF_def, coinBayesCondPMF_true_false]
    dsimp only
    have hrec := beta_add_one_right ha2 hb1
    have h1 : (coinBeta k' : ℝ) + 1 + 1 = (coinBeta k' : ℝ) + 2 := by ring
    rw [h1] at hrec; rw [hrec]
    have hB2 : ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 2) ((coinBeta k' : ℝ) + 1) ≠ 0 :=
      (beta_pos ha2 hb1).ne'
    have hden : (coinAlpha k' : ℝ) + 2 + ((coinBeta k' : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hB1, hB2, hden]; linarith
  · rw [coinPostPredMarginal_true_eq, coinPostPredPMF_def, coinBayesCondPMF_true_true]
    dsimp only
    have hrec := beta_add_one_left ha2 hb1
    have h1 : (coinAlpha k' : ℝ) + 2 + 1 = (coinAlpha k' : ℝ) + 3 := by ring
    rw [h1] at hrec; rw [hrec]
    have hB2 : ProbabilityTheory.beta ((coinAlpha k' : ℝ) + 2) ((coinBeta k' : ℝ) + 1) ≠ 0 :=
      (beta_pos ha2 hb1).ne'
    have hden : (coinAlpha k' : ℝ) + 2 + ((coinBeta k' : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hB1, hB2, hden]; linarith

lemma coinBayesCondPMF_nonneg (n : ℕ) (k' : Fin n → Bool × Bool) (k₁ k₂ : Bool) :
    0 ≤ coinBayesCondPMF n k' k₁ k₂ := by
  cases k₁ <;> cases k₂ <;> simp only [coinBayesCondPMF_false_false, coinBayesCondPMF_false_true,
    coinBayesCondPMF_true_false, coinBayesCondPMF_true_true] <;> positivity

theorem sum_coinBayesCondPMF_eq_one (n : ℕ) (k' : Fin n → Bool × Bool) (k₁ : Bool) :
    coinBayesCondPMF n k' k₁ false + coinBayesCondPMF n k' k₁ true = 1 := by
  have hab : (coinAlpha k' : ℝ) + (coinBeta k' : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast coinAlpha_add_coinBeta k'
  have hden : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  cases k₁
  · rw [coinBayesCondPMF_false_false, coinBayesCondPMF_false_true, ← add_div]
    field_simp [hden]; linarith
  · rw [coinBayesCondPMF_true_false, coinBayesCondPMF_true_true, ← add_div]
    field_simp [hden]; linarith

/-- Bayes regression curve $m_n^*(k', k_1) = E_{R_{n,k'}^*}[X_2 \mid X_1 = k_1]$ for
$\{0, 1\}$-valued $X_2$ in Example 2. -/
@[expose] noncomputable def coinBayesRegression (n : ℕ) (k' : Fin n → Bool × Bool)
    (k₁ : Bool) : ℝ :=
  coinBayesCondPMF n k' k₁ true

lemma coinBayesRegression_def (n : ℕ) (k' : Fin n → Bool × Bool) (k₁ : Bool) :
    coinBayesRegression n k' k₁ = coinBayesCondPMF n k' k₁ true := rfl

@[simp, grind =] lemma coinBayesRegression_false (n : ℕ) (k' : Fin n → Bool × Bool) :
    coinBayesRegression n k' false = (coinBeta k' + 2 : ℝ) / (2 * n + 3) := rfl

@[simp, grind =] lemma coinBayesRegression_true (n : ℕ) (k' : Fin n → Bool × Bool) :
    coinBayesRegression n k' true = (coinAlpha k' + 2 : ℝ) / (2 * n + 3) := rfl

end BernoulliBeta

/-! ### Example 3: Bivariate Normal Conjugate Model -/

section BivariateNormal

/-- Equicorrelated bivariate Gaussian density $f_\theta(x_1, x_2)$ with mean $(\theta, \theta)$,
marginal variance $\sigma^2$, and correlation $\rho \in (-1, 1)$ (Example 3, line 518). -/
@[expose] noncomputable def normalBivarDensity (σ ρ θ x₁ x₂ : ℝ) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
    Real.exp (-((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
      (2 * σ ^ 2 * (1 - ρ ^ 2)))

lemma normalBivarDensity_def (σ ρ θ x₁ x₂ : ℝ) :
    normalBivarDensity σ ρ θ x₁ x₂ =
      (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2))) := rfl

/-- Quadratic expansion in $\theta$ of the bivariate Gaussian exponent (Example 3, line 519). -/
lemma normalBivarDensity_expanded (σ ρ θ x₁ x₂ : ℝ) :
    normalBivarDensity σ ρ θ x₁ x₂ =
      (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-(x₁ ^ 2 + x₂ ^ 2 - 2 * ρ * x₁ * x₂ -
            2 * (1 - ρ) * (x₁ + x₂) * θ + 2 * (1 - ρ) * θ ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2))) := by
  rw [normalBivarDensity_def]; congr 2; ring

/-- Sufficient statistic $s_1(x') = \sum_{i=1}^n (x'_{i1} + x'_{i2})$ (Example 3, line 555). -/
@[expose] def normalSumS1 {n : ℕ} (x' : Fin n → ℝ × ℝ) : ℝ := ∑ i, ((x' i).1 + (x' i).2)

/-- Sufficient statistic $s_2(x') = \sum_{i=1}^n ({x'_{i1}}^2 + {x'_{i2}}^2)$
(Example 3, line 555). -/
@[expose] def normalSumS2 {n : ℕ} (x' : Fin n → ℝ × ℝ) : ℝ := ∑ i, ((x' i).1 ^ 2 + (x' i).2 ^ 2)

/-- Sufficient statistic $p(x') = \sum_{i=1}^n x'_{i1} x'_{i2}$ (Example 3, line 555). -/
@[expose] def normalSumProd {n : ℕ} (x' : Fin n → ℝ × ℝ) : ℝ := ∑ i, (x' i).1 * (x' i).2

lemma normalSumS1_def {n : ℕ} (x' : Fin n → ℝ × ℝ) :
    normalSumS1 x' = ∑ i, ((x' i).1 + (x' i).2) := rfl

lemma normalSumS2_def {n : ℕ} (x' : Fin n → ℝ × ℝ) :
    normalSumS2 x' = ∑ i, ((x' i).1 ^ 2 + (x' i).2 ^ 2) := rfl

lemma normalSumProd_def {n : ℕ} (x' : Fin n → ℝ × ℝ) :
    normalSumProd x' = ∑ i, (x' i).1 * (x' i).2 := rfl

/-- Sample quadratic form expansion in $\theta$ (Example 3, line 551). -/
lemma sum_normalQuadForm_eq (ρ θ : ℝ) {n : ℕ} (x' : Fin n → ℝ × ℝ) :
    ∑ i, (((x' i).1 - θ) ^ 2 - 2 * ρ * ((x' i).1 - θ) * ((x' i).2 - θ) + ((x' i).2 - θ) ^ 2) =
      2 * n * (1 - ρ) * θ ^ 2 - 2 * (1 - ρ) * normalSumS1 x' * θ +
        normalSumS2 x' - 2 * ρ * normalSumProd x' := by
  have hterm : ∀ i : Fin n,
      ((x' i).1 - θ) ^ 2 - 2 * ρ * ((x' i).1 - θ) * ((x' i).2 - θ) + ((x' i).2 - θ) ^ 2 =
        (2 * (1 - ρ) * θ ^ 2) - (2 * (1 - ρ) * θ) * ((x' i).1 + (x' i).2) +
          ((x' i).1 ^ 2 + (x' i).2 ^ 2) - (2 * ρ) * ((x' i).1 * (x' i).2) := fun i ↦ by ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    normalSumS1_def, normalSumS2_def, normalSumProd_def]
  ring

/-- Posterior variance
$v_{\mathrm{post}} = (2 A_1)^{-1} = \big(\frac{1}{\tau^2} + \frac{2n}{\sigma^2(1 + \rho)}\big)^{-1}$
of $\theta \mid x'$ in Example 3. -/
@[expose] noncomputable def normalPostVar (σ ρ τ : ℝ) (n : ℕ) : ℝ :=
  1 / (1 / τ ^ 2 + 2 * n / (σ ^ 2 * (1 + ρ)))

/-- Posterior mean
$m_{\mathrm{post}}(x') = \frac{B_1(x')}{2 A_1} =
v_{\mathrm{post}} \big(\frac{\mu}{\tau^2} + \frac{s_1(x')}{\sigma^2(1 + \rho)}\big)$
of $\theta \mid x'$ in Example 3. -/
@[expose] noncomputable def normalPostMean (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  normalPostVar σ ρ τ n * (μ / τ ^ 2 + normalSumS1 x' / (σ ^ 2 * (1 + ρ)))

lemma normalPostVar_def (σ ρ τ : ℝ) (n : ℕ) :
    normalPostVar σ ρ τ n = 1 / (1 / τ ^ 2 + 2 * n / (σ ^ 2 * (1 + ρ))) := rfl

lemma normalPostMean_def (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    normalPostMean μ σ ρ τ n x' =
      normalPostVar σ ρ τ n * (μ / τ ^ 2 + normalSumS1 x' / (σ ^ 2 * (1 + ρ))) := rfl

lemma normalPostVar_pos {σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hρ1 : -1 < ρ) (n : ℕ) :
    0 < normalPostVar σ ρ τ n := by
  rw [normalPostVar_def]
  have h1ρ : 0 < 1 + ρ := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  positivity

/-- Posterior predictive correlation $\rho_1 = -\frac{B_3}{2 A_3}$ of the bivariate normal
posterior predictive distribution in Example 3 (lines 616, 625). -/
@[expose] noncomputable def normalPostPredRho (σ ρ τ : ℝ) (n : ℕ) : ℝ :=
  ((2 * n * ρ + 1 + ρ) * τ ^ 2 + ρ * σ ^ 2 * (1 + ρ)) /
    ((2 * n + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ))

/-- Posterior predictive marginal variance $\sigma_1^2 = \frac{2 A_3}{4 A_3^2 - B_3^2}$ of the
bivariate normal posterior predictive distribution in Example 3 (lines 616, 626). -/
@[expose] noncomputable def normalPostPredVar (σ ρ τ : ℝ) (n : ℕ) : ℝ :=
  ((2 * n + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ)) /
    (2 * n * τ ^ 2 + σ ^ 2 * (1 + ρ)) * σ ^ 2

lemma normalPostPredRho_def (σ ρ τ : ℝ) (n : ℕ) :
    normalPostPredRho σ ρ τ n =
      ((2 * n * ρ + 1 + ρ) * τ ^ 2 + ρ * σ ^ 2 * (1 + ρ)) /
        ((2 * n + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ)) := rfl

lemma normalPostPredVar_def (σ ρ τ : ℝ) (n : ℕ) :
    normalPostPredVar σ ρ τ n =
      ((2 * n + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ)) /
        (2 * n * τ ^ 2 + σ ^ 2 * (1 + ρ)) * σ ^ 2 := rfl

/-- Positivity of the posterior predictive marginal variance $\sigma_1^2 > 0$
(Example 3, line 619). -/
theorem normalPostPredVar_pos {σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hρ1 : -1 < ρ) (n : ℕ) :
    0 < normalPostPredVar σ ρ τ n := by
  rw [normalPostPredVar_def]
  have h1ρ : 0 < 1 + ρ := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2n1ρ : 0 < 2 * (n : ℝ) + 1 + ρ := by linarith
  have hnum : 0 < (2 * (n : ℝ) + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ) := by positivity
  have hden : 0 < 2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ) := by positivity
  positivity

/-- Strict correlation bound $|\rho_1| < 1$ for the posterior predictive bivariate Gaussian
whenever $\sigma > 0$, $\tau > 0$, and $-1 < \rho < 1$ (Example 3, line 619). -/
theorem abs_normalPostPredRho_lt_one {σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (n : ℕ) :
    |normalPostPredRho σ ρ τ n| < 1 := by
  rw [normalPostPredRho_def, abs_lt]
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2n1ρ : 0 < 2 * (n : ℝ) + 1 + ρ := by linarith
  have hden : 0 < (2 * (n : ℝ) + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ) := by positivity
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor
  · have hpos : 0 < (1 + ρ) * ((2 * (n : ℝ) + 2) * τ ^ 2 + σ ^ 2 * (1 + ρ)) := by positivity
    linarith
  · have hpos : 0 < (1 - ρ) * (2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)) := by positivity
    linarith

lemma normalPostPredCondVar_pos {σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (n : ℕ) :
    0 < normalPostPredVar σ ρ τ n * (1 - (normalPostPredRho σ ρ τ n) ^ 2) := by
  have hv := normalPostPredVar_pos hσ hτ hρ1 n
  have hr := abs_normalPostPredRho_lt_one hσ hτ hρ1 hρ2 n
  have hr2 : (normalPostPredRho σ ρ τ n) ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one]; exact hr
  have : 0 < 1 - (normalPostPredRho σ ρ τ n) ^ 2 := sub_pos.mpr hr2
  positivity

/-- Algebraic completion-of-squares verification for the bivariate normal posterior predictive
exponent in Example 3 (lines 593–618, with the corrected
$A_2 = \frac{n+1}{\sigma^2(1+\rho)} + \frac{1}{2\tau^2}$, $C_2$ constant term
$\frac{\mu^2}{2\tau^2}$, and $\rho_1 = -B_3 / (2 A_3)$). -/
theorem normalPred_quadratic_identities {μ σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ x₂ : ℝ) :
    let s1 := normalSumS1 x'
    let s2 := normalSumS2 x'
    let p := normalSumProd x'
    let D := 2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)
    let A2 := (n + 1 : ℝ) / (σ ^ 2 * (1 + ρ)) + 1 / (2 * τ ^ 2)
    let B2 := (x₁ + x₂ + s1) / (σ ^ 2 * (1 + ρ)) + μ / τ ^ 2
    let C2 := (x₁ ^ 2 + x₂ ^ 2 + s2 - 2 * ρ * (x₁ * x₂ + p)) / (2 * σ ^ 2 * (1 - ρ ^ 2)) +
      μ ^ 2 / (2 * τ ^ 2)
    let A3 := 1 / (2 * σ ^ 2 * (1 - ρ ^ 2)) - τ ^ 2 / (2 * σ ^ 2 * (1 + ρ) * D)
    let B3 := -ρ / (σ ^ 2 * (1 - ρ ^ 2)) - τ ^ 2 / (σ ^ 2 * (1 + ρ) * D)
    let C3 := -(τ ^ 2 * s1 + μ * σ ^ 2 * (1 + ρ)) / (σ ^ 2 * (1 + ρ) * D)
    let D3 := (τ ^ 2 * s2 - 2 * ρ * τ ^ 2 * p + μ ^ 2 * σ ^ 2 * (1 - ρ ^ 2)) /
        (2 * τ ^ 2 * σ ^ 2 * (1 - ρ ^ 2)) -
      (τ ^ 2 * s1 + μ * σ ^ 2 * (1 + ρ)) ^ 2 / (2 * τ ^ 2 * σ ^ 2 * (1 + ρ) * D)
    C2 - B2 ^ 2 / (4 * A2) = A3 * x₁ ^ 2 + A3 * x₂ ^ 2 + B3 * x₁ * x₂ + C3 * (x₁ + x₂) + D3 ∧
      normalPostPredRho σ ρ τ n = -B3 / (2 * A3) ∧
      normalPostPredVar σ ρ τ n = 2 * A3 / (4 * A3 ^ 2 - B3 ^ 2) ∧
      normalPostMean μ σ ρ τ n x' = -C3 / (2 * A3 + B3) := by
  dsimp only
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2n1ρ : 0 < 2 * (n : ℝ) + 1 + ρ := by linarith
  have h1ρ2 : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
  have hD : 2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ) ≠ 0 := by positivity
  have hA2 : (n + 1 : ℝ) / (σ ^ 2 * (1 + ρ)) + 1 / (2 * τ ^ 2) ≠ 0 := by positivity
  have h2A3 : 2 * (1 / (2 * σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
      τ ^ 2 / (2 * σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) =
      ((2 * (n : ℝ) + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ)) /
        (σ ^ 2 * ((1 - ρ) * (1 + ρ)) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ))) := by
    field_simp [hσ.ne', hτ.ne', h1ρ.ne', h1mρ.ne', hD]; ring
  have hnegB3 : -(-ρ / (σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
      τ ^ 2 / (σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) =
      ((2 * (n : ℝ) * ρ + 1 + ρ) * τ ^ 2 + ρ * σ ^ 2 * (1 + ρ)) /
        (σ ^ 2 * ((1 - ρ) * (1 + ρ)) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ))) := by
    field_simp [hσ.ne', hτ.ne', h1ρ.ne', h1mρ.ne', hD]; ring
  have h2A3_sub_B3 : 2 * (1 / (2 * σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
      τ ^ 2 / (2 * σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) -
      (-ρ / (σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
        τ ^ 2 / (σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) =
      1 / (σ ^ 2 * (1 - ρ)) := by
    field_simp [hσ.ne', hτ.ne', h1ρ.ne', h1mρ.ne', hD]; ring
  have h2A3_add_B3 : 2 * (1 / (2 * σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
      τ ^ 2 / (2 * σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) +
      (-ρ / (σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
        τ ^ 2 / (σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) =
      (2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)) /
        (σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ))) := by
    field_simp [hσ.ne', hτ.ne', h1ρ.ne', h1mρ.ne', hD]; ring
  rw [h1ρ2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hσ.ne', hτ.ne', h1ρ.ne', h1mρ.ne', hD, hA2]; ring
  · rw [normalPostPredRho_def, hnegB3, h2A3]
    have hden1 : (2 * (n : ℝ) + 1 + ρ) * τ ^ 2 + σ ^ 2 * (1 + ρ) ≠ 0 := by positivity
    field_simp [hσ.ne', h1ρ.ne', h1mρ.ne', hD, hden1]
  · rw [normalPostPredVar_def]
    have hdiffsq : 4 * (1 / (2 * σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
        τ ^ 2 / (2 * σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) ^ 2 -
        (-ρ / (σ ^ 2 * ((1 - ρ) * (1 + ρ))) -
          τ ^ 2 / (σ ^ 2 * (1 + ρ) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)))) ^ 2 =
        (2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)) /
          (σ ^ 4 * ((1 - ρ) * (1 + ρ)) * (2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ))) := by
      have hfac : ∀ u v : ℝ, 4 * u ^ 2 - v ^ 2 = (2 * u - v) * (2 * u + v) := fun u v ↦ by ring
      rw [hfac, h2A3_sub_B3, h2A3_add_B3]
      field_simp [hσ.ne', h1ρ.ne', h1mρ.ne', hD]
    rw [hdiffsq, h2A3]
    have hden2 : 2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ) ≠ 0 := by positivity
    field_simp [hσ.ne', h1ρ.ne', h1mρ.ne', hD, hden2]
  · rw [normalPostMean_def, normalPostVar_def, h2A3_add_B3]
    have hden2 : 2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ) ≠ 0 := by positivity
    have hpost_den : 1 / τ ^ 2 + 2 * (n : ℝ) / (σ ^ 2 * (1 + ρ)) ≠ 0 := by positivity
    field_simp [hσ.ne', hτ.ne', h1ρ.ne', hD, hden2, hpost_den]
    ring

/-- Bayes regression curve
$E_{(R_{n,x'}^*)^R}[\pi_2 \mid \pi_1 = x_1] = (1 - \rho_1) m_1(x') + \rho_1 x_1$
in the bivariate normal conjugate model (Example 3, line 646). -/
@[expose] noncomputable def normalBayesRegression (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ : ℝ) : ℝ :=
  (1 - normalPostPredRho σ ρ τ n) * normalPostMean μ σ ρ τ n x' +
    normalPostPredRho σ ρ τ n * x₁

lemma normalBayesRegression_def (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    normalBayesRegression μ σ ρ τ n x' x₁ =
      (1 - normalPostPredRho σ ρ τ n) * normalPostMean μ σ ρ τ n x' +
        normalPostPredRho σ ρ τ n * x₁ := rfl

/-- Conditional variance $\sigma_1^2 (1 - \rho_1^2)$ as a nonnegative real number. -/
@[expose] noncomputable def normalBayesCondVar (σ ρ τ : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (normalPostPredVar σ ρ τ n * (1 - (normalPostPredRho σ ρ τ n) ^ 2))

lemma coe_normalBayesCondVar {σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (n : ℕ) :
    (normalBayesCondVar σ ρ τ n : ℝ) =
      normalPostPredVar σ ρ τ n * (1 - (normalPostPredRho σ ρ τ n) ^ 2) :=
  Real.coe_toNNReal _ (normalPostPredCondVar_pos hσ hτ hρ1 hρ2 n).le

lemma normalBayesCondVar_ne_zero {σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (n : ℕ) :
    normalBayesCondVar σ ρ τ n ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_normalBayesCondVar hσ hτ hρ1 hρ2 n]
  exact (normalPostPredCondVar_pos hσ hτ hρ1 hρ2 n).ne'

/-- Bayes estimator $\big({R_{n,x'}^*}^R\big)^{\pi_2 \mid \pi_1 = x_1} =
N\big((1 - \rho_1) m_1(x') + \rho_1 x_1, \sigma_1^2(1 - \rho_1^2)\big)$
of the conditional distribution in Example 3 (line 633). -/
@[expose] noncomputable def normalBayesCondDist (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ : ℝ) : Measure ℝ :=
  gaussianReal (normalBayesRegression μ σ ρ τ n x' x₁) (normalBayesCondVar σ ρ τ n)

lemma normalBayesCondDist_def (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    normalBayesCondDist μ σ ρ τ n x' x₁ =
      gaussianReal (normalBayesRegression μ σ ρ τ n x' x₁) (normalBayesCondVar σ ρ τ n) := rfl

lemma isProbabilityMeasure_normalBayesCondDist (μ σ ρ τ : ℝ) (n : ℕ)
    (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    IsProbabilityMeasure (normalBayesCondDist μ σ ρ τ n x' x₁) := by
  rw [normalBayesCondDist_def]; infer_instance

/-- Bayes estimator ${f_{n,x'}^*}^{\pi_2 \mid \pi_1 = x_1}$ of the conditional density
in Example 3 (line 639). -/
@[expose] noncomputable def normalBayesCondDensity (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  gaussianPDFReal (normalBayesRegression μ σ ρ τ n x' x₁) (normalBayesCondVar σ ρ τ n) x₂

lemma normalBayesCondDensity_def (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ x₂ : ℝ) :
    normalBayesCondDensity μ σ ρ τ n x' x₁ x₂ =
      gaussianPDFReal (normalBayesRegression μ σ ρ τ n x' x₁)
        (normalBayesCondVar σ ρ τ n) x₂ := rfl

theorem integral_normalBayesCondDensity_eq_one {μ σ ρ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    ∫ x₂, normalBayesCondDensity μ σ ρ τ n x' x₁ x₂ = 1 :=
  integral_gaussianPDFReal_eq_one _ (normalBayesCondVar_ne_zero hσ hτ hρ1 hρ2 n)

/-- Exact expectation $\int x_2\,d\big({R_{n,x'}^*}^R\big)^{\pi_2 \mid \pi_1 = x_1}(x_2) =
(1 - \rho_1) m_1(x') + \rho_1 x_1$ of the Bayes conditional distribution in Example 3 (line 646). -/
theorem integral_id_normalBayesCondDist (μ σ ρ τ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    ∫ x₂, x₂ ∂(normalBayesCondDist μ σ ρ τ n x' x₁) =
      normalBayesRegression μ σ ρ τ n x' x₁ :=
  integral_id_gaussianReal

end BivariateNormal

end Papers.arxiv_2110_13427
