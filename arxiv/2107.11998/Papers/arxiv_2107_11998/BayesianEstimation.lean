module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar Pathak, Mohd. Arshad, Qazi J.
   Azhad, Mukti Khetan, Arvind Pandey, "A Novel Bivariate Generalized Weibull Distribution with
   Properties and Applications", arXiv:2107.11998 (v1), https://arxiv.org/abs/2107.11998, DOI:
   https://doi.org/10.1080/01966324.2023.2239963. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2107_11998.Estimation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bivariate Generalized Weibull Distribution: Bayesian Estimation and General Entropy Optimality

Formalizes Bayesian estimation under independent Gamma/Beta priors, joint and full conditional
posterior density kernels, general entropy loss optimality (including arbitrary positive scale
factors), and post-burn-in MCMC estimation from Section 6.2 of Pathak, Arshad, Azhad, Khetan, and
Pandey, *"A Novel Bivariate Generalized Weibull Distribution with Properties and Applications"*
(`arXiv:2107.11998v1`) under standard Lean axioms:

* **Prior, joint posterior, and full conditional kernels**:
  independent Gamma/Beta prior measure `bgwPriorMeasure` and density `bgwPriorPDFReal`, exact
  posterior kernel proportionality `bgwLikelihood_mul_bgwPriorPDFReal_eq`, and full conditional
  posterior factorizations (`bgwCondPostA`, `bgwCondPostB₁`, `bgwCondPostB₂`, `bgwCondPostTheta`).
* **General entropy Bayes and MCMC optimality**:
  general entropy loss `genEntropyLoss` nonnegativity and definite-zero characterization, exact
  posterior Bayes estimator `genEntropyBayesEst` unique risk optimality
  (`genEntropyBayesEst_optimal` and positively scaled `genEntropyBayesEst_optimal_scaled`),
  post-burn-in MCMC estimator `genEntropyMcmcEst` empirical loss optimality, and the
  intended-domain witness `estimation_bgw_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Bayesian estimation, full conditional kernels, and general entropy Bayes optimality -/

/-- Independent Gamma/Beta prior measure on $\mathbb{R} \times \mathbb{R} \times \mathbb{R} \times
\mathbb{R}$ assigning $\mathrm{Gamma}(\delta_1, \zeta_1)$ to $a$,
$\mathrm{Gamma}(\delta_2, \zeta_2)$ to $b_1$, $\mathrm{Gamma}(\delta_3, \zeta_3)$ to $b_2$, and
$\mathrm{Beta}(\delta_4, \zeta_4)$ to $\theta$. -/
def bgwPriorMeasure (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) : Measure (ℝ × ℝ × ℝ × ℝ) :=
  (gammaMeasure δ₁ ζ₁).prod
    ((gammaMeasure δ₂ ζ₂).prod ((gammaMeasure δ₃ ζ₃).prod (betaMeasure δ₄ ζ₄)))

/-- Definitional expansion of `bgwPriorMeasure`. -/
theorem bgwPriorMeasure_def (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) :
    bgwPriorMeasure δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ =
      (gammaMeasure δ₁ ζ₁).prod
        ((gammaMeasure δ₂ ζ₂).prod ((gammaMeasure δ₃ ζ₃).prod (betaMeasure δ₄ ζ₄))) := by rfl

/-- `bgwPriorMeasure` is a probability measure whenever all eight hyperparameters are positive. -/
theorem isProbabilityMeasure_bgwPriorMeasure {δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ}
    (hδ₁ : 0 < δ₁) (hζ₁ : 0 < ζ₁) (hδ₂ : 0 < δ₂) (hζ₂ : 0 < ζ₂)
    (hδ₃ : 0 < δ₃) (hζ₃ : 0 < ζ₃) (hδ₄ : 0 < δ₄) (hζ₄ : 0 < ζ₄) :
    IsProbabilityMeasure (bgwPriorMeasure δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄) := by
  have := isProbabilityMeasure_gammaMeasure hδ₁ hζ₁
  have := isProbabilityMeasure_gammaMeasure hδ₂ hζ₂
  have := isProbabilityMeasure_gammaMeasure hδ₃ hζ₃
  have := isProbabilityMeasureBeta hδ₄ hζ₄
  rw [bgwPriorMeasure_def]
  infer_instance

/-- Joint Lebesgue prior density $\pi(a, b_1, b_2, \theta)$ of `bgwPriorMeasure` on
$\mathbb{R}^4$. -/
def bgwPriorPDFReal (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  gammaPDFReal δ₁ ζ₁ p.1 * gammaPDFReal δ₂ ζ₂ p.2.1 *
    gammaPDFReal δ₃ ζ₃ p.2.2.1 * betaPDFReal δ₄ ζ₄ p.2.2.2

/-- Definitional expansion of `bgwPriorPDFReal`. -/
theorem bgwPriorPDFReal_def (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    bgwPriorPDFReal δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ p =
      gammaPDFReal δ₁ ζ₁ p.1 * gammaPDFReal δ₂ ζ₂ p.2.1 *
        gammaPDFReal δ₃ ζ₃ p.2.2.1 * betaPDFReal δ₄ ζ₄ p.2.2.2 := by rfl

/-- Pointwise evaluation of `bgwPriorPDFReal`. -/
@[simp, grind =]
theorem bgwPriorPDFReal_apply (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    bgwPriorPDFReal δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ p =
      gammaPDFReal δ₁ ζ₁ p.1 * gammaPDFReal δ₂ ζ₂ p.2.1 *
        gammaPDFReal δ₃ ζ₃ p.2.2.1 * betaPDFReal δ₄ ζ₄ p.2.2.2 := by rfl

private lemma betaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 hα hβ).le
  · simp [betaPDFReal, hx]

/-- Radon--Nikodym representation of `bgwPriorMeasure` with respect to Lebesgue measure on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
theorem bgwPriorMeasure_eq_volume_withDensity {δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ}
    (hδ₁ : 0 < δ₁) (hζ₁ : 0 < ζ₁) (hδ₂ : 0 < δ₂) (hζ₂ : 0 < ζ₂)
    (hδ₃ : 0 < δ₃) (hζ₃ : 0 < ζ₃) (hδ₄ : 0 < δ₄) (hζ₄ : 0 < ζ₄) :
    bgwPriorMeasure δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ =
      (volume : Measure (ℝ × ℝ × ℝ × ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (bgwPriorPDFReal δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ p)) := by
  have hm₁ : Measurable (gammaPDF δ₁ ζ₁) := (measurable_gammaPDFReal δ₁ ζ₁).ennreal_ofReal
  have hm₂ : Measurable (gammaPDF δ₂ ζ₂) := (measurable_gammaPDFReal δ₂ ζ₂).ennreal_ofReal
  have hm₃ : Measurable (gammaPDF δ₃ ζ₃) := (measurable_gammaPDFReal δ₃ ζ₃).ennreal_ofReal
  have hm₄ : Measurable (betaPDF δ₄ ζ₄) := (measurable_betaPDFReal δ₄ ζ₄).ennreal_ofReal
  have hm₃₄ : Measurable (fun q : ℝ × ℝ ↦ gammaPDF δ₃ ζ₃ q.1 * betaPDF δ₄ ζ₄ q.2) :=
    (hm₃.comp measurable_fst).mul (hm₄.comp measurable_snd)
  have hm₂₃₄ : Measurable
      (fun q : ℝ × ℝ × ℝ ↦ gammaPDF δ₂ ζ₂ q.1 * (gammaPDF δ₃ ζ₃ q.2.1 * betaPDF δ₄ ζ₄ q.2.2)) :=
    (hm₂.comp measurable_fst).mul (hm₃₄.comp measurable_snd)
  rw [bgwPriorMeasure_def, gammaMeasure, gammaMeasure, gammaMeasure, betaMeasure,
    prod_withDensity hm₃ hm₄, prod_withDensity hm₂ hm₃₄, prod_withDensity hm₁ hm₂₃₄,
    ← Measure.volume_eq_prod, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  congr 1
  ext p
  simp only [bgwPriorPDFReal_apply, gammaPDF, betaPDF]
  have h1 := gammaPDFReal_nonneg hδ₁ hζ₁ p.1
  have h2 := gammaPDFReal_nonneg hδ₂ hζ₂ p.2.1
  have h3 := gammaPDFReal_nonneg hδ₃ hζ₃ p.2.2.1
  have h4 := betaPDFReal_nonneg hδ₄ hζ₄ p.2.2.2
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1 h2) h3),
    ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_mul h1, mul_assoc, mul_assoc]

/-- Hyperparameter normalizing constant of the independent Gamma/Beta prior density:
$\frac{\zeta_1^{\delta_1}}{\Gamma(\delta_1)} \frac{\zeta_2^{\delta_2}}{\Gamma(\delta_2)}
\frac{\zeta_3^{\delta_3}}{\Gamma(\delta_3)} \frac{1}{\mathrm{B}(\delta_4, \zeta_4)}$. -/
def bgwPriorNormConst (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) : ℝ :=
  (ζ₁ ^ δ₁ / Real.Gamma δ₁) * (ζ₂ ^ δ₂ / Real.Gamma δ₂) *
    (ζ₃ ^ δ₃ / Real.Gamma δ₃) * (1 / beta δ₄ ζ₄)

/-- Definitional expansion of `bgwPriorNormConst`. -/
theorem bgwPriorNormConst_def (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) :
    bgwPriorNormConst δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ =
      (ζ₁ ^ δ₁ / Real.Gamma δ₁) * (ζ₂ ^ δ₂ / Real.Gamma δ₂) *
        (ζ₃ ^ δ₃ / Real.Gamma δ₃) * (1 / beta δ₄ ζ₄) := by rfl

/-- Strict positivity of `bgwPriorNormConst` for positive prior hyperparameters. -/
theorem bgwPriorNormConst_pos {δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ}
    (hδ₁ : 0 < δ₁) (hζ₁ : 0 < ζ₁) (hδ₂ : 0 < δ₂) (hζ₂ : 0 < ζ₂)
    (hδ₃ : 0 < δ₃) (hζ₃ : 0 < ζ₃) (hδ₄ : 0 < δ₄) (hζ₄ : 0 < ζ₄) :
    0 < bgwPriorNormConst δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ := by
  rw [bgwPriorNormConst_def]
  have hB : 0 < beta δ₄ ζ₄ := beta_pos hδ₄ hζ₄
  positivity

/-- Unnormalized joint posterior density kernel of $(a, b_1, b_2, \theta)$ given sample $z$. -/
def bgwPosteriorKernel {n : ℕ} (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ)
    (z : Fin n → ℝ × ℝ) (a b₁ b₂ θ : ℝ) : ℝ :=
  θ ^ ((n : ℝ) + δ₄ - 1) * a ^ (2 * (n : ℝ) + δ₁ - 1) *
    b₁ ^ ((n : ℝ) + δ₂ - 1) * b₂ ^ ((n : ℝ) + δ₃ - 1) *
    Real.exp (-ζ₁ * a) * Real.exp (-ζ₂ * b₁) * Real.exp (-ζ₃ * b₂) *
    (1 - θ) ^ (ζ₄ - 1) *
    ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
      (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwPosteriorKernel`. -/
theorem bgwPosteriorKernel_def {n : ℕ} (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ)
    (z : Fin n → ℝ × ℝ) (a b₁ b₂ θ : ℝ) :
    bgwPosteriorKernel δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ z a b₁ b₂ θ =
      θ ^ ((n : ℝ) + δ₄ - 1) * a ^ (2 * (n : ℝ) + δ₁ - 1) *
        b₁ ^ ((n : ℝ) + δ₂ - 1) * b₂ ^ ((n : ℝ) + δ₃ - 1) *
        Real.exp (-ζ₁ * a) * Real.exp (-ζ₂ * b₁) * Real.exp (-ζ₃ * b₂) *
        (1 - θ) ^ (ζ₄ - 1) *
        ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
          Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Exact proportionality between `bgwLikelihood * bgwPriorPDFReal` and `bgwPosteriorKernel` on
$\{a > 0, b_1 > 0, b_2 > 0, 0 < \theta < 1\}$ for positive sample configurations, with parameter-
and sample-independent proportionality constant `bgwPriorNormConst`. -/
theorem bgwLikelihood_mul_bgwPriorPDFReal_eq {n : ℕ} {δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ a b₁ b₂ θ : ℝ}
    {z : Fin n → ℝ × ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    bgwLikelihood a b₁ b₂ θ z * bgwPriorPDFReal δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ (a, b₁, b₂, θ) =
      bgwPriorNormConst δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ *
        bgwPosteriorKernel δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ z a b₁ b₂ θ := by
  have hlik : bgwLikelihood a b₁ b₂ θ z =
      (θ ^ n * (a ^ 2) ^ n * b₁ ^ n * b₂ ^ n) *
        ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
          Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by
    rw [bgwLikelihood_apply]
    have hfac : ∀ i : Fin n, bgwPDFReal a b₁ b₂ θ (z i).1 (z i).2 =
        (θ * a ^ 2 * b₁ * b₂) * (((z i).1 * (z i).2) ^ (a - 1) *
          Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) := fun i ↦ by
      rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1.le (hz i).1 (hz i).2,
        Real.mul_rpow (hz i).1.le (hz i).2.le]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprior : bgwPriorPDFReal δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ (a, b₁, b₂, θ) =
      bgwPriorNormConst δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ *
        (a ^ (δ₁ - 1) * b₁ ^ (δ₂ - 1) * b₂ ^ (δ₃ - 1) *
          Real.exp (-ζ₁ * a) * Real.exp (-ζ₂ * b₁) * Real.exp (-ζ₃ * b₂) *
          θ ^ (δ₄ - 1) * (1 - θ) ^ (ζ₄ - 1)) := by
    simp only [bgwPriorPDFReal_apply, bgwPriorNormConst_def, gammaPDFReal, betaPDFReal,
      ha.le, hb₁.le, hb₂.le, hθ0, hθ1, and_self, ↓reduceIte, neg_mul]
    ring
  have hθpow : θ ^ n * θ ^ (δ₄ - 1) = θ ^ ((n : ℝ) + δ₄ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hθ0, add_sub_assoc]
  have hapow : (a ^ 2) ^ n * a ^ (δ₁ - 1) = a ^ (2 * (n : ℝ) + δ₁ - 1) := by
    rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_add ha,
      add_sub_assoc]
  have hb₁pow : b₁ ^ n * b₁ ^ (δ₂ - 1) = b₁ ^ ((n : ℝ) + δ₂ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb₁, add_sub_assoc]
  have hb₂pow : b₂ ^ n * b₂ ^ (δ₃ - 1) = b₂ ^ ((n : ℝ) + δ₃ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb₂, add_sub_assoc]
  rw [hlik, hprior, bgwPosteriorKernel_def, ← hθpow, ← hapow, ← hb₁pow, ← hb₂pow]
  ring

/-- Full conditional posterior kernel for the shape parameter $a$ given
$(b_1, b_2, \theta, z)$. -/
def bgwCondPostA {n : ℕ} (δ₁ ζ₁ : ℝ) (z : Fin n → ℝ × ℝ) (b₁ b₂ θ a : ℝ) : ℝ :=
  a ^ (2 * (n : ℝ) + δ₁ - 1) * Real.exp (-ζ₁ * a) *
    ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
      (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwCondPostA`. -/
theorem bgwCondPostA_def {n : ℕ} (δ₁ ζ₁ : ℝ) (z : Fin n → ℝ × ℝ) (b₁ b₂ θ a : ℝ) :
    bgwCondPostA δ₁ ζ₁ z b₁ b₂ θ a =
      a ^ (2 * (n : ℝ) + δ₁ - 1) * Real.exp (-ζ₁ * a) *
        ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
          Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Full conditional posterior kernel for the first rate parameter $b_1$ given
$(a, b_2, \theta, z)$. -/
def bgwCondPostB₁ {n : ℕ} (δ₂ ζ₂ : ℝ) (z : Fin n → ℝ × ℝ) (a b₂ θ b₁ : ℝ) : ℝ :=
  b₁ ^ ((n : ℝ) + δ₂ - 1) * Real.exp (-ζ₂ * b₁) *
    ∏ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
      (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwCondPostB₁`. -/
theorem bgwCondPostB₁_def {n : ℕ} (δ₂ ζ₂ : ℝ) (z : Fin n → ℝ × ℝ) (a b₂ θ b₁ : ℝ) :
    bgwCondPostB₁ δ₂ ζ₂ z a b₂ θ b₁ =
      b₁ ^ ((n : ℝ) + δ₂ - 1) * Real.exp (-ζ₂ * b₁) *
        ∏ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Full conditional posterior kernel for the second rate parameter $b_2$ given
$(a, b_1, \theta, z)$. -/
def bgwCondPostB₂ {n : ℕ} (δ₃ ζ₃ : ℝ) (z : Fin n → ℝ × ℝ) (a b₁ θ b₂ : ℝ) : ℝ :=
  b₂ ^ ((n : ℝ) + δ₃ - 1) * Real.exp (-ζ₃ * b₂) *
    ∏ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
      (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwCondPostB₂`. -/
theorem bgwCondPostB₂_def {n : ℕ} (δ₃ ζ₃ : ℝ) (z : Fin n → ℝ × ℝ) (a b₁ θ b₂ : ℝ) :
    bgwCondPostB₂ δ₃ ζ₃ z a b₁ θ b₂ =
      b₂ ^ ((n : ℝ) + δ₃ - 1) * Real.exp (-ζ₃ * b₂) *
        ∏ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Full conditional posterior kernel for the dependence parameter $\theta$ given
$(a, b_1, b_2, z)$. -/
def bgwCondPostTheta {n : ℕ} (δ₄ ζ₄ : ℝ) (z : Fin n → ℝ × ℝ) (a b₁ b₂ θ : ℝ) : ℝ :=
  θ ^ ((n : ℝ) + δ₄ - 1) * (1 - θ) ^ (ζ₄ - 1) *
    ∏ i : Fin n, (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwCondPostTheta`. -/
theorem bgwCondPostTheta_def {n : ℕ} (δ₄ ζ₄ : ℝ) (z : Fin n → ℝ × ℝ) (a b₁ b₂ θ : ℝ) :
    bgwCondPostTheta δ₄ ζ₄ z a b₁ b₂ θ =
      θ ^ ((n : ℝ) + δ₄ - 1) * (1 - θ) ^ (ζ₄ - 1) *
        ∏ i : Fin n, (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Exact full-conditional factorization of `bgwPosteriorKernel` with respect to $a$, separating a
strictly positive factor independent of $a$. -/
theorem bgwPosteriorKernel_eq_mul_bgwCondPostA {n : ℕ}
    (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) (z : Fin n → ℝ × ℝ) {b₁ b₂ θ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let c := θ ^ ((n : ℝ) + δ₄ - 1) * b₁ ^ ((n : ℝ) + δ₂ - 1) * b₂ ^ ((n : ℝ) + δ₃ - 1) *
      Real.exp (-ζ₂ * b₁) * Real.exp (-ζ₃ * b₂) * (1 - θ) ^ (ζ₄ - 1)
    0 < c ∧ ∀ a, bgwPosteriorKernel δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ z a b₁ b₂ θ =
      c * bgwCondPostA δ₁ ζ₁ z b₁ b₂ θ a := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine ⟨by positivity, fun a ↦ ?_⟩
  rw [bgwPosteriorKernel_def, bgwCondPostA_def]
  ring

/-- Exact full-conditional factorization of `bgwPosteriorKernel` with respect to $b_1$, separating
a strictly positive factor independent of $b_1$. -/
theorem bgwPosteriorKernel_eq_mul_bgwCondPostB₁ {n : ℕ}
    (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) {z : Fin n → ℝ × ℝ} {a b₂ θ : ℝ}
    (ha : 0 < a) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    let c := θ ^ ((n : ℝ) + δ₄ - 1) * a ^ (2 * (n : ℝ) + δ₁ - 1) * b₂ ^ ((n : ℝ) + δ₃ - 1) *
      Real.exp (-ζ₁ * a) * Real.exp (-ζ₃ * b₂) * (1 - θ) ^ (ζ₄ - 1) *
      ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1)
    0 < c ∧ ∀ b₁, bgwPosteriorKernel δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ z a b₁ b₂ θ =
      c * bgwCondPostB₁ δ₂ ζ₂ z a b₂ θ b₁ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hprod : 0 < ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mul_pos (hz i).1 (hz i).2) (a - 1)
  refine ⟨by positivity, fun b₁ ↦ ?_⟩
  rw [bgwPosteriorKernel_def, bgwCondPostB₁_def]
  have hp : (∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
      (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) =
      (∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1)) *
        ∏ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hp]; ring

/-- Exact full-conditional factorization of `bgwPosteriorKernel` with respect to $b_2$, separating
a strictly positive factor independent of $b_2$. -/
theorem bgwPosteriorKernel_eq_mul_bgwCondPostB₂ {n : ℕ}
    (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) {z : Fin n → ℝ × ℝ} {a b₁ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    let c := θ ^ ((n : ℝ) + δ₄ - 1) * a ^ (2 * (n : ℝ) + δ₁ - 1) * b₁ ^ ((n : ℝ) + δ₂ - 1) *
      Real.exp (-ζ₁ * a) * Real.exp (-ζ₂ * b₁) * (1 - θ) ^ (ζ₄ - 1) *
      ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1)
    0 < c ∧ ∀ b₂, bgwPosteriorKernel δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ z a b₁ b₂ θ =
      c * bgwCondPostB₂ δ₃ ζ₃ z a b₁ θ b₂ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hprod : 0 < ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mul_pos (hz i).1 (hz i).2) (a - 1)
  refine ⟨by positivity, fun b₂ ↦ ?_⟩
  rw [bgwPosteriorKernel_def, bgwCondPostB₂_def]
  have hp : (∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
      (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) =
      (∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1)) *
        ∏ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hp]; ring

/-- Exact full-conditional factorization of `bgwPosteriorKernel` with respect to $\theta$,
separating a strictly positive factor independent of $\theta$. -/
theorem bgwPosteriorKernel_eq_mul_bgwCondPostTheta {n : ℕ}
    (δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ : ℝ) {z : Fin n → ℝ × ℝ} {a b₁ b₂ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    let c := a ^ (2 * (n : ℝ) + δ₁ - 1) * b₁ ^ ((n : ℝ) + δ₂ - 1) * b₂ ^ ((n : ℝ) + δ₃ - 1) *
      Real.exp (-ζ₁ * a) * Real.exp (-ζ₂ * b₁) * Real.exp (-ζ₃ * b₂) *
      ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)
    0 < c ∧ ∀ θ, bgwPosteriorKernel δ₁ ζ₁ δ₂ ζ₂ δ₃ ζ₃ δ₄ ζ₄ z a b₁ b₂ θ =
      c * bgwCondPostTheta δ₄ ζ₄ z a b₁ b₂ θ := by
  have hprod : 0 < ∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) :=
    Finset.prod_pos fun i _ ↦ mul_pos
      (Real.rpow_pos_of_pos (mul_pos (hz i).1 (hz i).2) (a - 1)) (Real.exp_pos _)
  refine ⟨by positivity, fun θ ↦ ?_⟩
  rw [bgwPosteriorKernel_def, bgwCondPostTheta_def]
  have hp : (∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) *
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
      (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) =
      (∏ i : Fin n, ((z i).1 * (z i).2) ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) *
        ∏ i : Fin n, (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hp]; ring

/-- Asymmetric general entropy loss function
$\ell_c(\delta, \lambda) = (\delta / \lambda)^c - c \ln(\delta / \lambda) - 1$. -/
def genEntropyLoss (c δ lam : ℝ) : ℝ :=
  (δ / lam) ^ c - c * Real.log (δ / lam) - 1

/-- Definitional expansion of `genEntropyLoss`. -/
theorem genEntropyLoss_def (c δ lam : ℝ) :
    genEntropyLoss c δ lam = (δ / lam) ^ c - c * Real.log (δ / lam) - 1 := by rfl

/-- Pointwise evaluation of `genEntropyLoss`. -/
@[simp, grind =]
theorem genEntropyLoss_apply (c δ lam : ℝ) :
    genEntropyLoss c δ lam = (δ / lam) ^ c - c * Real.log (δ / lam) - 1 := by rfl

/-- Nonnegativity of `genEntropyLoss` on $(0, \infty)^2$ for all real shape parameters $c$. -/
theorem genEntropyLoss_nonneg {δ lam : ℝ} (c : ℝ) (hδ : 0 < δ) (hlam : 0 < lam) :
    0 ≤ genEntropyLoss c δ lam := by
  have hdiv : 0 < δ / lam := div_pos hδ hlam
  rw [genEntropyLoss_apply, Real.rpow_def_of_pos hdiv, mul_comm (Real.log (δ / lam)) c]
  linarith [Real.add_one_le_exp (c * Real.log (δ / lam))]

/-- Definite-zero characterization of `genEntropyLoss`: for $c \ne 0$ and $\delta, \lambda > 0$,
$\ell_c(\delta, \lambda) = 0$ if and only if $\delta = \lambda$. -/
theorem genEntropyLoss_eq_zero_iff {c δ lam : ℝ} (hc : c ≠ 0) (hδ : 0 < δ) (hlam : 0 < lam) :
    genEntropyLoss c δ lam = 0 ↔ δ = lam := by
  have hdiv : 0 < δ / lam := div_pos hδ hlam
  constructor
  · intro h0
    rw [genEntropyLoss_apply, Real.rpow_def_of_pos hdiv, mul_comm (Real.log (δ / lam)) c] at h0
    have hcx : c * Real.log (δ / lam) = 0 := by
      by_contra hne
      linarith [Real.add_one_lt_exp hne]
    have hlog : Real.log (δ / lam) = 0 := (mul_eq_zero.mp hcx).resolve_left hc
    have hone : δ / lam = 1 := by
      have := congr_arg Real.exp hlog
      rwa [Real.exp_log hdiv, Real.exp_zero] at this
    exact (div_eq_one_iff_eq hlam.ne').mp hone
  · rintro rfl
    rw [genEntropyLoss_apply, div_self hδ.ne', Real.one_rpow, Real.log_one, mul_zero]
    ring

/-- General entropy Bayes estimator $\delta_{\mathrm{GE}} = (\mathbb{E}[\lambda^{-c}])^{-1/c}$
with respect to a posterior probability law $\mu$ on $\mathbb{R}$. -/
def genEntropyBayesEst (c : ℝ) (μ : Measure ℝ) : ℝ :=
  (∫ lam, lam ^ (-c) ∂μ) ^ (-1 / c)

/-- Definitional expansion of `genEntropyBayesEst`. -/
theorem genEntropyBayesEst_def (c : ℝ) (μ : Measure ℝ) :
    genEntropyBayesEst c μ = (∫ lam, lam ^ (-c) ∂μ) ^ (-1 / c) := by rfl

/-- Bochner integrability of `genEntropyLoss c δ` under any probability law $\mu$ supported on
$(0, \infty)$ with integrable $\lambda^{-c}$ and $\ln \lambda$. -/
theorem integrable_genEntropyLoss {c δ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ lam ∂μ, 0 < lam)
    (hint_pow : Integrable (fun lam ↦ lam ^ (-c)) μ)
    (hint_log : Integrable Real.log μ) (hδ : 0 < δ) :
    Integrable (fun lam ↦ genEntropyLoss c δ lam) μ := by
  have hlin : Integrable
      (fun lam ↦ δ ^ c * lam ^ (-c) - c * (Real.log δ - Real.log lam) - 1) μ :=
    ((hint_pow.const_mul (δ ^ c)).sub
      (((integrable_const (Real.log δ)).sub hint_log).const_mul c)).sub (integrable_const 1)
  refine hlin.congr ?_
  filter_upwards [hsupp] with lam hlam
  rw [genEntropyLoss_apply, Real.log_div hδ.ne' hlam.ne',
    Real.div_rpow hδ.le hlam.le, Real.rpow_neg hlam.le, div_eq_mul_inv]

/-- Strict positivity of `genEntropyBayesEst` for any probability measure $\mu$ supported on
$(0, \infty)$ with integrable $\lambda^{-c}$. -/
theorem genEntropyBayesEst_pos {c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ lam ∂μ, 0 < lam)
    (hint_pow : Integrable (fun lam ↦ lam ^ (-c)) μ) :
    0 < genEntropyBayesEst c μ := by
  have hnn : 0 ≤ᵐ[μ] fun lam : ℝ ↦ lam ^ (-c) := by
    filter_upwards [hsupp] with lam hlam using (Real.rpow_pos_of_pos hlam (-c)).le
  have hI_nonneg : 0 ≤ ∫ lam, lam ^ (-c) ∂μ := integral_nonneg_of_ae hnn
  have hI_ne : ∫ lam, lam ^ (-c) ∂μ ≠ 0 := by
    intro hzero
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_pow).mp hzero
    have hfalse : ∀ᵐ _lam ∂μ, False := by
      filter_upwards [hsupp, hae0] with lam hlam h0
      exact (Real.rpow_pos_of_pos hlam (-c)).ne' h0
    have huniv : μ Set.univ = 0 := by simpa using ae_iff.mp hfalse
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  rw [genEntropyBayesEst_def]
  exact Real.rpow_pos_of_pos (hI_nonneg.lt_of_ne' hI_ne) (-1 / c)

/-- Exact posterior excess-risk identity under general entropy loss: for any probability law $\mu$
supported on $(0, \infty)$, the posterior risk excess of $\delta > 0$ over
$\delta^* = \mathrm{genEntropyBayesEst}\,c\,\mu$ equals $\ell_c(\delta, \delta^*)$. -/
theorem integral_genEntropyLoss_sub_bayesEst_eq {c δ : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hc : c ≠ 0) (hsupp : ∀ᵐ lam ∂μ, 0 < lam)
    (hint_pow : Integrable (fun lam ↦ lam ^ (-c)) μ)
    (hint_log : Integrable Real.log μ) (hδ : 0 < δ) :
    (∫ lam, genEntropyLoss c δ lam ∂μ) -
      (∫ lam, genEntropyLoss c (genEntropyBayesEst c μ) lam ∂μ) =
      genEntropyLoss c δ (genEntropyBayesEst c μ) := by
  set δStar := genEntropyBayesEst c μ
  have hδStar : 0 < δStar := genEntropyBayesEst_pos hsupp hint_pow
  have hint1 := integrable_genEntropyLoss hsupp hint_pow hint_log hδ
  have hint2 := integrable_genEntropyLoss hsupp hint_pow hint_log hδStar
  rw [← integral_sub hint1 hint2]
  have hcongr : (fun lam ↦ genEntropyLoss c δ lam - genEntropyLoss c δStar lam) =ᵐ[μ]
      fun lam ↦ (δ ^ c - δStar ^ c) * lam ^ (-c) - c * Real.log (δ / δStar) := by
    filter_upwards [hsupp] with lam hlam
    rw [genEntropyLoss_apply, genEntropyLoss_apply,
      Real.log_div hδ.ne' hlam.ne', Real.log_div hδStar.ne' hlam.ne',
      Real.log_div hδ.ne' hδStar.ne',
      Real.div_rpow hδ.le hlam.le, Real.div_rpow hδStar.le hlam.le,
      Real.rpow_neg hlam.le, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [integral_congr_ae hcongr,
    integral_sub (hint_pow.const_mul (δ ^ c - δStar ^ c)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  set I := ∫ lam, lam ^ (-c) ∂μ
  have hnn : 0 ≤ᵐ[μ] fun lam : ℝ ↦ lam ^ (-c) := by
    filter_upwards [hsupp] with lam hlam using (Real.rpow_pos_of_pos hlam (-c)).le
  have hI_nonneg : 0 ≤ I := integral_nonneg_of_ae hnn
  have hI_ne : I ≠ 0 := by
    intro h0
    have hpos := hδStar
    rw [show δStar = I ^ (-1 / c) from rfl, h0,
      Real.zero_rpow (div_ne_zero (by norm_num) hc)] at hpos
    exact lt_irrefl 0 hpos
  have hI_pos : 0 < I := hI_nonneg.lt_of_ne' hI_ne
  have hδStar_pow : δStar ^ c = I⁻¹ := by
    dsimp only [δStar]
    rw [genEntropyBayesEst_def, ← Real.rpow_mul hI_pos.le,
      show -1 / c * c = -1 by field_simp [hc], Real.rpow_neg_one]
  have hI_eq : I = (δStar ^ c)⁻¹ := by rw [hδStar_pow, inv_inv]
  have hId : (δ ^ c - δStar ^ c) * I = (δ / δStar) ^ c - 1 := by
    rw [sub_mul, hI_eq, mul_inv_cancel₀ (Real.rpow_pos_of_pos hδStar c).ne',
      ← div_eq_mul_inv, ← Real.div_rpow hδ.le hδStar.le]
  rw [hId, genEntropyLoss_apply]
  ring

/-- Unique posterior Bayes risk optimality of `genEntropyBayesEst c μ` over $(0, \infty)$ under
general entropy loss for $c \ne 0$. -/
theorem genEntropyBayesEst_optimal {c δ : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hc : c ≠ 0) (hsupp : ∀ᵐ lam ∂μ, 0 < lam)
    (hint_pow : Integrable (fun lam ↦ lam ^ (-c)) μ)
    (hint_log : Integrable Real.log μ) (hδ : 0 < δ) :
    (∫ lam, genEntropyLoss c (genEntropyBayesEst c μ) lam ∂μ ≤
      ∫ lam, genEntropyLoss c δ lam ∂μ) ∧
      ((∫ lam, genEntropyLoss c δ lam ∂μ =
        ∫ lam, genEntropyLoss c (genEntropyBayesEst c μ) lam ∂μ) ↔
        δ = genEntropyBayesEst c μ) := by
  have hδStar : 0 < genEntropyBayesEst c μ := genEntropyBayesEst_pos hsupp hint_pow
  have hdiff := integral_genEntropyLoss_sub_bayesEst_eq hc hsupp hint_pow hint_log hδ
  refine ⟨by linarith [genEntropyLoss_nonneg c hδ hδStar], ?_⟩
  rw [← sub_eq_zero, hdiff]
  exact genEntropyLoss_eq_zero_iff hc hδ hδStar

/-- Unique posterior Bayes risk optimality of `genEntropyBayesEst c μ` over $(0, \infty)$ under
any positively scaled general entropy loss $k \bigl((\delta / \lambda)^c -
c \ln(\delta / \lambda) - 1\bigr)$ for $k > 0$ and $c \ne 0$. -/
theorem genEntropyBayesEst_optimal_scaled {k c δ : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hk : 0 < k) (hc : c ≠ 0) (hsupp : ∀ᵐ lam ∂μ, 0 < lam)
    (hint_pow : Integrable (fun lam ↦ lam ^ (-c)) μ)
    (hint_log : Integrable Real.log μ) (hδ : 0 < δ) :
    (∫ lam, k * ((genEntropyBayesEst c μ / lam) ^ c -
        c * Real.log (genEntropyBayesEst c μ / lam) - 1) ∂μ ≤
      ∫ lam, k * ((δ / lam) ^ c - c * Real.log (δ / lam) - 1) ∂μ) ∧
      ((∫ lam, k * ((δ / lam) ^ c - c * Real.log (δ / lam) - 1) ∂μ =
        ∫ lam, k * ((genEntropyBayesEst c μ / lam) ^ c -
          c * Real.log (genEntropyBayesEst c μ / lam) - 1) ∂μ) ↔
        δ = genEntropyBayesEst c μ) := by
  have hopt := genEntropyBayesEst_optimal hc hsupp hint_pow hint_log hδ
  simp only [← genEntropyLoss_apply, integral_const_mul]
  exact ⟨mul_le_mul_of_nonneg_left hopt.1 hk.le,
    (mul_right_inj' hk.ne').trans hopt.2⟩

/-- Post-burn-in MCMC general-entropy Bayes estimator
$\delta_{\mathrm{BE}} = \bigl(\frac{1}{M} \sum_{j=1}^M (\delta^{(j)})^{-c}\bigr)^{-1/c}$ for
$M = T - N$ retained positive draws. -/
def genEntropyMcmcEst {M : ℕ} (c : ℝ) (draws : Fin M → ℝ) : ℝ :=
  ((1 / (M : ℝ)) * ∑ j : Fin M, (draws j) ^ (-c)) ^ (-1 / c)

/-- Definitional expansion of `genEntropyMcmcEst`. -/
theorem genEntropyMcmcEst_def {M : ℕ} (c : ℝ) (draws : Fin M → ℝ) :
    genEntropyMcmcEst c draws =
      ((1 / (M : ℝ)) * ∑ j : Fin M, (draws j) ^ (-c)) ^ (-1 / c) := by rfl

/-- Strict positivity of `genEntropyMcmcEst` for $M > 0$ positive MCMC draws. -/
theorem genEntropyMcmcEst_pos {M : ℕ} {c : ℝ} {draws : Fin M → ℝ}
    (hM : 0 < M) (hdraws : ∀ j, 0 < draws j) :
    0 < genEntropyMcmcEst c draws := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hsum : 0 < ∑ j : Fin M, (draws j) ^ (-c) :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hdraws j) (-c)) Finset.univ_nonempty
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [genEntropyMcmcEst_def]
  exact Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr hM_pos) hsum) (-1 / c)

/-- Unique empirical post-burn-in average general-entropy loss optimality of `genEntropyMcmcEst`
over $\delta > 0$ for $c \ne 0$ and $M > 0$ positive MCMC draws. -/
theorem genEntropyMcmcEst_optimal {M : ℕ} {c δ : ℝ} {draws : Fin M → ℝ}
    (hc : c ≠ 0) (hM : 0 < M) (hdraws : ∀ j, 0 < draws j) (hδ : 0 < δ) :
    ((1 / (M : ℝ)) * ∑ j : Fin M, genEntropyLoss c (genEntropyMcmcEst c draws) (draws j) ≤
      (1 / (M : ℝ)) * ∑ j : Fin M, genEntropyLoss c δ (draws j)) ∧
      (((1 / (M : ℝ)) * ∑ j : Fin M, genEntropyLoss c δ (draws j) =
        (1 / (M : ℝ)) * ∑ j : Fin M, genEntropyLoss c (genEntropyMcmcEst c draws) (draws j)) ↔
        δ = genEntropyMcmcEst c draws) := by
  set δHat := genEntropyMcmcEst c draws
  have hδHat : 0 < δHat := genEntropyMcmcEst_pos hM hdraws
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  set A : ℝ := (1 / (M : ℝ)) * ∑ j : Fin M, (draws j) ^ (-c)
  have hA_pos : 0 < A := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    exact mul_pos (one_div_pos.mpr hM_pos)
      (Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hdraws j) (-c)) Finset.univ_nonempty)
  have hδHat_pow : δHat ^ c = A⁻¹ := by
    dsimp only [δHat]
    rw [genEntropyMcmcEst_def, ← Real.rpow_mul hA_pos.le,
      show -1 / c * c = -1 by field_simp [hc], Real.rpow_neg_one]
  have hterm : ∀ j : Fin M,
      genEntropyLoss c δ (draws j) - genEntropyLoss c δHat (draws j) =
        (δ ^ c - δHat ^ c) * (draws j) ^ (-c) - c * Real.log (δ / δHat) := fun j ↦ by
    have hj := hdraws j
    rw [genEntropyLoss_apply, genEntropyLoss_apply,
      Real.log_div hδ.ne' hj.ne', Real.log_div hδHat.ne' hj.ne',
      Real.log_div hδ.ne' hδHat.ne',
      Real.div_rpow hδ.le hj.le, Real.div_rpow hδHat.le hj.le,
      Real.rpow_neg hj.le, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hA_eq : A = (δHat ^ c)⁻¹ := by rw [hδHat_pow, inv_inv]
  have hexcess :
      (1 / (M : ℝ)) * (∑ j : Fin M, genEntropyLoss c δ (draws j)) -
        (1 / (M : ℝ)) * (∑ j : Fin M, genEntropyLoss c δHat (draws j)) =
        genEntropyLoss c δ δHat := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hId : (1 / (M : ℝ)) * ((δ ^ c - δHat ^ c) * ∑ j : Fin M, (draws j) ^ (-c)) =
        (δ / δHat) ^ c - 1 := by
      calc
        (1 / (M : ℝ)) * ((δ ^ c - δHat ^ c) * ∑ j : Fin M, (draws j) ^ (-c))
            = (δ ^ c - δHat ^ c) * A := by dsimp only [A]; ring
        _ = δ ^ c * A - δHat ^ c * A := sub_mul _ _ _
        _ = (δ / δHat) ^ c - 1 := by
            rw [hA_eq, mul_inv_cancel₀ (Real.rpow_pos_of_pos hδHat c).ne',
              ← div_eq_mul_inv, ← Real.div_rpow hδ.le hδHat.le]
    rw [mul_sub, hId, genEntropyLoss_apply]
    field_simp [hM_pos.ne']
    ring
  refine ⟨by linarith [genEntropyLoss_nonneg c hδ hδHat], ?_⟩
  rw [← sub_eq_zero, hexcess]
  exact genEntropyLoss_eq_zero_iff hc hδ hδHat

/-! ### 2. Intended-domain estimation and Bayesian witness -/

private lemma le_exp_sub_exp_neg_div_two {t : ℝ} (ht : 0 ≤ t) :
    t ≤ Real.exp (t / 2) - Real.exp (-(t / 2)) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
  have hcont : ContinuousOn g (Set.Ici 0) :=
    ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
      (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt g (Real.exp u + Real.exp (-u) - 2) (interior (Set.Ici (0 : ℝ))) u :=
    fun u _ ↦ by
      have hd := ((Real.hasDerivAt_exp u).sub
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).sub
        ((hasDerivAt_id u).const_mul 2)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv fun u _ ↦ by
      linarith [Real.add_one_le_exp u, Real.add_one_le_exp (-u)]
  have h0 : g 0 ≤ g (t / 2) :=
    hmono Set.self_mem_Ici (div_nonneg ht zero_le_two) (div_nonneg ht zero_le_two)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

private lemma exp_neg_div_one_sub_exp_neg_sq_le {Z : ℝ} (hZ : 0 < Z) :
    Real.exp (-Z) / (1 - Real.exp (-Z)) ^ 2 ≤ 1 / Z ^ 2 := by
  have hdiff_ge : Z ≤ Real.exp (Z / 2) - Real.exp (-(Z / 2)) :=
    le_exp_sub_exp_neg_div_two hZ.le
  have hsq : Z ^ 2 ≤ (Real.exp (Z / 2) - Real.exp (-(Z / 2))) ^ 2 := by nlinarith
  have hfac : 1 - Real.exp (-Z) =
      (Real.exp (Z / 2) - Real.exp (-(Z / 2))) * Real.exp (-(Z / 2)) := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    have h1 : Z / 2 + -(Z / 2) = 0 := by ring
    have h2 : -(Z / 2) + -(Z / 2) = -Z := by ring
    rw [h1, h2, Real.exp_zero]
  have hid : (1 - Real.exp (-Z)) ^ 2 =
      (Real.exp (Z / 2) - Real.exp (-(Z / 2))) ^ 2 * Real.exp (-Z) := by
    rw [hfac, mul_pow, sq (Real.exp (-(Z / 2))), ← Real.exp_add]
    congr 2; ring
  have hden_pos : 0 < 1 - Real.exp (-Z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hZ))
  rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) (sq_pos_of_pos hZ), one_mul, hid,
    mul_comm (Real.exp (-Z))]
  exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private lemma bgwPDFReal_le_inv_Z_sq {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    bgwPDFReal a b₁ b₂ θ x y ≤
      a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) / (bgwZ a b₁ b₂ x y) ^ 2 := by
  rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy]
  set Z := bgwZ a b₁ b₂ x y
  have hZ : 0 < Z := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
  have hexp_lt : Real.exp (-Z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hZ)
  have h1e_pos : 0 < 1 - Real.exp (-Z) := sub_pos.mpr hexp_lt
  have h1e_le : 1 - Real.exp (-Z) ≤ 1 := by linarith [Real.exp_pos (-Z)]
  have hpow_le : (1 - Real.exp (-Z)) ^ (θ - 2) ≤ ((1 - Real.exp (-Z)) ^ 2)⁻¹ := by
    have hsplit : (1 - Real.exp (-Z)) ^ (θ - 2) =
        (1 - Real.exp (-Z)) ^ θ * (1 - Real.exp (-Z)) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add h1e_pos, ← sub_eq_add_neg]
    have hθ_le : (1 - Real.exp (-Z)) ^ θ ≤ 1 := Real.rpow_le_one h1e_pos.le h1e_le hθ0.le
    have hneg2 : (1 - Real.exp (-Z)) ^ (-(2 : ℝ)) = ((1 - Real.exp (-Z)) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h1e_pos.le, Real.rpow_two]
    rw [hsplit, hneg2]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) hθ_le
  have h1θe_pos : 0 < 1 - θ * Real.exp (-Z) := by nlinarith [Real.exp_pos (-Z)]
  have h1θe_le : 1 - θ * Real.exp (-Z) ≤ 1 := by nlinarith [Real.exp_pos (-Z)]
  have hpre_nn : 0 ≤ a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-Z) := by
    positivity
  calc
    θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-Z) *
          (1 - Real.exp (-Z)) ^ (θ - 2) * (1 - θ * Real.exp (-Z))
        ≤ 1 * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-Z) *
            ((1 - Real.exp (-Z)) ^ 2)⁻¹ * 1 := by
          have h1 : θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-Z) ≤
              1 * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-Z) := by
            nlinarith
          have h2 : θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-Z) *
              (1 - Real.exp (-Z)) ^ (θ - 2) ≤
              (1 * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-Z)) *
                ((1 - Real.exp (-Z)) ^ 2)⁻¹ :=
            mul_le_mul h1 hpow_le (Real.rpow_pos_of_pos h1e_pos _).le (by positivity)
          exact mul_le_mul h2 h1θe_le h1θe_pos.le (by positivity)
    _ = a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) *
          (Real.exp (-Z) / (1 - Real.exp (-Z)) ^ 2) := by ring
    _ ≤ a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * (1 / Z ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_neg_div_one_sub_exp_neg_sq_le hZ) (by positivity)
    _ = a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) / Z ^ 2 := by ring

private lemma bddAbove_bgwLogLikelihood_swapSample :
    let z : Fin 2 → ℝ × ℝ := ![(1, 2), (2, 1)]
    BddAbove ((fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) ''
      bgwParamSet) := by
  intro z
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log (6 / (2 * Real.log 2) ^ 4), ?_⟩
  rintro y ⟨⟨a, b₁, b₂, θ⟩, hp, rfl⟩
  rw [mem_bgwParamSet_iff] at hp
  rcases hp with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
  dsimp only at ha hb₁ hb₂ hθ0 hθ1 ⊢
  have hz : ∀ i : Fin 2, 0 < (z i).1 ∧ 0 < (z i).2 := by
    intro i; fin_cases i <;> simp [z]
  have hlik_eq := log_bgwLikelihood_eq ha hb₁ hb₂ hθ0 hθ1 hz
  rw [← hlik_eq.2]
  refine Real.log_le_log hlik_eq.1 ?_
  have hprod : bgwLikelihood a b₁ b₂ θ z =
      bgwPDFReal a b₁ b₂ θ 1 2 * bgwPDFReal a b₁ b₂ θ 2 1 := by
    rw [bgwLikelihood_apply, Fin.prod_univ_two]; rfl
  have h2a_pos : 0 < (2 : ℝ) ^ a := by positivity
  have h2am1 : (2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ a / 2 := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  have hZ0 : b₂ * (2 : ℝ) ^ a < bgwZ a b₁ b₂ 1 2 := by
    rw [bgwZ_apply, Real.one_rpow, mul_one]; linarith
  have hZ1 : b₁ * (2 : ℝ) ^ a < bgwZ a b₁ b₂ 2 1 := by
    rw [bgwZ_apply, Real.one_rpow, mul_one]; linarith
  have hp0 : bgwPDFReal a b₁ b₂ θ 1 2 ≤ a ^ 2 * b₁ / (2 * b₂ * (2 : ℝ) ^ a) := by
    have h1 := bgwPDFReal_le_inv_Z_sq ha hb₁ hb₂ hθ0 hθ1 one_pos two_pos
    rw [Real.one_rpow, mul_one, h2am1] at h1
    have hZsq : (b₂ * (2 : ℝ) ^ a) ^ 2 ≤ (bgwZ a b₁ b₂ 1 2) ^ 2 := by
      have : 0 < b₂ * (2 : ℝ) ^ a := mul_pos hb₂ h2a_pos
      nlinarith
    have h2 : a ^ 2 * b₁ * b₂ * ((2 : ℝ) ^ a / 2) / (bgwZ a b₁ b₂ 1 2) ^ 2 ≤
        a ^ 2 * b₁ * b₂ * ((2 : ℝ) ^ a / 2) / (b₂ * (2 : ℝ) ^ a) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (mul_pos hb₂ h2a_pos)) hZsq
    have h3 : a ^ 2 * b₁ * b₂ * ((2 : ℝ) ^ a / 2) / (b₂ * (2 : ℝ) ^ a) ^ 2 =
        a ^ 2 * b₁ / (2 * b₂ * (2 : ℝ) ^ a) := by
      field_simp [hb₂.ne', h2a_pos.ne']
    exact h1.trans (h2.trans_eq h3)
  have hp1 : bgwPDFReal a b₁ b₂ θ 2 1 ≤ a ^ 2 * b₂ / (2 * b₁ * (2 : ℝ) ^ a) := by
    have h1 := bgwPDFReal_le_inv_Z_sq ha hb₁ hb₂ hθ0 hθ1 two_pos one_pos
    rw [Real.one_rpow, mul_one, h2am1] at h1
    have hZsq : (b₁ * (2 : ℝ) ^ a) ^ 2 ≤ (bgwZ a b₁ b₂ 2 1) ^ 2 := by
      have : 0 < b₁ * (2 : ℝ) ^ a := mul_pos hb₁ h2a_pos
      nlinarith
    have h2 : a ^ 2 * b₁ * b₂ * ((2 : ℝ) ^ a / 2) / (bgwZ a b₁ b₂ 2 1) ^ 2 ≤
        a ^ 2 * b₁ * b₂ * ((2 : ℝ) ^ a / 2) / (b₁ * (2 : ℝ) ^ a) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (mul_pos hb₁ h2a_pos)) hZsq
    have h3 : a ^ 2 * b₁ * b₂ * ((2 : ℝ) ^ a / 2) / (b₁ * (2 : ℝ) ^ a) ^ 2 =
        a ^ 2 * b₂ / (2 * b₁ * (2 : ℝ) ^ a) := by
      field_simp [hb₁.ne', h2a_pos.ne']
    exact h1.trans (h2.trans_eq h3)
  have hmul : bgwPDFReal a b₁ b₂ θ 1 2 * bgwPDFReal a b₁ b₂ θ 2 1 ≤
      a ^ 4 / (4 * ((2 : ℝ) ^ a) ^ 2) := by
    have h1 := mul_le_mul hp0 hp1 (bgwPDFReal_nonneg _ _ _ _ _ _) (by positivity)
    have h2 : (a ^ 2 * b₁ / (2 * b₂ * (2 : ℝ) ^ a)) * (a ^ 2 * b₂ / (2 * b₁ * (2 : ℝ) ^ a)) =
        a ^ 4 / (4 * ((2 : ℝ) ^ a) ^ 2) := by
      field_simp [hb₁.ne', hb₂.ne', h2a_pos.ne']; ring
    exact h1.trans_eq h2
  have hexp_eq : ((2 : ℝ) ^ a) ^ 2 = Real.exp (2 * Real.log 2 * a) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have ht_bound : (2 * Real.log 2 * a) ^ 4 / (Nat.factorial 4 : ℝ) ≤
      Real.exp (2 * Real.log 2 * a) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 4
  have hfinal : a ^ 4 / (4 * ((2 : ℝ) ^ a) ^ 2) ≤ 6 / (2 * Real.log 2) ^ 4 := by
    rw [hexp_eq]
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hfac4] at ht_bound
    have hdiv : (2 * Real.log 2 * a) ^ 4 / Real.exp (2 * Real.log 2 * a) ≤ 24 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ (by norm_num)] at ht_bound
      linarith
    have hid4 : a ^ 4 / (4 * Real.exp (2 * Real.log 2 * a)) =
        ((2 * Real.log 2 * a) ^ 4 / Real.exp (2 * Real.log 2 * a)) /
          (4 * (2 * Real.log 2) ^ 4) := by
      field_simp [hlog2.ne']
    rw [hid4]
    have hstep := div_le_div_of_nonneg_right hdiv (by positivity : 0 ≤ 4 * (2 * Real.log 2) ^ 4)
    have hconst : (24 : ℝ) / (4 * (2 * Real.log 2) ^ 4) = 6 / (2 * Real.log 2) ^ 4 := by
      field_simp [hlog2.ne']; ring
    exact hstep.trans_eq hconst
  rw [hprod]
  exact hmul.trans hfinal

/-- Intended-domain witness on the non-degenerate two-point sample $z = ![(1, 2), (2, 1)]$ at
$(a, b_1, b_2, \theta) = (2, 1, 3 / 2, 1 / 2)$ simultaneously verifying i.i.d. sample and prior
probability measures, boundedness above of `bgwLogLikelihood` on `bgwParamSet`, posterior kernel
proportionality, nonnegativity of the nested BGE and BGR likelihood ratio test statistics, and
MCMC general-entropy empirical loss optimality. -/
theorem estimation_bgw_witness :
    let z : Fin 2 → ℝ × ℝ := ![(1, 2), (2, 1)]
    let draws : Fin 2 → ℝ := ![1, 2]
    IsProbabilityMeasure (bgwSampleMeasure 2 2 1 (3 / 2) (1 / 2)) ∧
      IsProbabilityMeasure (bgwPriorMeasure 2 1 2 1 2 1 2 2) ∧
      Real.log (bgwLikelihood 2 1 (3 / 2) (1 / 2) z) =
        bgwLogLikelihood 2 1 (3 / 2) (1 / 2) z ∧
      bgwLikelihood 2 1 (3 / 2) (1 / 2) z *
          bgwPriorPDFReal 2 1 2 1 2 1 2 2 (2, 1, 3 / 2, 1 / 2) =
        bgwPriorNormConst 2 1 2 1 2 1 2 2 *
          bgwPosteriorKernel 2 1 2 1 2 1 2 2 z 2 1 (3 / 2) (1 / 2) ∧
      0 ≤ bgeLRTStat z ∧
      0 ≤ bgrLRTStat z ∧
      (1 / (2 : ℝ)) * ∑ j : Fin 2,
          genEntropyLoss 1 (genEntropyMcmcEst 1 draws) (draws j) ≤
        (1 / (2 : ℝ)) * ∑ j : Fin 2, genEntropyLoss 1 2 (draws j) := by
  intro z draws
  have hz : ∀ i : Fin 2, 0 < (z i).1 ∧ 0 < (z i).2 := by
    intro i; fin_cases i <;> simp [z]
  have hdraws : ∀ j : Fin 2, 0 < draws j := by
    intro j; fin_cases j <;> simp [draws]
  refine ⟨isProbabilityMeasure_bgwSampleMeasure 2 two_pos one_pos (by norm_num) (by norm_num)
      (by norm_num),
    isProbabilityMeasure_bgwPriorMeasure two_pos one_pos two_pos one_pos two_pos one_pos two_pos
      two_pos,
    (log_bgwLikelihood_eq two_pos one_pos (by norm_num) (by norm_num) (by norm_num) hz).2,
    bgwLikelihood_mul_bgwPriorPDFReal_eq two_pos one_pos (by norm_num) (by norm_num) (by norm_num)
      hz,
    (bgeLRTStat_nonneg bddAbove_bgwLogLikelihood_swapSample).2,
    (bgrLRTStat_nonneg bddAbove_bgwLogLikelihood_swapSample).2,
    (genEntropyMcmcEst_optimal one_ne_zero two_pos hdraws two_pos).1⟩

end Papers.arxiv_2107_11998

end
