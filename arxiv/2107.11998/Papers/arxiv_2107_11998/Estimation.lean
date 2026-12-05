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

public import Papers.arxiv_2107_11998.Defs
public import Papers.arxiv_2107_11998.StochasticModel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Bivariate Generalized Weibull Distribution: Maximum Likelihood Estimation and Likelihood Ratio
Tests

Formalizes maximum likelihood estimation (Section 6.1) and nested submodel likelihood ratio test
statistics (Section 8) of Pathak, Arshad, Azhad, Khetan, and Pandey, *"A Novel Bivariate Generalized
Weibull Distribution with Properties and Applications"* (`arXiv:2107.11998v1`) under standard Lean
axioms (Section 6.2 Bayesian estimation and general entropy Bayes optimality are formalized in
`Papers.arxiv_2107_11998.BayesianEstimation`):

* **Maximum likelihood estimation**:
  sample likelihood `bgwLikelihood` linked to the i.i.d. product measure `bgwSampleMeasure`,
  closed-form log-likelihood `bgwLogLikelihood`, exact log-likelihood identity
  `log_bgwLikelihood_eq`, exact partial score derivatives (`hasDerivAt_bgwLogLikelihood_a`,
  `hasDerivAt_bgwLogLikelihood_b₁`, `hasDerivAt_bgwLogLikelihood_b₂`, and repaired
  `hasDerivAt_bgwLogLikelihood_theta`), genuine-carrier counterexample refuting the sign typo in
  the printed $\theta$-score equation, and interior local-maximum score vanishing
  `bgwScore_eq_zero_of_isLocalMax_bgwLikelihood`.
* **Nested submodel likelihood ratio statistics**:
  nonnegativity of the log-likelihood ratio test statistics for the nested BGE ($a = 1$) and BGR
  ($a = 2$) submodels inside the BGW parameter space `bgwParamSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Maximum likelihood estimation and score equations -/

/-- Sample likelihood $L(a, b_1, b_2, \theta \mid \boldsymbol{x}, \boldsymbol{y}) =
\prod_{i=1}^n f(x_i, y_i; a, b_1, b_2, \theta)$ for an $n$-sample $z : \mathrm{Fin}\,n \to
\mathbb{R} \times \mathbb{R}$. -/
def bgwLikelihood {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, bgwPDFReal a b₁ b₂ θ (z i).1 (z i).2

/-- Definitional expansion of `bgwLikelihood`. -/
theorem bgwLikelihood_def {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwLikelihood a b₁ b₂ θ z = ∏ i : Fin n, bgwPDFReal a b₁ b₂ θ (z i).1 (z i).2 := by rfl

/-- Pointwise evaluation of `bgwLikelihood`. -/
@[simp, grind =]
theorem bgwLikelihood_apply {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwLikelihood a b₁ b₂ θ z = ∏ i : Fin n, bgwPDFReal a b₁ b₂ θ (z i).1 (z i).2 := by rfl

/-- Nonnegativity of `bgwLikelihood` for all real parameters and sample configurations. -/
theorem bgwLikelihood_nonneg {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    0 ≤ bgwLikelihood a b₁ b₂ θ z := by
  rw [bgwLikelihood_apply]
  exact Finset.prod_nonneg fun i _ ↦ bgwPDFReal_nonneg a b₁ b₂ θ (z i).1 (z i).2

/-- Strict positivity of `bgwLikelihood` on positive sample configurations at valid parameters. -/
theorem bgwLikelihood_pos {n : ℕ} {a b₁ b₂ θ : ℝ} {z : Fin n → ℝ × ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    0 < bgwLikelihood a b₁ b₂ θ z := by
  rw [bgwLikelihood_apply]
  exact Finset.prod_pos fun i _ ↦ (bgwPDFReal_pos_iff ha hb₁ hb₂ hθ0 hθ1).mpr (hz i)

/-- Borel measurability of the sample likelihood `bgwLikelihood a b₁ b₂ θ`. -/
@[fun_prop]
theorem measurable_bgwLikelihood {n : ℕ} (a b₁ b₂ θ : ℝ) :
    Measurable (bgwLikelihood (n := n) a b₁ b₂ θ) := by
  rw [funext (bgwLikelihood_apply a b₁ b₂ θ)]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  change Measurable (fun z : Fin n → ℝ × ℝ ↦ Function.uncurry (bgwPDFReal a b₁ b₂ θ) (z i))
  exact (measurable_bgwPDFReal a b₁ b₂ θ).comp (measurable_pi_apply i)

/-- Product law on $\mathrm{Fin}\,n \to \mathbb{R} \times \mathbb{R}$ of $n$ independent and
identically distributed draws from `bgwMeasure a b₁ b₂ θ`. -/
def bgwSampleMeasure (n : ℕ) (a b₁ b₂ θ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ : Fin n ↦ bgwMeasure a b₁ b₂ θ

/-- Definitional expansion of `bgwSampleMeasure`. -/
theorem bgwSampleMeasure_def (n : ℕ) (a b₁ b₂ θ : ℝ) :
    bgwSampleMeasure n a b₁ b₂ θ = Measure.pi fun _ : Fin n ↦ bgwMeasure a b₁ b₂ θ := by rfl

/-- `bgwSampleMeasure` is a probability measure whenever $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$. -/
theorem isProbabilityMeasure_bgwSampleMeasure (n : ℕ) {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (bgwSampleMeasure n a b₁ b₂ θ) := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  rw [bgwSampleMeasure_def]
  infer_instance

/-- Exact Radon--Nikodym representation of the i.i.d. sample measure `Measure.pi (fun _ : Fin n ↦
bgwMeasure a b₁ b₂ θ)` as product Lebesgue measure weighted by `bgwLikelihood`. -/
theorem bgwSampleMeasure_eq_volume_withDensity (n : ℕ) (a b₁ b₂ θ : ℝ) :
    bgwSampleMeasure n a b₁ b₂ θ =
      (volume : Measure (Fin n → ℝ × ℝ)).withDensity
        (fun z ↦ ENNReal.ofReal (bgwLikelihood a b₁ b₂ θ z)) := by
  have hvol : bgwMeasure a b₁ b₂ θ =
      (volume : Measure (ℝ × ℝ)).withDensity (bgwPDF a b₁ b₂ θ) := by
    rw [bgwMeasure_def, ← Measure.volume_eq_prod]
  have hsf : ∀ _ : Fin n,
      SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity (bgwPDF a b₁ b₂ θ)) := fun _ ↦ by
    rw [← hvol]; infer_instance
  rw [bgwSampleMeasure_def, show (fun _ : Fin n ↦ bgwMeasure a b₁ b₂ θ) =
      fun _ : Fin n ↦ (volume : Measure (ℝ × ℝ)).withDensity (bgwPDF a b₁ b₂ θ)
    from funext fun _ ↦ hvol,
    @TauCeti.pi_withDensity (Fin n) _ _ _ (fun _ ↦ volume) _
      (fun _ ↦ bgwPDF a b₁ b₂ θ) (fun _ ↦ measurable_bgwPDF a b₁ b₂ θ) hsf]
  change (volume : Measure (Fin n → ℝ × ℝ)).withDensity _ = _
  congr 1
  ext z
  rw [bgwLikelihood_apply, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    bgwPDFReal_nonneg a b₁ b₂ θ (z i).1 (z i).2]
  exact Finset.prod_congr rfl fun i _ ↦ bgwPDF_def a b₁ b₂ θ (z i)

/-- Closed-form sample log-likelihood $\ln L(a, b_1, b_2, \theta \mid \boldsymbol{x},
\boldsymbol{y})$. -/
def bgwLogLikelihood {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ) * (Real.log θ + 2 * Real.log a + Real.log b₁ + Real.log b₂) +
    (a - 1) * (∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2)) -
    (∑ i : Fin n, bgwZ a b₁ b₂ (z i).1 (z i).2) +
    (θ - 2) * (∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
    ∑ i : Fin n, Real.log (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwLogLikelihood`. -/
theorem bgwLogLikelihood_def {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwLogLikelihood a b₁ b₂ θ z =
      (n : ℝ) * (Real.log θ + 2 * Real.log a + Real.log b₁ + Real.log b₂) +
        (a - 1) * (∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2)) -
        (∑ i : Fin n, bgwZ a b₁ b₂ (z i).1 (z i).2) +
        (θ - 2) * (∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
        ∑ i : Fin n, Real.log (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Pointwise evaluation of `bgwLogLikelihood`. -/
@[simp, grind =]
theorem bgwLogLikelihood_apply {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwLogLikelihood a b₁ b₂ θ z =
      (n : ℝ) * (Real.log θ + 2 * Real.log a + Real.log b₁ + Real.log b₂) +
        (a - 1) * (∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2)) -
        (∑ i : Fin n, bgwZ a b₁ b₂ (z i).1 (z i).2) +
        (θ - 2) * (∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
        ∑ i : Fin n, Real.log (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Exact agreement between $\ln L(a, b_1, b_2, \theta \mid \boldsymbol{x}, \boldsymbol{y})$ and
`bgwLogLikelihood` on positive sample configurations at valid parameters. -/
theorem log_bgwLikelihood_eq {n : ℕ} {a b₁ b₂ θ : ℝ} {z : Fin n → ℝ × ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    0 < bgwLikelihood a b₁ b₂ θ z ∧
      Real.log (bgwLikelihood a b₁ b₂ θ z) = bgwLogLikelihood a b₁ b₂ θ z := by
  refine ⟨bgwLikelihood_pos ha hb₁ hb₂ hθ0 hθ1 hz, ?_⟩
  rw [bgwLikelihood_apply, Real.log_prod fun i _ ↦
    ((bgwPDFReal_pos_iff ha hb₁ hb₂ hθ0 hθ1).mpr (hz i)).ne']
  have hterm : ∀ i : Fin n, Real.log (bgwPDFReal a b₁ b₂ θ (z i).1 (z i).2) =
      (Real.log θ + 2 * Real.log a + Real.log b₁ + Real.log b₂) +
        (a - 1) * (Real.log (z i).1 + Real.log (z i).2) -
        bgwZ a b₁ b₂ (z i).1 (z i).2 +
        (θ - 2) * Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) +
        Real.log (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by
    intro i
    rcases hz i with ⟨hx, hy⟩
    have hZ : 0 < bgwZ a b₁ b₂ (z i).1 (z i).2 := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
    have h1e : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hZ))
    have h1θe : 0 < 1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) := by
      nlinarith [Real.exp_pos (-bgwZ a b₁ b₂ (z i).1 (z i).2)]
    rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy]
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hxa : 0 < (z i).1 ^ (a - 1) := Real.rpow_pos_of_pos hx (a - 1)
    have hya : 0 < (z i).2 ^ (a - 1) := Real.rpow_pos_of_pos hy (a - 1)
    have hexp : 0 < Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) := Real.exp_pos _
    have hr1e : 0 < (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) ^ (θ - 2) :=
      Real.rpow_pos_of_pos h1e (θ - 2)
    rw [Real.log_mul (by positivity) h1θe.ne',
      Real.log_mul (by positivity) hr1e.ne',
      Real.log_mul (by positivity) hexp.ne',
      Real.log_mul (by positivity) hya.ne',
      Real.log_mul (by positivity) hxa.ne',
      Real.log_mul (by positivity) hb₂.ne',
      Real.log_mul (by positivity) hb₁.ne',
      Real.log_mul hθ0.ne' ha2.ne',
      Real.log_pow, Real.log_rpow hx, Real.log_rpow hy,
      Real.log_exp, Real.log_rpow h1e]
    push_cast
    ring
  simp_rw [hterm]
  rw [bgwLogLikelihood_apply]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Score component $\partial_a \ln L(a, b_1, b_2, \theta \mid \boldsymbol{x}, \boldsymbol{y})$
with respect to the shape parameter $a$. -/
def bgwScoreA {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  2 * (n : ℝ) / a + (∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2)) -
    (∑ i : Fin n, (b₁ * (z i).1 ^ a * Real.log (z i).1 +
      b₂ * (z i).2 ^ a * Real.log (z i).2)) +
    (θ - 2) * (∑ i : Fin n,
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
        (b₁ * (z i).1 ^ a * Real.log (z i).1 + b₂ * (z i).2 ^ a * Real.log (z i).2) /
        (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
    θ * ∑ i : Fin n,
      Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
        (b₁ * (z i).1 ^ a * Real.log (z i).1 + b₂ * (z i).2 ^ a * Real.log (z i).2) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwScoreA`. -/
theorem bgwScoreA_def {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwScoreA a b₁ b₂ θ z =
      2 * (n : ℝ) / a + (∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2)) -
        (∑ i : Fin n, (b₁ * (z i).1 ^ a * Real.log (z i).1 +
          b₂ * (z i).2 ^ a * Real.log (z i).2)) +
        (θ - 2) * (∑ i : Fin n,
          Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
            (b₁ * (z i).1 ^ a * Real.log (z i).1 + b₂ * (z i).2 ^ a * Real.log (z i).2) /
            (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
        θ * ∑ i : Fin n,
          Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
            (b₁ * (z i).1 ^ a * Real.log (z i).1 + b₂ * (z i).2 ^ a * Real.log (z i).2) /
            (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Score component $\partial_{b_1} \ln L(a, b_1, b_2, \theta \mid \boldsymbol{x},
\boldsymbol{y})$ with respect to the first rate parameter $b_1$. -/
def bgwScoreB₁ {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ) / b₁ - (∑ i : Fin n, (z i).1 ^ a) +
    (θ - 2) * (∑ i : Fin n,
      (z i).1 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
    θ * ∑ i : Fin n,
      (z i).1 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwScoreB₁`. -/
theorem bgwScoreB₁_def {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwScoreB₁ a b₁ b₂ θ z =
      (n : ℝ) / b₁ - (∑ i : Fin n, (z i).1 ^ a) +
        (θ - 2) * (∑ i : Fin n,
          (z i).1 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
            (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
        θ * ∑ i : Fin n,
          (z i).1 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
            (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Score component $\partial_{b_2} \ln L(a, b_1, b_2, \theta \mid \boldsymbol{x},
\boldsymbol{y})$ with respect to the second rate parameter $b_2$. -/
def bgwScoreB₂ {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ) / b₂ - (∑ i : Fin n, (z i).2 ^ a) +
    (θ - 2) * (∑ i : Fin n,
      (z i).2 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
    θ * ∑ i : Fin n,
      (z i).2 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwScoreB₂`. -/
theorem bgwScoreB₂_def {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwScoreB₂ a b₁ b₂ θ z =
      (n : ℝ) / b₂ - (∑ i : Fin n, (z i).2 ^ a) +
        (θ - 2) * (∑ i : Fin n,
          (z i).2 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
            (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) +
        θ * ∑ i : Fin n,
          (z i).2 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
            (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

/-- Repaired score component $\partial_\theta \ln L(a, b_1, b_2, \theta \mid \boldsymbol{x},
\boldsymbol{y})$ with respect to the dependence parameter $\theta$, carrying the minus sign before
$\sum_{i=1}^n e^{-Z_i} / (1 - \theta e^{-Z_i})$. -/
def bgwScoreTheta {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ) / θ + (∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) -
    ∑ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))

/-- Definitional expansion of `bgwScoreTheta`. -/
theorem bgwScoreTheta_def {n : ℕ} (a b₁ b₂ θ : ℝ) (z : Fin n → ℝ × ℝ) :
    bgwScoreTheta a b₁ b₂ θ z =
      (n : ℝ) / θ + (∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) -
        ∑ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)) := by rfl

private lemma hasDerivAt_log_one_sub_mul_exp_neg {g : ℝ → ℝ} {t₀ g' c : ℝ}
    (hg : HasDerivAt g g' t₀) (hgt : 0 < g t₀) (hc1 : c ≤ 1) :
    HasDerivAt (fun t ↦ Real.log (1 - c * Real.exp (-g t)))
      (c * (Real.exp (-g t₀) * g' / (1 - c * Real.exp (-g t₀)))) t₀ := by
  have hexp_lt : Real.exp (-g t₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt)
  have hden_pos : 0 < 1 - c * Real.exp (-g t₀) := by
    nlinarith [Real.exp_pos (-g t₀)]
  have hd_inner : HasDerivAt (fun t ↦ 1 - c * Real.exp (-g t))
      (c * Real.exp (-g t₀) * g') t₀ :=
    (((hg.fun_neg.exp).const_mul c).const_sub 1).congr_deriv (by ring)
  exact (hd_inner.log hden_pos.ne').congr_deriv (by ring)

/-- Exact partial derivative of `bgwLogLikelihood` with respect to $a$ on $(0, \infty)$ for
positive samples. -/
theorem hasDerivAt_bgwLogLikelihood_a {n : ℕ} {a b₁ b₂ θ : ℝ} {z : Fin n → ℝ × ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ1 : θ ≤ 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    HasDerivAt (fun t ↦ bgwLogLikelihood t b₁ b₂ θ z) (bgwScoreA a b₁ b₂ θ z) a := by
  have hdZ : ∀ i : Fin n, HasDerivAt (fun t ↦ bgwZ t b₁ b₂ (z i).1 (z i).2)
      (b₁ * (z i).1 ^ a * Real.log (z i).1 + b₂ * (z i).2 ^ a * Real.log (z i).2) a := by
    intro i
    rcases hz i with ⟨hx, hy⟩
    have h1 := ((hasDerivAt_id' a).const_rpow hx).const_mul b₁
    have h2 := ((hasDerivAt_id' a).const_rpow hy).const_mul b₂
    exact (h1.fun_add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp only [bgwZ_apply]) |>.congr_deriv (by ring)
  have hZpos : ∀ i : Fin n, 0 < bgwZ a b₁ b₂ (z i).1 (z i).2 := fun i ↦
    bgwZ_pos hb₁ hb₂ (hz i).1.le (hz i).2.le (Or.inl (hz i).1)
  have hd_const : HasDerivAt
      (fun t : ℝ ↦ (n : ℝ) * (Real.log θ + 2 * Real.log t + Real.log b₁ + Real.log b₂))
      (2 * (n : ℝ) / a) a := by
    have h := ((((hasDerivAt_log ha.ne').const_mul 2).const_add (Real.log θ)).add_const
      (Real.log b₁)).add_const (Real.log b₂) |>.const_mul (n : ℝ)
    exact h.congr_deriv (by ring)
  have hd_lin : HasDerivAt
      (fun t : ℝ ↦ (t - 1) * ∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2))
      (∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2)) a :=
    (((hasDerivAt_id' a).sub_const 1).mul_const _).congr_deriv (one_mul _)
  have hd_sumZ : HasDerivAt (fun t ↦ ∑ i : Fin n, bgwZ t b₁ b₂ (z i).1 (z i).2)
      (∑ i : Fin n, (b₁ * (z i).1 ^ a * Real.log (z i).1 +
        b₂ * (z i).2 ^ a * Real.log (z i).2)) a :=
    HasDerivAt.fun_sum fun i _ ↦ hdZ i
  have hd_sum1 : HasDerivAt
      (fun t ↦ (θ - 2) * ∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ t b₁ b₂ (z i).1 (z i).2)))
      ((θ - 2) * ∑ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
        (b₁ * (z i).1 ^ a * Real.log (z i).1 + b₂ * (z i).2 ^ a * Real.log (z i).2) /
        (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) a := by
    refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (θ - 2)
    simpa [one_mul] using hasDerivAt_log_one_sub_mul_exp_neg (hdZ i) (hZpos i) le_rfl
  have hd_sum2 : HasDerivAt
      (fun t ↦ ∑ i : Fin n, Real.log (1 - θ * Real.exp (-bgwZ t b₁ b₂ (z i).1 (z i).2)))
      (θ * ∑ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) *
        (b₁ * (z i).1 ^ a * Real.log (z i).1 + b₂ * (z i).2 ^ a * Real.log (z i).2) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) a := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_log_one_sub_mul_exp_neg (hdZ i) (hZpos i) hθ1
    exact h.congr_deriv (by rw [Finset.mul_sum])
  have hd_all := (((hd_const.fun_add hd_lin).fun_sub hd_sumZ).fun_add hd_sum1).fun_add hd_sum2
  exact (hd_all.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (bgwLogLikelihood_apply t b₁ b₂ θ z).symm)).congr_deriv
    (bgwScoreA_def a b₁ b₂ θ z).symm

/-- Exact partial derivative of `bgwLogLikelihood` with respect to $b_1$ on $(0, \infty)$ for
positive samples. -/
theorem hasDerivAt_bgwLogLikelihood_b₁ {n : ℕ} {a b₁ b₂ θ : ℝ} {z : Fin n → ℝ × ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ1 : θ ≤ 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    HasDerivAt (fun t ↦ bgwLogLikelihood a t b₂ θ z) (bgwScoreB₁ a b₁ b₂ θ z) b₁ := by
  have hdZ : ∀ i : Fin n, HasDerivAt (fun t ↦ bgwZ a t b₂ (z i).1 (z i).2) ((z i).1 ^ a) b₁ := by
    intro i
    exact (((hasDerivAt_id' b₁).mul_const ((z i).1 ^ a)).add_const (b₂ * (z i).2 ^ a)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp only [bgwZ_apply]))
      |>.congr_deriv (one_mul _)
  have hZpos : ∀ i : Fin n, 0 < bgwZ a b₁ b₂ (z i).1 (z i).2 := fun i ↦
    bgwZ_pos hb₁ hb₂ (hz i).1.le (hz i).2.le (Or.inl (hz i).1)
  have hd_const : HasDerivAt
      (fun t : ℝ ↦ (n : ℝ) * (Real.log θ + 2 * Real.log a + Real.log t + Real.log b₂) +
        (a - 1) * ∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2))
      ((n : ℝ) / b₁) b₁ := by
    have h := ((((hasDerivAt_log hb₁.ne').const_add (Real.log θ + 2 * Real.log a)).add_const
      (Real.log b₂)).const_mul (n : ℝ)).add_const
      ((a - 1) * ∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2))
    exact h.congr_deriv (by ring)
  have hd_sumZ : HasDerivAt (fun t ↦ ∑ i : Fin n, bgwZ a t b₂ (z i).1 (z i).2)
      (∑ i : Fin n, (z i).1 ^ a) b₁ :=
    HasDerivAt.fun_sum fun i _ ↦ hdZ i
  have hd_sum1 : HasDerivAt
      (fun t ↦ (θ - 2) * ∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a t b₂ (z i).1 (z i).2)))
      ((θ - 2) * ∑ i : Fin n, (z i).1 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) b₁ := by
    have h : ∀ i : Fin n,
        HasDerivAt (fun t ↦ Real.log (1 - Real.exp (-bgwZ a t b₂ (z i).1 (z i).2)))
          ((z i).1 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
            (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) b₁ := fun i ↦ by
      simpa [one_mul, mul_comm] using
        hasDerivAt_log_one_sub_mul_exp_neg (hdZ i) (hZpos i) le_rfl
    exact (HasDerivAt.fun_sum fun i _ ↦ h i).const_mul (θ - 2)
  have hd_sum2 : HasDerivAt
      (fun t ↦ ∑ i : Fin n, Real.log (1 - θ * Real.exp (-bgwZ a t b₂ (z i).1 (z i).2)))
      (θ * ∑ i : Fin n, (z i).1 ^ a * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) b₁ := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_log_one_sub_mul_exp_neg (hdZ i) (hZpos i) hθ1
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hd_all := ((hd_const.fun_sub hd_sumZ).fun_add hd_sum1).fun_add hd_sum2
  exact (hd_all.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (bgwLogLikelihood_apply a t b₂ θ z).symm)).congr_deriv
    (bgwScoreB₁_def a b₁ b₂ θ z).symm

/-- Exact partial derivative of `bgwLogLikelihood` with respect to $b_2$ on $(0, \infty)$ for
positive samples. -/
theorem hasDerivAt_bgwLogLikelihood_b₂ {n : ℕ} {a b₁ b₂ θ : ℝ} {z : Fin n → ℝ × ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ1 : θ ≤ 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    HasDerivAt (fun t ↦ bgwLogLikelihood a b₁ t θ z) (bgwScoreB₂ a b₁ b₂ θ z) b₂ := by
  let zSwap : Fin n → ℝ × ℝ := fun i ↦ (z i).swap
  have hzSwap : ∀ i, 0 < (zSwap i).1 ∧ 0 < (zSwap i).2 := fun i ↦ ⟨(hz i).2, (hz i).1⟩
  have hd := hasDerivAt_bgwLogLikelihood_b₁ (a := a) (z := zSwap) hb₂ hb₁ hθ1 hzSwap
  have heq : (fun t ↦ bgwLogLikelihood a t b₁ θ zSwap) =
      fun t ↦ bgwLogLikelihood a b₁ t θ z := by
    funext t
    simp only [bgwLogLikelihood_apply, zSwap, Prod.fst_swap, Prod.snd_swap, bgwZ_swap]
    congr 4
    · ring
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ add_comm _ _
  have hscore : bgwScoreB₁ a b₂ b₁ θ zSwap = bgwScoreB₂ a b₁ b₂ θ z := by
    simp only [bgwScoreB₁_def, bgwScoreB₂_def, zSwap, Prod.fst_swap, Prod.snd_swap, bgwZ_swap]
  rwa [heq, hscore] at hd

/-- Exact partial derivative of `bgwLogLikelihood` with respect to $\theta$ on $(0, 1]$ for
positive samples, establishing the repaired minus sign in `bgwScoreTheta`. -/
theorem hasDerivAt_bgwLogLikelihood_theta {n : ℕ} {a b₁ b₂ θ : ℝ} {z : Fin n → ℝ × ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2) :
    HasDerivAt (fun t ↦ bgwLogLikelihood a b₁ b₂ t z) (bgwScoreTheta a b₁ b₂ θ z) θ := by
  have hd_const : HasDerivAt
      (fun t : ℝ ↦ (n : ℝ) * (Real.log t + 2 * Real.log a + Real.log b₁ + Real.log b₂) +
        (a - 1) * (∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2)) -
        ∑ i : Fin n, bgwZ a b₁ b₂ (z i).1 (z i).2)
      ((n : ℝ) / θ) θ := by
    have h := ((((((hasDerivAt_log hθ0.ne').add_const (2 * Real.log a)).add_const
      (Real.log b₁)).add_const (Real.log b₂)).const_mul (n : ℝ)).add_const
      ((a - 1) * ∑ i : Fin n, (Real.log (z i).1 + Real.log (z i).2))).sub_const
      (∑ i : Fin n, bgwZ a b₁ b₂ (z i).1 (z i).2)
    exact h.congr_deriv (by ring)
  have hd_lin : HasDerivAt
      (fun t : ℝ ↦ (t - 2) * ∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)))
      (∑ i : Fin n, Real.log (1 - Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) θ :=
    (((hasDerivAt_id' θ).sub_const 2).mul_const _).congr_deriv (one_mul _)
  have hd_sum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, Real.log (1 - t * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2)))
      (-∑ i : Fin n, Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))) θ := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (A' := fun i : Fin n ↦ -(Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2))))
      fun i _ ↦ by
        have hZ : 0 < bgwZ a b₁ b₂ (z i).1 (z i).2 :=
          bgwZ_pos hb₁ hb₂ (hz i).1.le (hz i).2.le (Or.inl (hz i).1)
        have hexp_lt : Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) < 1 :=
          Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hZ)
        have hden_pos : 0 < 1 - θ * Real.exp (-bgwZ a b₁ b₂ (z i).1 (z i).2) := by
          nlinarith [Real.exp_pos (-bgwZ a b₁ b₂ (z i).1 (z i).2)]
        exact ((((hasDerivAt_id' θ).mul_const _).const_sub 1).log hden_pos.ne').congr_deriv
          (by ring)
    exact h.congr_deriv (by rw [Finset.sum_neg_distrib])
  have hd_all := (hd_const.fun_add hd_lin).fun_add hd_sum
  refine (hd_all.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦
      (bgwLogLikelihood_apply a b₁ b₂ t z).symm)).congr_deriv ?_
  rw [bgwScoreTheta_def]; ring

/-- Genuine-carrier counterexample at $n = 1$, $z_0 = (1, 1)$, $a = b_1 = b_2 = 1$, and
$\theta = 1 / 2$ refuting the printed plus sign before
$\sum_{i=1}^n e^{-Z_i} / (1 - \theta e^{-Z_i})$ in the fourth normal equation. -/
theorem deriv_bgwLogLikelihood_theta_ne_printed_plus_counterexample :
    let z : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 1)
    deriv (fun t ↦ bgwLogLikelihood 1 1 1 t z) (1 / 2) ≠
      (1 : ℝ) / (1 / 2) +
        (∑ i : Fin 1, Real.log (1 - Real.exp (-bgwZ 1 1 1 (z i).1 (z i).2))) +
        ∑ i : Fin 1, Real.exp (-bgwZ 1 1 1 (z i).1 (z i).2) /
          (1 - (1 / 2) * Real.exp (-bgwZ 1 1 1 (z i).1 (z i).2)) := by
  intro z hcontra
  have hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2 := fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩
  have hd := (hasDerivAt_bgwLogLikelihood_theta (a := 1) (b₁ := 1) (b₂ := 1) (θ := 1 / 2)
    one_pos one_pos (by norm_num) (by norm_num) hz).deriv
  rw [hd, bgwScoreTheta_def] at hcontra
  simp only [Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, z,
    bgwZ_apply, Real.one_rpow, mul_one] at hcontra
  have hexp_pos : 0 < Real.exp (-(1 + 1 : ℝ)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(1 + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * Real.exp (-(1 + 1 : ℝ)) :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hexp_pos (by norm_num)).trans hexp_lt)
  have hquot_pos : 0 < Real.exp (-(1 + 1 : ℝ)) /
      (1 - (1 / 2 : ℝ) * Real.exp (-(1 + 1 : ℝ))) := div_pos hexp_pos hden_pos
  linarith

/-- Necessary first-order score equations at any interior local maximum of the sample likelihood
`bgwLikelihood` on $\{a > 0, b_1 > 0, b_2 > 0, 0 < \theta < 1\}$. -/
theorem bgwScore_eq_zero_of_isLocalMax_bgwLikelihood {n : ℕ} {a b₁ b₂ θ : ℝ}
    {z : Fin n → ℝ × ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz : ∀ i, 0 < (z i).1 ∧ 0 < (z i).2)
    (hmax : IsLocalMax (fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z)
      (a, b₁, b₂, θ)) :
    bgwScoreA a b₁ b₂ θ z = 0 ∧
      bgwScoreB₁ a b₁ b₂ θ z = 0 ∧
      bgwScoreB₂ a b₁ b₂ θ z = 0 ∧
      bgwScoreTheta a b₁ b₂ θ z = 0 := by
  have hlog_max : ∀ {g : ℝ → ℝ × ℝ × ℝ × ℝ} {t₀ : ℝ},
      Continuous g → g t₀ = (a, b₁, b₂, θ) →
      (∀ᶠ t in 𝓝 t₀, 0 < (g t).1 ∧ 0 < (g t).2.1 ∧ 0 < (g t).2.2.1 ∧
        0 < (g t).2.2.2 ∧ (g t).2.2.2 ≤ 1) →
      IsLocalMax (fun t ↦ bgwLogLikelihood (g t).1 (g t).2.1 (g t).2.2.1 (g t).2.2.2 z) t₀ := by
    intro g t₀ hcont hg0 hvalid
    have hmax_g : IsLocalMax
        (fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) (g t₀) :=
      hg0.symm ▸ hmax
    have hpull : ∀ᶠ t in 𝓝 t₀,
        bgwLikelihood (g t).1 (g t).2.1 (g t).2.2.1 (g t).2.2.2 z ≤
          bgwLikelihood (g t₀).1 (g t₀).2.1 (g t₀).2.2.1 (g t₀).2.2.2 z :=
      hcont.continuousAt.eventually hmax_g
    change ∀ᶠ t in 𝓝 t₀,
      bgwLogLikelihood (g t).1 (g t).2.1 (g t).2.2.1 (g t).2.2.2 z ≤
        bgwLogLikelihood (g t₀).1 (g t₀).2.1 (g t₀).2.2.1 (g t₀).2.2.2 z
    rw [hg0] at hpull ⊢
    filter_upwards [hpull, hvalid] with t hle ⟨ha', hb₁', hb₂', hθ0', hθ1'⟩
    have h1 := log_bgwLikelihood_eq ha' hb₁' hb₂' hθ0' hθ1' hz
    have h2 := log_bgwLikelihood_eq ha hb₁ hb₂ hθ0 hθ1.le hz
    rw [← h1.2, ← h2.2]
    exact Real.log_le_log h1.1 hle
  have hmaxA : IsLocalMax (fun t ↦ bgwLogLikelihood t b₁ b₂ θ z) a := by
    refine hlog_max (g := fun t ↦ (t, b₁, b₂, θ)) (by fun_prop) rfl ?_
    filter_upwards [eventually_gt_nhds ha] with t ht
    exact ⟨ht, hb₁, hb₂, hθ0, hθ1.le⟩
  have hmaxB₁ : IsLocalMax (fun t ↦ bgwLogLikelihood a t b₂ θ z) b₁ := by
    refine hlog_max (g := fun t ↦ (a, t, b₂, θ)) (by fun_prop) rfl ?_
    filter_upwards [eventually_gt_nhds hb₁] with t ht
    exact ⟨ha, ht, hb₂, hθ0, hθ1.le⟩
  have hmaxB₂ : IsLocalMax (fun t ↦ bgwLogLikelihood a b₁ t θ z) b₂ := by
    refine hlog_max (g := fun t ↦ (a, b₁, t, θ)) (by fun_prop) rfl ?_
    filter_upwards [eventually_gt_nhds hb₂] with t ht
    exact ⟨ha, hb₁, ht, hθ0, hθ1.le⟩
  have hmaxΘ : IsLocalMax (fun t ↦ bgwLogLikelihood a b₁ b₂ t z) θ := by
    refine hlog_max (g := fun t ↦ (a, b₁, b₂, t)) (by fun_prop) rfl ?_
    filter_upwards [eventually_gt_nhds hθ0, eventually_lt_nhds hθ1] with t ht0 ht1
    exact ⟨ha, hb₁, hb₂, ht0, ht1.le⟩
  exact ⟨hmaxA.hasDerivAt_eq_zero (hasDerivAt_bgwLogLikelihood_a ha hb₁ hb₂ hθ1.le hz),
    hmaxB₁.hasDerivAt_eq_zero (hasDerivAt_bgwLogLikelihood_b₁ hb₁ hb₂ hθ1.le hz),
    hmaxB₂.hasDerivAt_eq_zero (hasDerivAt_bgwLogLikelihood_b₂ hb₁ hb₂ hθ1.le hz),
    hmaxΘ.hasDerivAt_eq_zero (hasDerivAt_bgwLogLikelihood_theta hb₁ hb₂ hθ0 hθ1.le hz)⟩

/-! ### 2. Nested submodel likelihood ratio test statistics -/

/-- Admissible parameter space $\Theta_{\mathrm{BGW}} = \{(a, b_1, b_2, \theta) \in \mathbb{R}^4 :
a > 0,\, b_1 > 0,\, b_2 > 0,\, 0 < \theta \le 1\}$ of the BGW model. -/
def bgwParamSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧ p.2.2.2 ≤ 1}

/-- Definitional expansion of `bgwParamSet`. -/
theorem bgwParamSet_def :
    bgwParamSet = {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧ p.2.2.2 ≤ 1} := by rfl

/-- Membership characterization for `bgwParamSet`. -/
@[simp, grind =]
theorem mem_bgwParamSet_iff {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ bgwParamSet ↔ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧ p.2.2.2 ≤ 1 := Iff.rfl

/-- Nested BGE ($H_0 : a = 1$) parameter subspace inside `bgwParamSet`. -/
def bgeParamSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p ∈ bgwParamSet | p.1 = 1}

/-- Definitional expansion of `bgeParamSet`. -/
theorem bgeParamSet_def : bgeParamSet = {p ∈ bgwParamSet | p.1 = 1} := by rfl

/-- Nested BGR ($H_0^* : a = 2$) parameter subspace inside `bgwParamSet`. -/
def bgrParamSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p ∈ bgwParamSet | p.1 = 2}

/-- Definitional expansion of `bgrParamSet`. -/
theorem bgrParamSet_def : bgrParamSet = {p ∈ bgwParamSet | p.1 = 2} := by rfl

/-- Every admissible BGE parameter tuple lies in `bgwParamSet`, witnessing submodel nesting of
`bgeMeasure` inside `bgwMeasure`. -/
theorem bgeParamSet_subset_bgwParamSet : bgeParamSet ⊆ bgwParamSet :=
  fun _ hp ↦ hp.1

/-- Every admissible BGR parameter tuple lies in `bgwParamSet`, witnessing submodel nesting of
`bgrMeasure` inside `bgwMeasure`. -/
theorem bgrParamSet_subset_bgwParamSet : bgrParamSet ⊆ bgwParamSet :=
  fun _ hp ↦ hp.1

/-- Sample product law of `bgeMeasure` coincides with `bgwSampleMeasure` at $a = 1$. -/
theorem bgeSampleMeasure_eq (n : ℕ) (b₁ b₂ θ : ℝ) :
    (Measure.pi fun _ : Fin n ↦ bgeMeasure b₁ b₂ θ) = bgwSampleMeasure n 1 b₁ b₂ θ := by
  simp only [bgeMeasure_def, bgwSampleMeasure_def]

/-- Sample product law of `bgrMeasure` coincides with `bgwSampleMeasure` at $a = 2$. -/
theorem bgrSampleMeasure_eq (n : ℕ) (b₁ b₂ θ : ℝ) :
    (Measure.pi fun _ : Fin n ↦ bgrMeasure b₁ b₂ θ) = bgwSampleMeasure n 2 b₁ b₂ θ := by
  simp only [bgrMeasure_def, bgwSampleMeasure_def]

/-- Supremum sample log-likelihood $\sup_{\Theta_{\mathrm{BGW}}} \ln L$ over `bgwParamSet`. -/
def bgwMaxLogLikelihood {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) '' bgwParamSet)

/-- Definitional expansion of `bgwMaxLogLikelihood`. -/
theorem bgwMaxLogLikelihood_def {n : ℕ} (z : Fin n → ℝ × ℝ) :
    bgwMaxLogLikelihood z =
      sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) ''
        bgwParamSet) := by rfl

/-- Supremum sample log-likelihood $\sup_{\Theta_{\mathrm{BGE}}} \ln L$ over `bgeParamSet`. -/
def bgeMaxLogLikelihood {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) '' bgeParamSet)

/-- Definitional expansion of `bgeMaxLogLikelihood`. -/
theorem bgeMaxLogLikelihood_def {n : ℕ} (z : Fin n → ℝ × ℝ) :
    bgeMaxLogLikelihood z =
      sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) ''
        bgeParamSet) := by rfl

/-- Supremum sample log-likelihood $\sup_{\Theta_{\mathrm{BGR}}} \ln L$ over `bgrParamSet`. -/
def bgrMaxLogLikelihood {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) '' bgrParamSet)

/-- Definitional expansion of `bgrMaxLogLikelihood`. -/
theorem bgrMaxLogLikelihood_def {n : ℕ} (z : Fin n → ℝ × ℝ) :
    bgrMaxLogLikelihood z =
      sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) ''
        bgrParamSet) := by rfl

/-- Nested log-likelihood ratio test statistic $-2(\ln L_{\mathrm{BGE}} - \ln L_{\mathrm{BGW}})$
for testing $H_0 : a = 1$ against $H_1 : a \ne 1$. -/
def bgeLRTStat {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  -2 * (bgeMaxLogLikelihood z - bgwMaxLogLikelihood z)

/-- Definitional expansion of `bgeLRTStat`. -/
theorem bgeLRTStat_def {n : ℕ} (z : Fin n → ℝ × ℝ) :
    bgeLRTStat z = -2 * (bgeMaxLogLikelihood z - bgwMaxLogLikelihood z) := by rfl

/-- Nested log-likelihood ratio test statistic $-2(\ln L_{\mathrm{BGR}} - \ln L_{\mathrm{BGW}})$
for testing $H_0^* : a = 2$ against $H_1^* : a \ne 2$. -/
def bgrLRTStat {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  -2 * (bgrMaxLogLikelihood z - bgwMaxLogLikelihood z)

/-- Definitional expansion of `bgrLRTStat`. -/
theorem bgrLRTStat_def {n : ℕ} (z : Fin n → ℝ × ℝ) :
    bgrLRTStat z = -2 * (bgrMaxLogLikelihood z - bgwMaxLogLikelihood z) := by rfl

/-- Pointwise and supremum nonnegativity of the BGE vs. BGW log-likelihood ratio test statistic
whenever the sample log-likelihood is bounded above on `bgwParamSet`. -/
theorem bgeLRTStat_nonneg {n : ℕ} {z : Fin n → ℝ × ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ × ℝ × ℝ ↦
      bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) '' bgwParamSet)) :
    (∀ {b₁ b₂ θ : ℝ}, 0 < b₁ → 0 < b₂ → 0 < θ → θ ≤ 1 →
      0 ≤ -2 * (bgwLogLikelihood 1 b₁ b₂ θ z - bgwMaxLogLikelihood z)) ∧
      0 ≤ bgeLRTStat z := by
  refine ⟨fun {b₁ b₂ θ} hb₁ hb₂ hθ0 hθ1 ↦ ?_, ?_⟩
  · have hmem : (1, b₁, b₂, θ) ∈ bgwParamSet := ⟨one_pos, hb₁, hb₂, hθ0, hθ1⟩
    have hle : bgwLogLikelihood 1 b₁ b₂ θ z ≤ bgwMaxLogLikelihood z := by
      rw [bgwMaxLogLikelihood_def]
      exact le_csSup hbdd ⟨(1, b₁, b₂, θ), hmem, rfl⟩
    linarith
  · have hne : ((fun p : ℝ × ℝ × ℝ × ℝ ↦
        bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) '' bgeParamSet).Nonempty :=
      ⟨_, ⟨(1, 1, 1, 1), ⟨⟨one_pos, one_pos, one_pos, one_pos, le_rfl⟩, rfl⟩, rfl⟩⟩
    have hle : bgeMaxLogLikelihood z ≤ bgwMaxLogLikelihood z := by
      rw [bgeMaxLogLikelihood_def, bgwMaxLogLikelihood_def]
      exact csSup_le_csSup hbdd hne (Set.image_mono bgeParamSet_subset_bgwParamSet)
    rw [bgeLRTStat_def]
    linarith

/-- Pointwise and supremum nonnegativity of the BGR vs. BGW log-likelihood ratio test statistic
whenever the sample log-likelihood is bounded above on `bgwParamSet`. -/
theorem bgrLRTStat_nonneg {n : ℕ} {z : Fin n → ℝ × ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ × ℝ × ℝ ↦
      bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) '' bgwParamSet)) :
    (∀ {b₁ b₂ θ : ℝ}, 0 < b₁ → 0 < b₂ → 0 < θ → θ ≤ 1 →
      0 ≤ -2 * (bgwLogLikelihood 2 b₁ b₂ θ z - bgwMaxLogLikelihood z)) ∧
      0 ≤ bgrLRTStat z := by
  refine ⟨fun {b₁ b₂ θ} hb₁ hb₂ hθ0 hθ1 ↦ ?_, ?_⟩
  · have hmem : (2, b₁, b₂, θ) ∈ bgwParamSet := ⟨two_pos, hb₁, hb₂, hθ0, hθ1⟩
    have hle : bgwLogLikelihood 2 b₁ b₂ θ z ≤ bgwMaxLogLikelihood z := by
      rw [bgwMaxLogLikelihood_def]
      exact le_csSup hbdd ⟨(2, b₁, b₂, θ), hmem, rfl⟩
    linarith
  · have hne : ((fun p : ℝ × ℝ × ℝ × ℝ ↦
        bgwLogLikelihood p.1 p.2.1 p.2.2.1 p.2.2.2 z) '' bgrParamSet).Nonempty :=
      ⟨_, ⟨(2, 1, 1, 1), ⟨⟨two_pos, one_pos, one_pos, one_pos, le_rfl⟩, rfl⟩, rfl⟩⟩
    have hle : bgrMaxLogLikelihood z ≤ bgwMaxLogLikelihood z := by
      rw [bgrMaxLogLikelihood_def, bgwMaxLogLikelihood_def]
      exact csSup_le_csSup hbdd hne (Set.image_mono bgrParamSet_subset_bgwParamSet)
    rw [bgrLRTStat_def]
    linarith

end Papers.arxiv_2107_11998

end
