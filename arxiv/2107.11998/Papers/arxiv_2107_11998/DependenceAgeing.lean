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

public import PaperLib.Statistics.Dependence.BivariateDependence
public import PaperLib.Statistics.Dependence.Quadrant.Hoeffding
public import Papers.arxiv_2107_11998.ConditionalRegression
public import Papers.arxiv_2107_11998.MomentsReliability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bivariate Generalized Weibull Distribution: Dependence Hierarchy and Ageing Properties

Formalizes the positive dependence hierarchy, Holland--Wang local dependence function, total
positivity of order $2$, Basu bivariate hazard rate, Johnson--Kotz hazard gradient, conditional
hazard antitonicity, and bivariate decreasing hazard rate (DHR) analysis from Section 4 of Pathak,
Arshad, Azhad, Khetan, and Pandey, *"A Novel Bivariate Generalized Weibull Distribution with
Properties and Applications"* (`arXiv:2107.11998v1`) under standard Lean axioms:

* **Holland--Wang local dependence and `TP₂`**:
  closed-form local dependence function `bgwLocalDep`, first and mixed second logarithmic partial
  derivatives `hasDerivAt_log_bgwPDFReal_left`, `hasDerivAt_deriv_log_bgwPDFReal`, and
  `deriv_deriv_log_bgwPDFReal` (plus coordinate-swapped mixed partial derivative), vanishing at
  $\theta = 1$ (`bgwLocalDep_theta_one`), global nonnegativity `bgwLocalDep_nonneg`, strict
  positivity for $0 < \theta < 1$ (`bgwLocalDep_pos`), counterexample
  `bgwLocalDep_printed_counterexample` to the printed $y^{b-1}$ exponent, density total positivity
  `isTP2Density_bgwPDFReal`, and cumulative distribution total positivity `isTP2Cdf_bgwMeasure`.
* **Planar dependence hierarchy: LCSD, LTD, PRD, PQD, and nonnegative covariance**:
  `isLeftCornerSetDecreasing_bgwMeasure`, `isLeftTailDecreasing_bgwMeasure`, coordinate-swapped
  `isLeftTailDecreasing_bgwMeasure_swap`, conditional survival derivative
  `hasDerivAt_bgwCondSurvival_left` (with exact denominator exponent $-\theta$), derivative
  nonnegativity `deriv_bgwCondSurvival_left_nonneg`, positive regression dependence
  `isPosRegressionDepKernel_bgwCondSurvival` and `isPosRegressionDepKernel_bgwCondKernel`,
  survival and CDF dominance `ewSurvival_mul_ewSurvival_le_bgwSurvival` and
  `ewCDF_mul_ewCDF_le_bgwCDF`, positive quadrant dependence `isPosQuadrantDep_bgwMeasure`, and
  nonnegative covariance and Pearson correlation `covariance_fst_snd_bgwMeasure_nonneg` and
  `pearsonCorr_fst_snd_bgwMeasure_nonneg`.
* **Bivariate hazard rate, hazard gradient, conditional antitonicity, and repaired bivariate DHR**:
  Basu hazard rate `bgwHazardRate` with closed form and $\theta = 1$ marginal-hazard product
  factorization `bgwHazardRate_theta_one`, Johnson--Kotz hazard gradient components
  `bgwHazardGrad₁` and `bgwHazardGrad₂` with $-\partial \ln S$ identifications
  `neg_deriv_log_bgwSurvival_left` and `neg_deriv_log_bgwSurvival_right`, cross-variable
  antitonicity `antitoneOn_bgwHazardGrad₁_right` and `antitoneOn_bgwHazardGrad₂_left`, repaired
  joint bivariate DHR theorems for $0 < a \le 1$ across `bgwHazardGrad₁`, `bgwHazardGrad₂`,
  `bgwHazardRate`, and residual-life survival ratios `bgwSurvival_mul_le_add_mul_of_le_one`,
  together with genuine-carrier counterexamples at $(a, b_1, b_2, \theta) = (2, 1, 1, 1)$ refuting
  bivariate DHR for $a > 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Holland--Wang local dependence function and total positivity of order 2 -/

/-- Holland--Wang local dependence function $\delta(x, y) = \partial_x \partial_y \ln f(x, y)$ of
$\mathrm{BGW}(a, b_1, b_2, \theta)$: equals
$$a^2 b_1 b_2 x^{a-1} y^{a-1} e^{-Z(x, y)}
  \left(\frac{2 - \theta}{(1 - e^{-Z(x, y)})^2} -
    \frac{\theta}{(1 - \theta e^{-Z(x, y)})^2}\right)$$
for $a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $x, y > 0$, and $0$ otherwise. -/
def bgwLocalDep (a b₁ b₂ θ x y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 < y then
    a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
      ((2 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2 -
        θ / (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2)
  else 0

/-- Definitional expansion of `bgwLocalDep`. -/
theorem bgwLocalDep_def (a b₁ b₂ θ x y : ℝ) :
    bgwLocalDep a b₁ b₂ θ x y =
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 < y then
        a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
          ((2 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2 -
            θ / (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2)
      else 0 := by rfl

/-- Evaluation of `bgwLocalDep` on $(0, \infty)^2$ at valid parameters. -/
@[simp, grind =]
theorem bgwLocalDep_of_pos {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    bgwLocalDep a b₁ b₂ θ x y =
      a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        ((2 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2 -
          θ / (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2) := by
  simp [bgwLocalDep_def, ha, hb₁, hb₂, hθ0, hθ1, hx, hy]

/-- `bgwLocalDep` vanishes when $x \le 0$. -/
@[simp, grind =]
theorem bgwLocalDep_of_nonpos_left {x : ℝ} (hx : x ≤ 0) (a b₁ b₂ θ y : ℝ) :
    bgwLocalDep a b₁ b₂ θ x y = 0 := by simp [bgwLocalDep_def, not_lt.mpr hx]

/-- `bgwLocalDep` vanishes when $y \le 0$. -/
@[simp, grind =]
theorem bgwLocalDep_of_nonpos_right {y : ℝ} (hy : y ≤ 0) (a b₁ b₂ θ x : ℝ) :
    bgwLocalDep a b₁ b₂ θ x y = 0 := by simp [bgwLocalDep_def, not_lt.mpr hy]

/-- `bgwLocalDep` vanishes outside the admissible parameter domain. -/
theorem bgwLocalDep_of_not_valid {a b₁ b₂ θ : ℝ}
    (h : ¬ (0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1)) (x y : ℝ) :
    bgwLocalDep a b₁ b₂ θ x y = 0 := by
  rw [bgwLocalDep_def, ite_eq_right_iff.mpr]
  exact fun hv ↦ False.elim (h ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩)

/-- Symmetry of `bgwLocalDep` under coordinate and rate swap. -/
theorem bgwLocalDep_swap (a b₁ b₂ θ x y : ℝ) :
    bgwLocalDep a b₂ b₁ θ y x = bgwLocalDep a b₁ b₂ θ x y := by
  rw [bgwLocalDep_def, bgwLocalDep_def, bgwZ_swap]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2,
      h1.2.2.2.2.2.1⟩ h2
  · exact absurd ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.2,
      h2.2.2.2.2.2.1⟩ h1
  · rfl

/-- First logarithmic partial derivative $\partial_x \ln f(x, y)$ of `bgwPDFReal` on
$(0, \infty)^2$ at valid parameters. -/
theorem hasDerivAt_log_bgwPDFReal_left {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u ↦ Real.log (bgwPDFReal a b₁ b₂ θ u y))
      ((a - 1) / x + a * b₁ * x ^ (a - 1) *
        (-1 + (θ - 2) * Real.exp (-bgwZ a b₁ b₂ x y) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) +
          θ * Real.exp (-bgwZ a b₁ b₂ x y) / (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y)))) x := by
  let C : ℝ := θ * a ^ 2 * b₁ * b₂ * y ^ (a - 1)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
  have hw_pos : 0 < Real.exp (-bgwZ a b₁ b₂ x y) := Real.exp_pos _
  have hw_lt : Real.exp (-bgwZ a b₁ b₂ x y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have h1w_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) := sub_pos.mpr hw_lt
  have h1θw_pos : 0 < 1 - θ * Real.exp (-bgwZ a b₁ b₂ x y) := by nlinarith
  have hd_x : HasDerivAt (fun u : ℝ ↦ (a - 1) * Real.log u) ((a - 1) / x) x := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul (a - 1)
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ a) (a * x ^ (a - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd_z : HasDerivAt (fun u : ℝ ↦ -bgwZ a b₁ b₂ u y) (-(a * b₁ * x ^ (a - 1))) x := by
    have h := ((hd_pow.const_mul b₁).add_const (b₂ * y ^ a)).fun_neg
    exact (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp only [bgwZ_apply])).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-bgwZ a b₁ b₂ u y))
      (Real.exp (-bgwZ a b₁ b₂ x y) * -(a * b₁ * x ^ (a - 1))) x := hd_z.exp
  have hd_log1 : HasDerivAt
      (fun u : ℝ ↦ (θ - 2) * Real.log (1 - Real.exp (-bgwZ a b₁ b₂ u y)))
      ((θ - 2) * ((a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y)) /
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)))) x := by
    have hsub := ((hd_exp.const_sub 1).log h1w_pos.ne').const_mul (θ - 2)
    exact hsub.congr_deriv (by ring)
  have hd_log2 : HasDerivAt
      (fun u : ℝ ↦ Real.log (1 - θ * Real.exp (-bgwZ a b₁ b₂ u y)))
      ((θ * (a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y))) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) x := by
    have hsub := ((hd_exp.const_mul θ).const_sub 1).log h1θw_pos.ne'
    exact hsub.congr_deriv (by ring)
  have hd_sum := ((((hasDerivAt_const x (Real.log C)).add hd_x).add hd_z).add hd_log1).add hd_log2
  have heq : (fun u : ℝ ↦ Real.log (bgwPDFReal a b₁ b₂ θ u y)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ Real.log C + (a - 1) * Real.log u + (-bgwZ a b₁ b₂ u y) +
        (θ - 2) * Real.log (1 - Real.exp (-bgwZ a b₁ b₂ u y)) +
        Real.log (1 - θ * Real.exp (-bgwZ a b₁ b₂ u y)) := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    have hzu : 0 < bgwZ a b₁ b₂ u y := bgwZ_pos hb₁ hb₂ hu.le hy.le (Or.inl hu)
    have h1wu : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ u y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hzu))
    have h1θwu : 0 < 1 - θ * Real.exp (-bgwZ a b₁ b₂ u y) := by
      nlinarith [Real.exp_pos (-bgwZ a b₁ b₂ u y),
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hzu)]
    have hua : 0 < u ^ (a - 1) := Real.rpow_pos_of_pos hu (a - 1)
    have hexpu : 0 < Real.exp (-bgwZ a b₁ b₂ u y) := Real.exp_pos _
    have hrpowu : 0 < (1 - Real.exp (-bgwZ a b₁ b₂ u y)) ^ (θ - 2) :=
      Real.rpow_pos_of_pos h1wu (θ - 2)
    rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hu hy]
    have hprod : θ * a ^ 2 * b₁ * b₂ * u ^ (a - 1) * y ^ (a - 1) *
        Real.exp (-bgwZ a b₁ b₂ u y) * (1 - Real.exp (-bgwZ a b₁ b₂ u y)) ^ (θ - 2) *
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ u y)) =
        C * u ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ u y) *
          (1 - Real.exp (-bgwZ a b₁ b₂ u y)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ u y)) := by dsimp only [C]; ring
    rw [hprod,
      Real.log_mul (by positivity) h1θwu.ne',
      Real.log_mul (by positivity) hrpowu.ne',
      Real.log_mul (by positivity) hexpu.ne',
      Real.log_mul hC_pos.ne' hua.ne',
      Real.log_rpow hu, Real.log_exp, Real.log_rpow h1wu]
  exact (hd_sum.congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Evaluation of $\partial_x \ln f(x, y)$ via `deriv` on $(0, \infty)^2$ at valid parameters. -/
theorem deriv_log_bgwPDFReal_left {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    deriv (fun u ↦ Real.log (bgwPDFReal a b₁ b₂ θ u y)) x =
      (a - 1) / x + a * b₁ * x ^ (a - 1) *
        (-1 + (θ - 2) * Real.exp (-bgwZ a b₁ b₂ x y) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) +
          θ * Real.exp (-bgwZ a b₁ b₂ x y) / (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) :=
  (hasDerivAt_log_bgwPDFReal_left ha hb₁ hb₂ hθ0 hθ1 hx hy).deriv

/-- Mixed logarithmic partial derivative `HasDerivAt` identifying
$\partial_y (\partial_x \ln f(x, y)) = \delta(x, y)$ on $(0, \infty)^2$ at valid parameters. -/
theorem hasDerivAt_deriv_log_bgwPDFReal {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun v ↦ deriv (fun u ↦ Real.log (bgwPDFReal a b₁ b₂ θ u v)) x)
      (bgwLocalDep a b₁ b₂ θ x y) y := by
  have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
  have hw_lt : Real.exp (-bgwZ a b₁ b₂ x y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have h1w_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) := sub_pos.mpr hw_lt
  have h1θw_pos : 0 < 1 - θ * Real.exp (-bgwZ a b₁ b₂ x y) := by
    nlinarith [Real.exp_pos (-bgwZ a b₁ b₂ x y)]
  have hd_pow : HasDerivAt (fun v : ℝ ↦ v ^ a) (a * y ^ (a - 1)) y := by
    simpa using (hasDerivAt_id y).rpow_const (Or.inl hy.ne')
  have hd_z : HasDerivAt (fun v : ℝ ↦ -bgwZ a b₁ b₂ x v) (-(a * b₂ * y ^ (a - 1))) y := by
    have h := ((hd_pow.const_mul b₂).add_const (b₁ * x ^ a)).fun_neg
    exact (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by simp only [bgwZ_apply]; ring)).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun v : ℝ ↦ Real.exp (-bgwZ a b₁ b₂ x v))
      (Real.exp (-bgwZ a b₁ b₂ x y) * -(a * b₂ * y ^ (a - 1))) y := hd_z.exp
  have hd_q1 : HasDerivAt
      (fun v : ℝ ↦ (θ - 2) * Real.exp (-bgwZ a b₁ b₂ x v) / (1 - Real.exp (-bgwZ a b₁ b₂ x v)))
      ((θ - 2) * (Real.exp (-bgwZ a b₁ b₂ x y) * -(a * b₂ * y ^ (a - 1))) /
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2) y := by
    have hq := (hd_exp.const_mul (θ - 2)).div (hd_exp.const_sub 1) h1w_pos.ne'
    exact hq.congr_deriv (by field_simp [h1w_pos.ne']; ring)
  have hd_q2 : HasDerivAt
      (fun v : ℝ ↦ θ * Real.exp (-bgwZ a b₁ b₂ x v) / (1 - θ * Real.exp (-bgwZ a b₁ b₂ x v)))
      (θ * (Real.exp (-bgwZ a b₁ b₂ x y) * -(a * b₂ * y ^ (a - 1))) /
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y)) ^ 2) y := by
    have hq := (hd_exp.const_mul θ).div ((hd_exp.const_mul θ).const_sub 1) h1θw_pos.ne'
    exact hq.congr_deriv (by field_simp [h1θw_pos.ne']; ring)
  have hd_inner := ((hasDerivAt_const y (-1 : ℝ)).add hd_q1).add hd_q2
  have hd_full := (hasDerivAt_const y ((a - 1) / x)).add
    (hd_inner.const_mul (a * b₁ * x ^ (a - 1)))
  have heq : (fun v : ℝ ↦ deriv (fun u ↦ Real.log (bgwPDFReal a b₁ b₂ θ u v)) x) =ᶠ[𝓝 y]
      fun v : ℝ ↦ (a - 1) / x + a * b₁ * x ^ (a - 1) *
        (-1 + (θ - 2) * Real.exp (-bgwZ a b₁ b₂ x v) / (1 - Real.exp (-bgwZ a b₁ b₂ x v)) +
          θ * Real.exp (-bgwZ a b₁ b₂ x v) / (1 - θ * Real.exp (-bgwZ a b₁ b₂ x v))) := by
    filter_upwards [eventually_gt_nhds hy] with v hv
    exact deriv_log_bgwPDFReal_left ha hb₁ hb₂ hθ0 hθ1 hx hv
  refine (hd_full.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [bgwLocalDep_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy]
  field_simp [h1w_pos.ne', h1θw_pos.ne']
  ring

/-- Mixed logarithmic partial derivative identity
$\partial_y (\partial_x \ln f(x, y)) = \delta(x, y)$ on $(0, \infty)^2$ at valid parameters. -/
theorem deriv_deriv_log_bgwPDFReal {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    deriv (fun v ↦ deriv (fun u ↦ Real.log (bgwPDFReal a b₁ b₂ θ u v)) x) y =
      bgwLocalDep a b₁ b₂ θ x y :=
  (hasDerivAt_deriv_log_bgwPDFReal ha hb₁ hb₂ hθ0 hθ1 hx hy).deriv

/-- Swapped mixed logarithmic partial derivative `HasDerivAt` identifying
$\partial_x (\partial_y \ln f(x, y)) = \delta(x, y)$ on $(0, \infty)^2$ at valid parameters. -/
theorem hasDerivAt_deriv_log_bgwPDFReal_swap {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ Real.log (bgwPDFReal a b₁ b₂ θ u v)) y)
      (bgwLocalDep a b₁ b₂ θ x y) x := by
  have hswap : (fun u ↦ deriv (fun v ↦ Real.log (bgwPDFReal a b₁ b₂ θ u v)) y) =
      fun u ↦ deriv (fun v ↦ Real.log (bgwPDFReal a b₂ b₁ θ v u)) y := by
    ext u; congr 1; ext v; rw [bgwPDFReal_swap]
  rw [hswap, ← bgwLocalDep_swap a b₁ b₂ θ x y]
  exact hasDerivAt_deriv_log_bgwPDFReal ha hb₂ hb₁ hθ0 hθ1 hy hx

/-- Swapped mixed logarithmic partial derivative identity
$\partial_x (\partial_y \ln f(x, y)) = \delta(x, y)$ on $(0, \infty)^2$ at valid parameters. -/
theorem deriv_deriv_log_bgwPDFReal_swap {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    deriv (fun u ↦ deriv (fun v ↦ Real.log (bgwPDFReal a b₁ b₂ θ u v)) y) x =
      bgwLocalDep a b₁ b₂ θ x y :=
  (hasDerivAt_deriv_log_bgwPDFReal_swap ha hb₁ hb₂ hθ0 hθ1 hx hy).deriv

/-- At $\theta = 1$, the Holland--Wang local dependence function vanishes identically, reflecting
independence of the coordinates. -/
@[simp, grind =]
theorem bgwLocalDep_theta_one (a b₁ b₂ x y : ℝ) :
    bgwLocalDep a b₁ b₂ 1 x y = 0 := by
  rw [bgwLocalDep_def]
  split_ifs with h
  · norm_num [one_mul, sub_self, mul_zero]
  · rfl

private lemma localDep_bracket_identity (θ w : ℝ) :
    (2 - θ) * (1 - θ * w) ^ 2 - (1 - w) ^ 2 * θ =
      (1 - θ) * ((2 - θ) * (1 - θ) + 2 * θ * (1 - w) + θ * (1 - θ) * (1 - w ^ 2)) := by
  ring

/-- Global nonnegativity $\delta(x, y) \ge 0$ of `bgwLocalDep` across all real parameters and
coordinates. -/
theorem bgwLocalDep_nonneg (a b₁ b₂ θ x y : ℝ) :
    0 ≤ bgwLocalDep a b₁ b₂ θ x y := by
  rw [bgwLocalDep_def]
  split_ifs with h
  · rcases h with ⟨ha, hb₁, hb₂, hθ0, hθ1, hx, hy⟩
    set w : ℝ := Real.exp (-bgwZ a b₁ b₂ x y)
    have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
    have hw0 : 0 < w := Real.exp_pos _
    have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have h1θw : 0 < 1 - θ * w := by nlinarith
    have h1w2 : 0 ≤ 1 - w ^ 2 := by nlinarith
    have hdiff : 0 ≤ (2 - θ) / (1 - w) ^ 2 - θ / (1 - θ * w) ^ 2 := by
      rw [div_sub_div _ _ (pow_ne_zero 2 h1w.ne') (pow_ne_zero 2 h1θw.ne'),
        localDep_bracket_identity]
      have hnum : 0 ≤ (1 - θ) *
          ((2 - θ) * (1 - θ) + 2 * θ * (1 - w) + θ * (1 - θ) * (1 - w ^ 2)) := by
        have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
        have : 0 ≤ 2 - θ := by linarith
        positivity
      exact div_nonneg hnum (by positivity)
    exact mul_nonneg (by positivity) hdiff
  · exact le_rfl

/-- Strict positivity $\delta(x, y) > 0$ of `bgwLocalDep` on $(0, \infty)^2$ whenever
$a, b_1, b_2 > 0$ and $0 < \theta < 1$. -/
theorem bgwLocalDep_pos {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) (hy : 0 < y) :
    0 < bgwLocalDep a b₁ b₂ θ x y := by
  rw [bgwLocalDep_of_pos ha hb₁ hb₂ hθ0 hθ1.le hx hy]
  set w : ℝ := Real.exp (-bgwZ a b₁ b₂ x y)
  have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have h1θw : 0 < 1 - θ * w := by nlinarith
  have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
  have hdiff : 0 < (2 - θ) / (1 - w) ^ 2 - θ / (1 - θ * w) ^ 2 := by
    rw [div_sub_div _ _ (pow_ne_zero 2 h1w.ne') (pow_ne_zero 2 h1θw.ne'),
      localDep_bracket_identity]
    have : 0 < 1 - θ := sub_pos.mpr hθ1
    have : 0 < 2 - θ := by linarith
    positivity
  exact mul_pos (by positivity) hdiff

/-- Total positivity of order $2$ (`ProbabilityTheory.IsTP2Density`) of the joint density
`bgwPDFReal` across $\mathbb{R}^2$ for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$, proved via the
Holland--Wang mixed logarithmic derivative criterion. -/
theorem isTP2Density_bgwPDFReal {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsTP2Density (Function.uncurry (bgwPDFReal a b₁ b₂ θ)) := by
  refine isTP2Density_of_nonneg_mixedDeriv_log
    (g := fun x y ↦ deriv (fun u ↦ Real.log (bgwPDFReal a b₁ b₂ θ u y)) x)
    (δ := bgwLocalDep a b₁ b₂ θ)
    (fun x y hxy ↦ ?_)
    (fun x y hx hy ↦ (bgwPDFReal_pos_iff ha hb₁ hb₂ hθ0 hθ1).mpr ⟨hx, hy⟩)
    (fun x y hx hy ↦ ?_)
    (fun x y hx hy ↦ hasDerivAt_deriv_log_bgwPDFReal ha hb₁ hb₂ hθ0 hθ1 hx hy)
    (fun x y _hx _hy ↦ bgwLocalDep_nonneg a b₁ b₂ θ x y)
  · rcases hxy with hx | hy
    · exact bgwPDFReal_of_nonpos_left hx a b₁ b₂ θ y
    · exact bgwPDFReal_of_nonpos_right hy a b₁ b₂ θ x
  · rw [deriv_log_bgwPDFReal_left ha hb₁ hb₂ hθ0 hθ1 hx hy]
    exact hasDerivAt_log_bgwPDFReal_left ha hb₁ hb₂ hθ0 hθ1 hx hy

/-- Total positivity of order $2$ (`ProbabilityTheory.IsTP2Cdf`) of the cumulative distribution
function of `bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem isTP2Cdf_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsTP2Cdf (bgwMeasure a b₁ b₂ θ) :=
  isTP2Cdf_of_withDensity (bgwMeasure_eq_prod_withDensity a b₁ b₂ θ)
    (integrable_bgwPDFReal a b₁ b₂ θ) (isTP2Density_bgwPDFReal ha hb₁ hb₂ hθ0 hθ1)

/-! ### 2. Dependence hierarchy: LCSD, LTD, PRD, PQD, and nonnegative covariance -/

/-- Left-corner-set decreasing (`ProbabilityTheory.IsLeftCornerSetDecreasing`) property of
`bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem isLeftCornerSetDecreasing_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsLeftCornerSetDecreasing (bgwMeasure a b₁ b₂ θ) :=
  isLeftCornerSetDecreasing_of_isTP2Cdf (isTP2Cdf_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)

/-- Left-tail decreasing (`ProbabilityTheory.IsLeftTailDecreasing`) property of
`bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem isLeftTailDecreasing_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsLeftTailDecreasing (bgwMeasure a b₁ b₂ θ) := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  exact isLeftTailDecreasing_of_isLeftCornerSetDecreasing
    (isLeftCornerSetDecreasing_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)

/-- Symmetric left-tail decreasing (`LTD(X ∣ Y)`) property of `bgwMeasure a b₁ b₂ θ` under
coordinate swap (`(bgwMeasure a b₁ b₂ θ).map Prod.swap`) for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$. -/
theorem isLeftTailDecreasing_bgwMeasure_swap {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsLeftTailDecreasing ((bgwMeasure a b₁ b₂ θ).map Prod.swap) := by
  rw [bgwMeasure_swap]
  exact isLeftTailDecreasing_bgwMeasure ha hb₂ hb₁ hθ0 hθ1

/-- Exact partial derivative $\partial_x S(y \mid x)$ of the conditional survival function
`bgwCondSurvival` for $x > 0$ and $y \ge 0$ with $b_1, b_2 > 0$:
$$\frac{\partial}{\partial x} S(y \mid x) =
  (\theta - 1) a b_1 x^{a - 1} (e^{-b_2 y^a} - 1) (1 - e^{-b_1 x^a})^{-\theta}
  e^{-Z(x, y)} (1 - e^{-Z(x, y)})^{\theta - 2}.$$ -/
theorem hasDerivAt_bgwCondSurvival_left {b₁ b₂ x y : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hx : 0 < x) (hy : 0 ≤ y) (a θ : ℝ) :
    HasDerivAt (fun u ↦ bgwCondSurvival a b₁ b₂ θ u y)
      ((θ - 1) * a * b₁ * x ^ (a - 1) * (Real.exp (-b₂ * y ^ a) - 1) *
        (1 - Real.exp (-b₁ * x ^ a)) ^ (-θ) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2)) x := by
  have hbx : 0 < b₁ * x ^ a := mul_pos hb₁ (Real.rpow_pos_of_pos hx a)
  have hby : 0 ≤ b₂ * y ^ a := mul_nonneg hb₂.le (Real.rpow_nonneg hy a)
  have hz : 0 < bgwZ a b₁ b₂ x y := by rw [bgwZ_apply]; linarith
  have hu_pos : 0 < 1 - Real.exp (-b₁ * x ^ a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hv_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ a) (a * x ^ (a - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd_u : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-b₁ * u ^ a))
      (a * b₁ * x ^ (a - 1) * Real.exp (-b₁ * x ^ a)) x := by
    have h := ((hd_pow.const_mul (-b₁)).exp).const_sub 1
    exact h.congr_deriv (by ring)
  have hd_v : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-bgwZ a b₁ b₂ u y))
      (a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y)) x := by
    have hz_d : HasDerivAt (fun u : ℝ ↦ -bgwZ a b₁ b₂ u y) (-(a * b₁ * x ^ (a - 1))) x := by
      have h := ((hd_pow.const_mul b₁).add_const (b₂ * y ^ a)).fun_neg
      exact (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp only [bgwZ_apply])).congr_deriv (by ring)
    exact (hz_d.exp.const_sub 1).congr_deriv (by ring)
  have hexp_split : Real.exp (-bgwZ a b₁ b₂ x y) =
      Real.exp (-b₁ * x ^ a) * Real.exp (-b₂ * y ^ a) := by
    rw [← Real.exp_add, bgwZ_apply]; congr 1; ring
  have hd_ratio : HasDerivAt
      (fun u : ℝ ↦ (1 - Real.exp (-bgwZ a b₁ b₂ u y)) / (1 - Real.exp (-b₁ * u ^ a)))
      (a * b₁ * x ^ (a - 1) * Real.exp (-b₁ * x ^ a) * (Real.exp (-b₂ * y ^ a) - 1) /
        (1 - Real.exp (-b₁ * x ^ a)) ^ 2) x := by
    refine (hd_v.div hd_u hu_pos.ne').congr_deriv ?_
    rw [hexp_split]
    congr 1
    ring
  have hd_rpow := (hd_ratio.rpow_const (p := θ - 1)
    (Or.inl (div_pos hv_pos hu_pos).ne')).const_mul (Real.exp (-b₂ * y ^ a))
  have heq : (fun u : ℝ ↦ bgwCondSurvival a b₁ b₂ θ u y) =ᶠ[𝓝 x]
      fun u : ℝ ↦ Real.exp (-b₂ * y ^ a) *
        ((1 - Real.exp (-bgwZ a b₁ b₂ u y)) / (1 - Real.exp (-b₁ * u ^ a))) ^ (θ - 1) := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    have hbu : 0 < b₁ * u ^ a := mul_pos hb₁ (Real.rpow_pos_of_pos hu a)
    have hzu : 0 < bgwZ a b₁ b₂ u y := by rw [bgwZ_apply]; linarith
    have hu_p : 0 < 1 - Real.exp (-b₁ * u ^ a) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hv_p : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ u y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hzu))
    rw [bgwCondSurvival_of_pos_of_nonneg hu hy, Real.div_rpow hv_p.le hu_p.le, mul_div_assoc]
  refine (hd_rpow.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show θ - 1 - 1 = θ - 2 by ring, Real.div_rpow hv_pos.le hu_pos.le]
  have hu_combine : (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 2) *
      (1 - Real.exp (-b₁ * x ^ a)) ^ 2 = (1 - Real.exp (-b₁ * x ^ a)) ^ θ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hu_pos]
    congr 1; push_cast; ring
  have hu_neg : ((1 - Real.exp (-b₁ * x ^ a)) ^ θ)⁻¹ =
      (1 - Real.exp (-b₁ * x ^ a)) ^ (-θ) := (Real.rpow_neg hu_pos.le θ).symm
  have hu2_ne : (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hu_pos _).ne'
  rw [← hu_neg, ← hu_combine, hexp_split]
  field_simp [hu_pos.ne', hu2_ne]

/-- Evaluation of $\partial_x S(y \mid x)$ via `deriv` for $x > 0$ and $y \ge 0$ with
$b_1, b_2 > 0$. -/
theorem deriv_bgwCondSurvival_left {b₁ b₂ x y : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hx : 0 < x) (hy : 0 ≤ y) (a θ : ℝ) :
    deriv (fun u ↦ bgwCondSurvival a b₁ b₂ θ u y) x =
      (θ - 1) * a * b₁ * x ^ (a - 1) * (Real.exp (-b₂ * y ^ a) - 1) *
        (1 - Real.exp (-b₁ * x ^ a)) ^ (-θ) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) :=
  (hasDerivAt_bgwCondSurvival_left hb₁ hb₂ hx hy a θ).deriv

/-- Nonnegativity $\partial_x S(y \mid x) \ge 0$ of the conditional survival derivative for
$a, b_1, b_2 > 0$, $\theta \le 1$, $x > 0$, and $y \ge 0$. -/
theorem deriv_bgwCondSurvival_left_nonneg {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ deriv (fun u ↦ bgwCondSurvival a b₁ b₂ θ u y) x := by
  rw [deriv_bgwCondSurvival_left hb₁ hb₂ hx hy]
  have hbx : 0 < b₁ * x ^ a := mul_pos hb₁ (Real.rpow_pos_of_pos hx a)
  have hby : 0 ≤ b₂ * y ^ a := mul_nonneg hb₂.le (Real.rpow_nonneg hy a)
  have hz : 0 < bgwZ a b₁ b₂ x y := by rw [bgwZ_apply]; linarith
  have hu_pos : 0 < 1 - Real.exp (-b₁ * x ^ a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hv_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have hexp_le : Real.exp (-b₂ * y ^ a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : (θ - 1) * a * b₁ * x ^ (a - 1) * (Real.exp (-b₂ * y ^ a) - 1) =
      (1 - θ) * a * b₁ * x ^ (a - 1) * (1 - Real.exp (-b₂ * y ^ a)) := by ring
  rw [hprod]
  have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have : 0 ≤ 1 - Real.exp (-b₂ * y ^ a) := sub_nonneg.mpr hexp_le
  positivity

/-- Positive regression dependence (`ProbabilityTheory.IsPosRegressionDepKernel`) of the BGW
conditional survival kernel `bgwCondSurvival a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $\theta \le 1$:
for every $y \in \mathbb{R}$, $x \mapsto S(y \mid x)$ is monotone on $(0, \infty)$. -/
theorem isPosRegressionDepKernel_bgwCondSurvival {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ1 : θ ≤ 1) :
    IsPosRegressionDepKernel (bgwCondSurvival a b₁ b₂ θ) := by
  rw [isPosRegressionDepKernel_iff]
  intro y
  by_cases hy : y < 0
  · intro x₁ _hx₁ x₂ _hx₂ _hle
    dsimp only
    rw [bgwCondSurvival_of_neg hy, bgwCondSurvival_of_neg hy]
  · have hy_nn : 0 ≤ y := not_lt.mp hy
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x ↦ (θ - 1) * a * b₁ * x ^ (a - 1) * (Real.exp (-b₂ * y ^ a) - 1) *
        (1 - Real.exp (-b₁ * x ^ a)) ^ (-θ) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2))
      (convex_Ioi (0 : ℝ))
      (fun x hx ↦
        (hasDerivAt_bgwCondSurvival_left hb₁ hb₂ hx hy_nn a θ).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioi] at hx
      exact (hasDerivAt_bgwCondSurvival_left hb₁ hb₂ hx hy_nn a θ).hasDerivWithinAt
    · rw [interior_Ioi] at hx
      rw [← deriv_bgwCondSurvival_left hb₁ hb₂ hx hy_nn a θ]
      exact deriv_bgwCondSurvival_left_nonneg ha hb₁ hb₂ hθ1 hx hy_nn

/-- Direct positive regression dependence (`ProbabilityTheory.IsPosRegressionDepKernel`) of the
Markov conditional distribution kernel `bgwCondKernel a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$: for every $y \in \mathbb{R}$, $x \mapsto \kappa(x)((y, \infty))$ is monotone
on $(0, \infty)$. -/
theorem isPosRegressionDepKernel_bgwCondKernel {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsPosRegressionDepKernel (fun x y ↦ (bgwCondKernel a b₁ b₂ θ x).real (Set.Ioi y)) := by
  rw [isPosRegressionDepKernel_iff]
  intro y x₁ hx₁ x₂ hx₂ hle
  dsimp only
  rw [measureReal_bgwCondKernel_Ioi ha hb₁ hb₂ hθ0 hθ1 hx₁ y,
    measureReal_bgwCondKernel_Ioi ha hb₁ hb₂ hθ0 hθ1 hx₂ y]
  exact (isPosRegressionDepKernel_iff.mp
    (isPosRegressionDepKernel_bgwCondSurvival ha hb₁ hb₂ hθ1)) y hx₁ hx₂ hle

private lemma finset_chebyshev_antitone {s : Finset ℕ} {w f g : ℕ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : Antitone f) (hg : Antitone g) :
    (∑ i ∈ s, w i * f i) * (∑ j ∈ s, w j * g j) ≤
      (∑ i ∈ s, w i) * (∑ j ∈ s, w j * (f j * g j)) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j)) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hfg : 0 ≤ (f i - f j) * (g i - g j) := by
      rcases le_total i j with hij | hji
      · exact mul_nonneg (sub_nonneg.mpr (hf hij)) (sub_nonneg.mpr (hg hij))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hji)) (sub_nonpos.mpr (hg hji))
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) hfg
  have hid : (∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j))) =
      2 * ((∑ i ∈ s, w i) * (∑ j ∈ s, w j * (f j * g j)) -
        (∑ i ∈ s, w i * f i) * (∑ j ∈ s, w j * g j)) := by
    have hexp : ∀ i j, w i * w j * ((f i - f j) * (g i - g j)) =
        (w i * (f i * g i)) * w j + w i * (w j * (f j * g j)) -
          (w i * f i) * (w j * g j) - (w i * g i) * (w j * f j) := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Explicit survival dominance $S_X(x)\,S_Y(y) \le S(x, y)$ across all $(x, y) \in \mathbb{R}^2$
for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$, proved directly from the joint and marginal survival
expansions. -/
theorem ewSurvival_mul_ewSurvival_le_bgwSurvival {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    ewSurvival a b₁ θ x * ewSurvival a b₂ θ y ≤ bgwSurvival a b₁ b₂ θ x y := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · let w : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1)
      let fx : ℕ → ℝ := fun j ↦ Real.exp (-((j + 1 : ℝ) * (b₁ * x ^ a)))
      let fy : ℕ → ℝ := fun j ↦ Real.exp (-((j + 1 : ℝ) * (b₂ * y ^ a)))
      have hw_nn : ∀ j : ℕ, 0 ≤ w j := sibuyaTermNonneg hθ0.le hθ1
      have hbx : 0 ≤ b₁ * x ^ a := mul_nonneg hb₁.le (Real.rpow_nonneg hx a)
      have hby : 0 ≤ b₂ * y ^ a := mul_nonneg hb₂.le (Real.rpow_nonneg hy a)
      have hfx_anti : Antitone fx := fun i j hij ↦ by
        dsimp only [fx]
        exact Real.exp_le_exp.mpr (by
          have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
          nlinarith)
      have hfy_anti : Antitone fy := fun i j hij ↦ by
        dsimp only [fy]
        exact Real.exp_le_exp.mpr (by
          have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
          nlinarith)
      have hsum_w : HasSum w 1 := hasSum_sibuyaTerm_one hθ0
      have hsum_x : HasSum (fun j ↦ w j * fx j) (ewSurvival a b₁ θ x) := by
        rw [← bgwSurvival_of_nonpos_right ha hθ0 le_rfl b₁ b₂ x]
        refine (hasSum_bgwSurvival ha hb₁ hb₂ hθ0 hx le_rfl).congr_fun fun j ↦ ?_
        dsimp only [w, fx]
        rw [bgwZ_apply, Real.zero_rpow ha.ne', mul_zero, add_zero]
      have hsum_y : HasSum (fun j ↦ w j * fy j) (ewSurvival a b₂ θ y) := by
        rw [← bgwSurvival_of_nonpos_left ha hθ0 le_rfl b₁ b₂ y]
        refine (hasSum_bgwSurvival ha hb₁ hb₂ hθ0 le_rfl hy).congr_fun fun j ↦ ?_
        dsimp only [w, fy]
        rw [bgwZ_apply, Real.zero_rpow ha.ne', mul_zero, zero_add]
      have hsum_xy : HasSum (fun j ↦ w j * (fx j * fy j)) (bgwSurvival a b₁ b₂ θ x y) := by
        refine (hasSum_bgwSurvival ha hb₁ hb₂ hθ0 hx hy).congr_fun fun j ↦ ?_
        dsimp only [w, fx, fy]
        rw [← Real.exp_add, bgwZ_apply]
        congr 2; ring
      have hlim_l := hsum_x.tendsto_sum_nat.mul hsum_y.tendsto_sum_nat
      have hlim_r := hsum_w.tendsto_sum_nat.mul hsum_xy.tendsto_sum_nat
      have hle := le_of_tendsto_of_tendsto' hlim_l hlim_r fun K ↦
        finset_chebyshev_antitone (fun i _ ↦ hw_nn i) hfx_anti hfy_anti
      simpa only [one_mul] using hle
    · rw [ewSurvival_of_neg (not_le.mp hy), mul_one, bgwSurvival_of_neg_right (not_le.mp hy)]
  · rw [ewSurvival_of_neg (not_le.mp hx), one_mul, bgwSurvival_of_neg_left (not_le.mp hx)]

/-- Explicit cumulative distribution dominance $F_X(x)\,F_Y(y) \le F(x, y)$ across all
$(x, y) \in \mathbb{R}^2$ for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem ewCDF_mul_ewCDF_le_bgwCDF {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    ewCDF a b₁ θ x * ewCDF a b₂ θ y ≤ bgwCDF a b₁ b₂ θ x y := by
  have hs := ewSurvival_mul_ewSurvival_le_bgwSurvival ha hb₁ hb₂ hθ0 hθ1 x y
  rw [ewSurvival_eq_one_sub_ewCDF, ewSurvival_eq_one_sub_ewCDF, bgwSurvival_def] at hs
  linarith

/-- Positive quadrant dependence (`ProbabilityTheory.IsPosQuadrantDep`) of
`bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem isPosQuadrantDep_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsPosQuadrantDep (bgwMeasure a b₁ b₂ θ) := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  rw [isPosQuadrantDep_iff_jointSurvival]
  intro x y
  rw [fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1,
    snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1,
    cdf_ewMeasure_eq ha hb₁ hθ0 x, cdf_ewMeasure_eq ha hb₂ hθ0 y,
    ← ewSurvival_eq_one_sub_ewCDF, ← ewSurvival_eq_one_sub_ewCDF,
    jointSurvival_bgwMeasure_eq ha hb₁ hb₂ hθ0 hθ1 x y]
  exact ewSurvival_mul_ewSurvival_le_bgwSurvival ha hb₁ hb₂ hθ0 hθ1 x y

/-- Nonnegativity of the covariance $\mathrm{Cov}(X, Y) \ge 0$ of `Prod.fst` and `Prod.snd` under
`bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$, deduced from positive
quadrant dependence via Hoeffding's covariance identity. -/
theorem covariance_fst_snd_bgwMeasure_nonneg {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 ≤ cov[Prod.fst, Prod.snd; bgwMeasure a b₁ b₂ θ] := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  exact (isPosQuadrantDep_bgwMeasure ha hb₁ hb₂ hθ0 hθ1).covariance_fst_snd_nonneg
    (memLp_fst_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)
    (memLp_snd_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)

/-- Nonnegativity of the Pearson linear correlation coefficient between `Prod.fst` and `Prod.snd`
under `bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem pearsonCorr_fst_snd_bgwMeasure_nonneg {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 ≤ pearsonCorr Prod.fst Prod.snd (bgwMeasure a b₁ b₂ θ) := by
  rw [pearsonCorr_def]
  exact div_nonneg (covariance_fst_snd_bgwMeasure_nonneg ha hb₁ hb₂ hθ0 hθ1)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### 3. Basu hazard rate, Johnson--Kotz hazard gradient, and bivariate DHR analysis -/

/-- Basu bivariate hazard rate $h(x, y) = f(x, y) / S(x, y)$ of
$\mathrm{BGW}(a, b_1, b_2, \theta)$. -/
def bgwHazardRate (a b₁ b₂ θ x y : ℝ) : ℝ :=
  bgwPDFReal a b₁ b₂ θ x y / bgwSurvival a b₁ b₂ θ x y

/-- Definitional expansion of `bgwHazardRate`. -/
theorem bgwHazardRate_def (a b₁ b₂ θ x y : ℝ) :
    bgwHazardRate a b₁ b₂ θ x y = bgwPDFReal a b₁ b₂ θ x y / bgwSurvival a b₁ b₂ θ x y := by
  rfl

/-- Closed-form evaluation of `bgwHazardRate` on $(0, \infty)^2$ at valid parameters:
$$h(x, y) = \frac{\theta a^2 b_1 b_2 x^{a-1} y^{a-1} e^{-Z(x, y)}
  (1 - e^{-Z(x, y)})^{\theta - 2} (1 - \theta e^{-Z(x, y)})}
  {1 - (1 - e^{-Z(x, y)})^\theta}.$$ -/
@[simp, grind =]
theorem bgwHazardRate_of_pos {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    bgwHazardRate a b₁ b₂ θ x y =
      (θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) /
        (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ) := by
  rw [bgwHazardRate_def, bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy,
    bgwSurvival_of_nonneg hx.le hy.le]

/-- `bgwHazardRate` vanishes when $x \le 0$. -/
@[simp, grind =]
theorem bgwHazardRate_of_nonpos_left {x : ℝ} (hx : x ≤ 0) (a b₁ b₂ θ y : ℝ) :
    bgwHazardRate a b₁ b₂ θ x y = 0 := by
  rw [bgwHazardRate_def, bgwPDFReal_of_nonpos_left hx, zero_div]

/-- `bgwHazardRate` vanishes when $y \le 0$. -/
@[simp, grind =]
theorem bgwHazardRate_of_nonpos_right {y : ℝ} (hy : y ≤ 0) (a b₁ b₂ θ x : ℝ) :
    bgwHazardRate a b₁ b₂ θ x y = 0 := by
  rw [bgwHazardRate_def, bgwPDFReal_of_nonpos_right hy, zero_div]

/-- Pointwise nonnegativity of `bgwHazardRate` at positive rates and dependence parameter. -/
theorem bgwHazardRate_nonneg {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ)
    (a x y : ℝ) :
    0 ≤ bgwHazardRate a b₁ b₂ θ x y :=
  div_nonneg (bgwPDFReal_nonneg a b₁ b₂ θ x y) (bgwSurvival_pos hb₁ hb₂ hθ0 x y).le

/-- Symmetry of `bgwHazardRate` under coordinate and rate swap. -/
theorem bgwHazardRate_swap (a b₁ b₂ θ x y : ℝ) :
    bgwHazardRate a b₂ b₁ θ y x = bgwHazardRate a b₁ b₂ θ x y := by
  rw [bgwHazardRate_def, bgwHazardRate_def, bgwPDFReal_swap, bgwSurvival_swap]

/-- At $\theta = 1$, the Basu bivariate hazard rate factors across all real parameters and
coordinates into the product of the two marginal Weibull failure rates. -/
theorem bgwHazardRate_theta_one (a b₁ b₂ x y : ℝ) :
    bgwHazardRate a b₁ b₂ 1 x y =
      (ewPDFReal a b₁ 1 x / ewSurvival a b₁ 1 x) *
        (ewPDFReal a b₂ 1 y / ewSurvival a b₂ 1 y) := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂
  · rcases hv with ⟨ha, hb₁, hb₂⟩
    by_cases hx : 0 < x
    · by_cases hy : 0 < y
      · rw [bgwHazardRate_of_pos ha hb₁ hb₂ one_pos le_rfl hx hy,
          ewPDFReal_of_pos ha hb₁ one_pos hx, ewPDFReal_of_pos ha hb₂ one_pos hy,
          ewSurvival_of_nonneg hx.le, ewSurvival_of_nonneg hy.le]
        have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
        have h1e_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
        simp only [show (1 : ℝ) - 2 = -1 by ring, sub_self, Real.rpow_zero, Real.rpow_one,
          one_mul, mul_one, sub_sub_cancel]
        rw [Real.rpow_neg_one, mul_assoc _ ((1 - Real.exp (-bgwZ a b₁ b₂ x y))⁻¹),
          inv_mul_cancel₀ h1e_pos.ne', mul_one]
        field_simp [(Real.exp_pos (-bgwZ a b₁ b₂ x y)).ne',
          (Real.exp_pos (-b₁ * x ^ a)).ne', (Real.exp_pos (-b₂ * y ^ a)).ne']
      · rw [bgwHazardRate_of_nonpos_right (not_lt.mp hy), ewPDFReal_of_nonpos (not_lt.mp hy),
          zero_div, mul_zero]
    · rw [bgwHazardRate_of_nonpos_left (not_lt.mp hx), ewPDFReal_of_nonpos (not_lt.mp hx),
        zero_div, zero_mul]
  · have hnv : ¬ (0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) :=
      fun h ↦ hv ⟨h.1, h.2.1, h.2.2.1⟩
    rw [bgwHazardRate_def, bgwPDFReal_of_not_valid hnv, zero_div]
    rcases not_and_or.mp hv with ha | hb
    · rw [ewPDFReal_of_shape_nonpos (not_lt.mp ha), zero_div, zero_mul]
    · rcases not_and_or.mp hb with hb₁ | hb₂
      · rw [ewPDFReal_of_rate_nonpos (not_lt.mp hb₁), zero_div, zero_mul]
      · rw [ewPDFReal_of_rate_nonpos (not_lt.mp hb₂), zero_div, mul_zero]

/-- Explicit Weibull product form of `bgwHazardRate` at $\theta = 1$ on $(0, \infty)^2$. -/
theorem bgwHazardRate_theta_one_of_pos {a b₁ b₂ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hx : 0 < x) (hy : 0 < y) :
    bgwHazardRate a b₁ b₂ 1 x y = (a * b₁ * x ^ (a - 1)) * (a * b₂ * y ^ (a - 1)) := by
  rw [bgwHazardRate_theta_one, ewPDFReal_of_pos ha hb₁ one_pos hx,
    ewPDFReal_of_pos ha hb₂ one_pos hy, ewSurvival_of_nonneg hx.le, ewSurvival_of_nonneg hy.le]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_one, sub_sub_cancel]
  field_simp [(Real.exp_pos (-b₁ * x ^ a)).ne', (Real.exp_pos (-b₂ * y ^ a)).ne']

/-- First Johnson--Kotz hazard gradient component $\eta_1(x, y) = -\partial_x \ln S(x, y)$ of
$\mathrm{BGW}(a, b_1, b_2, \theta)$: equals
$$\frac{\theta a b_1 x^{a-1} e^{-Z(x, y)} (1 - e^{-Z(x, y)})^{\theta - 1}}
  {1 - (1 - e^{-Z(x, y)})^\theta}$$
for $a, b_1, b_2 > 0$, $0 < \theta \le 1$, $x > 0$, and $y \ge 0$, and $0$ otherwise. -/
def bgwHazardGrad₁ (a b₁ b₂ θ x y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 ≤ y then
    (θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
      (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) /
      (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)
  else 0

/-- Definitional expansion of `bgwHazardGrad₁`. -/
theorem bgwHazardGrad₁_def (a b₁ b₂ θ x y : ℝ) :
    bgwHazardGrad₁ a b₁ b₂ θ x y =
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 ≤ y then
        (θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) /
          (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)
      else 0 := by rfl

/-- Evaluation of `bgwHazardGrad₁` for $x > 0$ and $y \ge 0$ at valid parameters. -/
@[simp, grind =]
theorem bgwHazardGrad₁_of_pos_of_nonneg {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    bgwHazardGrad₁ a b₁ b₂ θ x y =
      (θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) /
        (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ) := by
  simp [bgwHazardGrad₁_def, ha, hb₁, hb₂, hθ0, hθ1, hx, hy]

/-- `bgwHazardGrad₁` vanishes when $x \le 0$. -/
@[simp, grind =]
theorem bgwHazardGrad₁_of_nonpos_left {x : ℝ} (hx : x ≤ 0) (a b₁ b₂ θ y : ℝ) :
    bgwHazardGrad₁ a b₁ b₂ θ x y = 0 := by simp [bgwHazardGrad₁_def, not_lt.mpr hx]

/-- `bgwHazardGrad₁` vanishes when $y < 0$. -/
@[simp, grind =]
theorem bgwHazardGrad₁_of_neg_right {y : ℝ} (hy : y < 0) (a b₁ b₂ θ x : ℝ) :
    bgwHazardGrad₁ a b₁ b₂ θ x y = 0 := by simp [bgwHazardGrad₁_def, not_le.mpr hy]

/-- Second Johnson--Kotz hazard gradient component $\eta_2(x, y) = -\partial_y \ln S(x, y)$ of
$\mathrm{BGW}(a, b_1, b_2, \theta)$: equals
$$\frac{\theta a b_2 y^{a-1} e^{-Z(x, y)} (1 - e^{-Z(x, y)})^{\theta - 1}}
  {1 - (1 - e^{-Z(x, y)})^\theta}$$
for $a, b_1, b_2 > 0$, $0 < \theta \le 1$, $x \ge 0$, and $y > 0$, and $0$ otherwise. -/
def bgwHazardGrad₂ (a b₁ b₂ θ x y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ x ∧ 0 < y then
    (θ * a * b₂ * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
      (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) /
      (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)
  else 0

/-- Definitional expansion of `bgwHazardGrad₂`. -/
theorem bgwHazardGrad₂_def (a b₁ b₂ θ x y : ℝ) :
    bgwHazardGrad₂ a b₁ b₂ θ x y =
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ x ∧ 0 < y then
        (θ * a * b₂ * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) /
          (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)
      else 0 := by rfl

/-- Evaluation of `bgwHazardGrad₂` for $x \ge 0$ and $y > 0$ at valid parameters. -/
@[simp, grind =]
theorem bgwHazardGrad₂_of_nonneg_of_pos {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x) (hy : 0 < y) :
    bgwHazardGrad₂ a b₁ b₂ θ x y =
      (θ * a * b₂ * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) /
        (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ) := by
  simp [bgwHazardGrad₂_def, ha, hb₁, hb₂, hθ0, hθ1, hx, hy]

/-- `bgwHazardGrad₂` vanishes when $x < 0$. -/
@[simp, grind =]
theorem bgwHazardGrad₂_of_neg_left {x : ℝ} (hx : x < 0) (a b₁ b₂ θ y : ℝ) :
    bgwHazardGrad₂ a b₁ b₂ θ x y = 0 := by simp [bgwHazardGrad₂_def, not_le.mpr hx]

/-- `bgwHazardGrad₂` vanishes when $y \le 0$. -/
@[simp, grind =]
theorem bgwHazardGrad₂_of_nonpos_right {y : ℝ} (hy : y ≤ 0) (a b₁ b₂ θ x : ℝ) :
    bgwHazardGrad₂ a b₁ b₂ θ x y = 0 := by simp [bgwHazardGrad₂_def, not_lt.mpr hy]

/-- Coordinate-swap duality relating `bgwHazardGrad₂` and `bgwHazardGrad₁`. -/
theorem bgwHazardGrad₂_eq_swap (a b₁ b₂ θ x y : ℝ) :
    bgwHazardGrad₂ a b₁ b₂ θ x y = bgwHazardGrad₁ a b₂ b₁ θ y x := by
  rw [bgwHazardGrad₂_def, bgwHazardGrad₁_def, bgwZ_swap]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2,
      h1.2.2.2.2.2.1⟩ h2
  · exact absurd ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.2,
      h2.2.2.2.2.2.1⟩ h1
  · rfl

/-- Logarithmic partial derivative `HasDerivAt` of `bgwSurvival` in its first coordinate for
$x > 0$ and $y \ge 0$ at valid parameters:
$\partial_x \ln S(x, y) = -\eta_1(x, y)$. -/
theorem hasDerivAt_log_bgwSurvival_left {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun u ↦ Real.log (bgwSurvival a b₁ b₂ θ u y))
      (-bgwHazardGrad₁ a b₁ b₂ θ x y) x := by
  have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy (Or.inl hx)
  have hexp_pos : 0 < Real.exp (-bgwZ a b₁ b₂ x y) := Real.exp_pos _
  have h1e_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have hs_pos : 0 < 1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ :=
    sub_pos.mpr (Real.rpow_lt_one h1e_pos.le (sub_lt_self 1 hexp_pos) hθ0)
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ a) (a * x ^ (a - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd_z : HasDerivAt (fun u : ℝ ↦ -bgwZ a b₁ b₂ u y) (-(a * b₁ * x ^ (a - 1))) x := by
    have h := ((hd_pow.const_mul b₁).add_const (b₂ * y ^ a)).fun_neg
    exact (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp only [bgwZ_apply])).congr_deriv (by ring)
  have hd_inner : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-bgwZ a b₁ b₂ u y))
      (a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y)) x :=
    (hd_z.exp.const_sub 1).congr_deriv (by ring)
  have hd_surv : HasDerivAt (fun u : ℝ ↦ 1 - (1 - Real.exp (-bgwZ a b₁ b₂ u y)) ^ θ)
      (-(θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1))) x :=
    ((hd_inner.rpow_const (p := θ) (Or.inl h1e_pos.ne')).const_sub 1).congr_deriv (by ring)
  have hd_log := hd_surv.log hs_pos.ne'
  have heq : (fun u : ℝ ↦ Real.log (bgwSurvival a b₁ b₂ θ u y)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ Real.log (1 - (1 - Real.exp (-bgwZ a b₁ b₂ u y)) ^ θ) := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    rw [bgwSurvival_of_nonneg hu.le hy]
  refine (hd_log.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [bgwHazardGrad₁_of_pos_of_nonneg ha hb₁ hb₂ hθ0 hθ1 hx hy, neg_div]

/-- Identification $-\partial_x \ln S(x, y) = \eta_1(x, y)$ on $x > 0$, $y \ge 0$ at valid
parameters. -/
theorem neg_deriv_log_bgwSurvival_left {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    -deriv (fun u ↦ Real.log (bgwSurvival a b₁ b₂ θ u y)) x = bgwHazardGrad₁ a b₁ b₂ θ x y := by
  rw [(hasDerivAt_log_bgwSurvival_left ha hb₁ hb₂ hθ0 hθ1 hx hy).deriv, neg_neg]

/-- Logarithmic partial derivative `HasDerivAt` of `bgwSurvival` in its second coordinate for
$x \ge 0$ and $y > 0$ at valid parameters:
$\partial_y \ln S(x, y) = -\eta_2(x, y)$. -/
theorem hasDerivAt_log_bgwSurvival_right {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x) (hy : 0 < y) :
    HasDerivAt (fun v ↦ Real.log (bgwSurvival a b₁ b₂ θ x v))
      (-bgwHazardGrad₂ a b₁ b₂ θ x y) y := by
  have hswap : (fun v ↦ Real.log (bgwSurvival a b₁ b₂ θ x v)) =
      fun v ↦ Real.log (bgwSurvival a b₂ b₁ θ v x) := by
    ext v; rw [bgwSurvival_swap]
  rw [hswap, bgwHazardGrad₂_eq_swap]
  exact hasDerivAt_log_bgwSurvival_left ha hb₂ hb₁ hθ0 hθ1 hy hx

/-- Identification $-\partial_y \ln S(x, y) = \eta_2(x, y)$ on $x \ge 0$, $y > 0$ at valid
parameters. -/
theorem neg_deriv_log_bgwSurvival_right {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x) (hy : 0 < y) :
    -deriv (fun v ↦ Real.log (bgwSurvival a b₁ b₂ θ x v)) y = bgwHazardGrad₂ a b₁ b₂ θ x y := by
  rw [(hasDerivAt_log_bgwSurvival_right ha hb₁ hb₂ hθ0 hθ1 hx hy).deriv, neg_neg]

/-- Conditional hazard rate representation of `bgwHazardGrad₁`: for $x > 0$ and $y \ge 0$ at
valid parameters, $\eta_1(x, y) = f_X(x) S(y \mid x) / S(x, y)$. -/
theorem ewPDFReal_mul_bgwCondSurvival_div_bgwSurvival {a b₁ b₂ θ x y : ℝ} (ha : 0 < a)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    ewPDFReal a b₁ θ x * bgwCondSurvival a b₁ b₂ θ x y / bgwSurvival a b₁ b₂ θ x y =
      bgwHazardGrad₁ a b₁ b₂ θ x y := by
  rw [ewPDFReal_mul_bgwCondSurvival ha hb₁ hθ0 hx hy, bgwSurvival_of_nonneg hx.le hy,
    bgwHazardGrad₁_of_pos_of_nonneg ha hb₁ hb₂ hθ0 hθ1 hx hy]

private lemma antitoneOn_ewHazardCore_local {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    AntitoneOn
      (fun z : ℝ ↦
        θ * Real.exp (-z) * (1 - Real.exp (-z)) ^ (θ - 1) / (1 - (1 - Real.exp (-z)) ^ θ))
      (Set.Ioi 0) := by
  let ψ : ℝ → ℝ := fun u ↦ (1 - u) * u ^ (θ - 1) / (1 - u ^ θ)
  have hψ_anti : AntitoneOn ψ (Set.Ioo 0 1) := by
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt ψ (u ^ (θ - 2) * (u ^ θ - θ * u - (1 - θ)) / (1 - u ^ θ) ^ 2) u := by
      intro u ⟨hu0, hu1⟩
      have hB_pos : 0 < 1 - u ^ θ := sub_pos.mpr (Real.rpow_lt_one hu0.le hu1 hθ0)
      have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      have hd_pow1 : HasDerivAt (fun t : ℝ ↦ t ^ (θ - 1)) ((θ - 1) * u ^ (θ - 2)) u := by
        simpa [show θ - 1 - 1 = θ - 2 by ring] using
          (hasDerivAt_id u).rpow_const (p := θ - 1) (Or.inl hu0.ne')
      have hdA : HasDerivAt (fun t : ℝ ↦ (1 - t) * t ^ (θ - 1))
          (u ^ (θ - 2) * (θ - 1 - θ * u)) u := by
        refine (hd_sub.mul hd_pow1).congr_deriv ?_
        have hrpow : u ^ (θ - 1) = u ^ (θ - 2) * u := by
          rw [show θ - 1 = (θ - 2) + 1 by ring, Real.rpow_add hu0, Real.rpow_one]
        rw [hrpow]; ring
      have hdB : HasDerivAt (fun t : ℝ ↦ 1 - t ^ θ) (-(θ * u ^ (θ - 1))) u := by
        have h := ((hasDerivAt_id u).rpow_const (p := θ) (Or.inl hu0.ne')).const_sub 1
        exact h.congr_deriv (by simp only [id_eq]; ring)
      refine (hdA.div hdB hB_pos.ne').congr_deriv ?_
      congr 1
      have hrpow2 : u ^ (θ - 1) * u ^ (θ - 1) = u ^ (θ - 2) * u ^ θ := by
        rw [← Real.rpow_add hu0, show (θ - 1) + (θ - 1) = (θ - 2) + θ by ring,
          Real.rpow_add hu0]
      calc
        u ^ (θ - 2) * (θ - 1 - θ * u) * (1 - u ^ θ) -
            (1 - u) * u ^ (θ - 1) * -(θ * u ^ (θ - 1))
            = u ^ (θ - 2) * (θ - 1 - θ * u) * (1 - u ^ θ) +
                θ * (1 - u) * (u ^ (θ - 1) * u ^ (θ - 1)) := by ring
        _ = u ^ (θ - 2) * (u ^ θ - θ * u - (1 - θ)) := by rw [hrpow2]; ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u ↦ u ^ (θ - 2) * (u ^ θ - θ * u - (1 - θ)) / (1 - u ^ θ) ^ 2)
      (convex_Ioo 0 1)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ioo] at hu
      exact (hderiv u hu).hasDerivWithinAt
    · rw [interior_Ioo] at hu
      rcases hu with ⟨hu0, _hu1⟩
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_nonneg.mpr hθ1)
        hu0.le zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at hamgm
      have hnum : u ^ (θ - 2) * (u ^ θ - θ * u - (1 - θ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hu0 _).le (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  intro z₁ hz₁ z₂ hz₂ hz
  have hz₁_pos : 0 < z₁ := hz₁
  have hz₂_pos : 0 < z₂ := hz₂
  let u₁ := 1 - Real.exp (-z₁)
  let u₂ := 1 - Real.exp (-z₂)
  have hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz₁_pos)),
      sub_lt_self 1 (Real.exp_pos _)⟩
  have hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz₂_pos)),
      sub_lt_self 1 (Real.exp_pos _)⟩
  have hu₁₂ : u₁ ≤ u₂ := by
    dsimp only [u₁, u₂]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hz)]
  have hle := mul_le_mul_of_nonneg_left (hψ_anti hu₁ hu₂ hu₁₂) hθ0.le
  dsimp only [ψ, u₁, u₂] at hle ⊢
  simp only [sub_sub_cancel] at hle
  convert hle using 1 <;> ring

/-- Antitonicity of `y ↦ bgwHazardGrad₁ a b₁ b₂ θ x y` on $[0, \infty)$ for every $x > 0$ at
valid parameters. -/
theorem antitoneOn_bgwHazardGrad₁_right {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    AntitoneOn (fun y ↦ bgwHazardGrad₁ a b₁ b₂ θ x y) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hy₁_nn : 0 ≤ y₁ := hy₁
  have hy₂_nn : 0 ≤ y₂ := hy₂
  dsimp only
  rw [bgwHazardGrad₁_of_pos_of_nonneg ha hb₁ hb₂ hθ0 hθ1 hx hy₁_nn,
    bgwHazardGrad₁_of_pos_of_nonneg ha hb₁ hb₂ hθ0 hθ1 hx hy₂_nn]
  have hz₁ : 0 < bgwZ a b₁ b₂ x y₁ := bgwZ_pos hb₁ hb₂ hx.le hy₁_nn (Or.inl hx)
  have hz₂ : 0 < bgwZ a b₁ b₂ x y₂ := bgwZ_pos hb₁ hb₂ hx.le hy₂_nn (Or.inl hx)
  have hz₁₂ : bgwZ a b₁ b₂ x y₁ ≤ bgwZ a b₁ b₂ x y₂ := by
    rw [bgwZ_apply, bgwZ_apply]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₁_nn hy ha.le) hb₂.le) _
  have hcore := antitoneOn_ewHazardCore_local hθ0 hθ1 hz₁ hz₂ hz₁₂
  have hmul := mul_le_mul_of_nonneg_left hcore
    (by positivity : 0 ≤ a * b₁ * x ^ (a - 1))
  dsimp only at hmul
  calc
    (θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y₂) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y₂)) ^ (θ - 1)) /
        (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y₂)) ^ θ)
        = (a * b₁ * x ^ (a - 1)) *
            (θ * Real.exp (-bgwZ a b₁ b₂ x y₂) *
              (1 - Real.exp (-bgwZ a b₁ b₂ x y₂)) ^ (θ - 1) /
              (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y₂)) ^ θ)) := by ring
    _ ≤ (a * b₁ * x ^ (a - 1)) *
          (θ * Real.exp (-bgwZ a b₁ b₂ x y₁) *
            (1 - Real.exp (-bgwZ a b₁ b₂ x y₁)) ^ (θ - 1) /
            (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y₁)) ^ θ)) := hmul
    _ = (θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y₁) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x y₁)) ^ (θ - 1)) /
          (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y₁)) ^ θ) := by ring

/-- Antitonicity of `x ↦ bgwHazardGrad₂ a b₁ b₂ θ x y` on $[0, \infty)$ for every $y > 0$ at
valid parameters. -/
theorem antitoneOn_bgwHazardGrad₂_left {a b₁ b₂ θ y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hy : 0 < y) :
    AntitoneOn (fun x ↦ bgwHazardGrad₂ a b₁ b₂ θ x y) (Set.Ici 0) := by
  have hswap : (fun x ↦ bgwHazardGrad₂ a b₁ b₂ θ x y) =
      fun x ↦ bgwHazardGrad₁ a b₂ b₁ θ y x := funext fun x ↦ bgwHazardGrad₂_eq_swap a b₁ b₂ θ x y
  rw [hswap]
  exact antitoneOn_bgwHazardGrad₁_right ha hb₂ hb₁ hθ0 hθ1 hy

/-- Joint coordinatewise antitonicity of `bgwHazardGrad₁` on $(0, \infty) \times [0, \infty)$ in
the sub-exponential Weibull shape regime $0 < a \le 1$. -/
theorem bgwHazardGrad₁_anti_of_le_one {a b₁ b₂ θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
      bgwHazardGrad₁ a b₁ b₂ θ x₂ y₂ ≤ bgwHazardGrad₁ a b₁ b₂ θ x₁ y₁ := by
  intro x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy
  have hx₂ : 0 < x₂ := hx₁.trans_le hx
  have hy₂ : 0 ≤ y₂ := hy₁.trans hy
  rw [bgwHazardGrad₁_of_pos_of_nonneg ha0 hb₁ hb₂ hθ0 hθ1 hx₁ hy₁,
    bgwHazardGrad₁_of_pos_of_nonneg ha0 hb₁ hb₂ hθ0 hθ1 hx₂ hy₂]
  have hz₁ : 0 < bgwZ a b₁ b₂ x₁ y₁ := bgwZ_pos hb₁ hb₂ hx₁.le hy₁ (Or.inl hx₁)
  have hz₂ : 0 < bgwZ a b₁ b₂ x₂ y₂ := bgwZ_pos hb₁ hb₂ hx₂.le hy₂ (Or.inl hx₂)
  have hz₁₂ : bgwZ a b₁ b₂ x₁ y₁ ≤ bgwZ a b₁ b₂ x₂ y₂ := by
    rw [bgwZ_apply, bgwZ_apply]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₁.le hx ha0.le) hb₁.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₁ hy ha0.le) hb₂.le)
  have hpow : a * b₁ * x₂ ^ (a - 1) ≤ a * b₁ * x₁ ^ (a - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx₁ hx (sub_nonpos.mpr ha1)) (by positivity)
  have hcore := antitoneOn_ewHazardCore_local hθ0 hθ1 hz₁ hz₂ hz₁₂
  have hcore_nn : 0 ≤ θ * Real.exp (-bgwZ a b₁ b₂ x₂ y₂) *
      (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ (θ - 1) /
      (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ θ) := by
    have hexp_pos : 0 < Real.exp (-bgwZ a b₁ b₂ x₂ y₂) := Real.exp_pos _
    have h1e_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz₂))
    have hD_pos : 0 < 1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ θ :=
      sub_pos.mpr (Real.rpow_lt_one h1e_pos.le (sub_lt_self 1 hexp_pos) hθ0)
    positivity
  have hmul := mul_le_mul hpow hcore hcore_nn (by positivity)
  calc
    (θ * a * b₁ * x₂ ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x₂ y₂) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ (θ - 1)) /
        (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ θ)
        = (a * b₁ * x₂ ^ (a - 1)) *
            (θ * Real.exp (-bgwZ a b₁ b₂ x₂ y₂) *
              (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ (θ - 1) /
              (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ θ)) := by ring
    _ ≤ (a * b₁ * x₁ ^ (a - 1)) *
          (θ * Real.exp (-bgwZ a b₁ b₂ x₁ y₁) *
            (1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁)) ^ (θ - 1) /
            (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁)) ^ θ)) := hmul
    _ = (θ * a * b₁ * x₁ ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x₁ y₁) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁)) ^ (θ - 1)) /
          (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁)) ^ θ) := by ring

/-- Planar `AntitoneOn` form of `bgwHazardGrad₁` on $(0, \infty)^2$ for $0 < a \le 1$. -/
theorem antitoneOn_bgwHazardGrad₁_of_le_one {a b₁ b₂ θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    AntitoneOn (Function.uncurry (bgwHazardGrad₁ a b₁ b₂ θ)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  fun _ hp₁ _ _ hp ↦
    bgwHazardGrad₁_anti_of_le_one ha0 ha1 hb₁ hb₂ hθ0 hθ1 hp₁.1 hp.1 hp₁.2.le hp.2

/-- Joint coordinatewise antitonicity of `bgwHazardGrad₂` on $[0, \infty) \times (0, \infty)$ in
the sub-exponential Weibull shape regime $0 < a \le 1$. -/
theorem bgwHazardGrad₂_anti_of_le_one {a b₁ b₂ θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 < y₁ → y₁ ≤ y₂ →
      bgwHazardGrad₂ a b₁ b₂ θ x₂ y₂ ≤ bgwHazardGrad₂ a b₁ b₂ θ x₁ y₁ := by
  intro x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy
  rw [bgwHazardGrad₂_eq_swap, bgwHazardGrad₂_eq_swap]
  exact bgwHazardGrad₁_anti_of_le_one ha0 ha1 hb₂ hb₁ hθ0 hθ1 hy₁ hy hx₁ hx

/-- Planar `AntitoneOn` form of `bgwHazardGrad₂` on $(0, \infty)^2$ for $0 < a \le 1$. -/
theorem antitoneOn_bgwHazardGrad₂_of_le_one {a b₁ b₂ θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    AntitoneOn (Function.uncurry (bgwHazardGrad₂ a b₁ b₂ θ)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  fun _ hp₁ _ _ hp ↦
    bgwHazardGrad₂_anti_of_le_one ha0 ha1 hb₁ hb₂ hθ0 hθ1 hp₁.1.le hp.1 hp₁.2 hp.2

/-- Joint coordinatewise antitonicity of the Basu bivariate hazard rate `bgwHazardRate` on
$(0, \infty)^2$ in the sub-exponential Weibull shape regime $0 < a \le 1$. -/
theorem bgwHazardRate_anti_of_le_one {a b₁ b₂ θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → 0 < y₁ → y₁ ≤ y₂ →
      bgwHazardRate a b₁ b₂ θ x₂ y₂ ≤ bgwHazardRate a b₁ b₂ θ x₁ y₁ := by
  intro x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy
  have hx₂ : 0 < x₂ := hx₁.trans_le hx
  have hy₂ : 0 < y₂ := hy₁.trans_le hy
  have hz₁ : 0 < bgwZ a b₁ b₂ x₁ y₁ := bgwZ_pos hb₁ hb₂ hx₁.le hy₁.le (Or.inl hx₁)
  have hz₂ : 0 < bgwZ a b₁ b₂ x₂ y₂ := bgwZ_pos hb₁ hb₂ hx₂.le hy₂.le (Or.inl hx₂)
  have hz₁₂ : bgwZ a b₁ b₂ x₁ y₁ ≤ bgwZ a b₁ b₂ x₂ y₂ := by
    rw [bgwZ_apply, bgwZ_apply]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₁.le hx ha0.le) hb₁.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₁.le hy ha0.le) hb₂.le)
  have hfactor : ∀ {x y : ℝ} (hxp : 0 < x) (hyp : 0 < y),
      bgwHazardRate a b₁ b₂ θ x y =
        (a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1)) *
          ((θ * Real.exp (-bgwZ a b₁ b₂ x y) *
              (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
              (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)) *
            ((1 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) + θ)) := by
    intro x y hxp hyp
    rw [bgwHazardRate_of_pos ha0 hb₁ hb₂ hθ0 hθ1 hxp hyp]
    have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hxp.le hyp.le (Or.inl hxp)
    have hu_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
    have hrpow : (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) =
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x y)) := by
      rw [show θ - 1 = (θ - 2) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one]
    have hlin : ((1 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) + θ) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) =
        1 - θ * Real.exp (-bgwZ a b₁ b₂ x y) := by
      field_simp [hu_pos.ne']; ring
    rw [hrpow]
    calc
      (θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) /
          (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)
          = (a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1)) *
              ((θ * Real.exp (-bgwZ a b₁ b₂ x y) *
                  (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) /
                  (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)) *
                (((1 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) + θ) *
                  (1 - Real.exp (-bgwZ a b₁ b₂ x y)))) := by rw [hlin]; ring
      _ = (a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1)) *
            ((θ * Real.exp (-bgwZ a b₁ b₂ x y) *
                ((1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
                  (1 - Real.exp (-bgwZ a b₁ b₂ x y))) /
                (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ)) *
              ((1 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x y)) + θ)) := by ring
  rw [hfactor hx₂ hy₂, hfactor hx₁ hy₁]
  have hpow_x : x₂ ^ (a - 1) ≤ x₁ ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hx₁ hx (sub_nonpos.mpr ha1)
  have hpow_y : y₂ ^ (a - 1) ≤ y₁ ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hy₁ hy (sub_nonpos.mpr ha1)
  have hxy_le : a ^ 2 * b₁ * b₂ * x₂ ^ (a - 1) * y₂ ^ (a - 1) ≤
      a ^ 2 * b₁ * b₂ * x₁ ^ (a - 1) * y₁ ^ (a - 1) := by
    have hmul_xy := mul_le_mul hpow_x hpow_y (by positivity) (by positivity)
    have hmul_c := mul_le_mul_of_nonneg_left hmul_xy (by positivity : 0 ≤ a ^ 2 * b₁ * b₂)
    linarith
  have hcore := antitoneOn_ewHazardCore_local hθ0 hθ1 hz₁ hz₂ hz₁₂
  have hu₁_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz₁))
  have hu₂_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz₂))
  have hu₁₂ : 1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁) ≤ 1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hz₁₂)]
  have haux_le : (1 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) + θ ≤
      (1 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁)) + θ := by
    linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hθ1) hu₁_pos hu₁₂]
  have hD₂_pos : 0 < 1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ θ :=
    sub_pos.mpr (Real.rpow_lt_one hu₂_pos.le (sub_lt_self 1 (Real.exp_pos _)) hθ0)
  have hcore_nn : 0 ≤ θ * Real.exp (-bgwZ a b₁ b₂ x₂ y₂) *
      (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ (θ - 1) /
      (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) ^ θ) := by positivity
  have haux_nn : 0 ≤ (1 - θ) / (1 - Real.exp (-bgwZ a b₁ b₂ x₂ y₂)) + θ := by
    have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    positivity
  have hcore_nn₁ : 0 ≤ θ * Real.exp (-bgwZ a b₁ b₂ x₁ y₁) *
      (1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁)) ^ (θ - 1) /
      (1 - (1 - Real.exp (-bgwZ a b₁ b₂ x₁ y₁)) ^ θ) := hcore_nn.trans hcore
  have hright := mul_le_mul hcore haux_le haux_nn hcore_nn₁
  exact mul_le_mul hxy_le hright (mul_nonneg hcore_nn haux_nn) (by positivity)

/-- Planar `AntitoneOn` form of `bgwHazardRate` on $(0, \infty)^2$ for $0 < a \le 1$. -/
theorem antitoneOn_bgwHazardRate_of_le_one {a b₁ b₂ θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    AntitoneOn (Function.uncurry (bgwHazardRate a b₁ b₂ θ)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  fun _ hp₁ _ _ hp ↦
    bgwHazardRate_anti_of_le_one ha0 ha1 hb₁ hb₂ hθ0 hθ1 hp₁.1 hp.1 hp₁.2 hp.2

private lemma rpow_add_sub_rpow_anti_of_le_one {a x₁ x₂ t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (ht : 0 ≤ t) :
    (x₂ + t) ^ a - x₂ ^ a ≤ (x₁ + t) ^ a - x₁ ^ a := by
  let g : ℝ → ℝ := fun u ↦ (u + t) ^ a - u ^ a
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (((continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr ha0.le).sub
      (continuous_id.rpow_const fun _ ↦ Or.inr ha0.le)).continuousOn
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u ↦ a * (u + t) ^ (a - 1) - a * u ^ (a - 1))
      (convex_Ici 0) hg_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ici] at hu
      have hu_pos : 0 < u := hu
      have hu_t : 0 < u + t := add_pos_of_pos_of_nonneg hu_pos ht
      have hd1 : HasDerivAt (fun v : ℝ ↦ (v + t) ^ a) (a * (u + t) ^ (a - 1)) u := by
        simpa using ((hasDerivAt_id u).add_const t).rpow_const (Or.inl hu_t.ne')
      have hd2 : HasDerivAt (fun v : ℝ ↦ v ^ a) (a * u ^ (a - 1)) u := by
        simpa using (hasDerivAt_id u).rpow_const (Or.inl hu_pos.ne')
      exact (hd1.sub hd2).hasDerivWithinAt
    · rw [interior_Ici] at hu
      have hu_pos : 0 < u := hu
      have hle : (u + t) ^ (a - 1) ≤ u ^ (a - 1) :=
        Real.rpow_le_rpow_of_nonpos hu_pos (le_add_of_nonneg_right ht) (sub_nonpos.mpr ha1)
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hle ha0.le)
  exact hg_anti hx₁ (hx₁.trans hx) hx

/-- Multivariate residual-life decreasing hazard rate (DHR) survival-ratio inequality for
`bgwSurvival` in the sub-exponential Weibull shape regime $0 < a \le 1$: for all
$0 \le x_1 \le x_2$, $0 \le y_1 \le y_2$, and $t, s \ge 0$,
$$S(x_1 + t, y_1 + s)\,S(x_2, y_2) \le S(x_2 + t, y_2 + s)\,S(x_1, y_1).$$ -/
theorem bgwSurvival_mul_le_add_mul_of_le_one {a b₁ b₂ θ x₁ x₂ y₁ y₂ t s : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bgwSurvival a b₁ b₂ θ (x₁ + t) (y₁ + s) * bgwSurvival a b₁ b₂ θ x₂ y₂ ≤
      bgwSurvival a b₁ b₂ θ (x₂ + t) (y₂ + s) * bgwSurvival a b₁ b₂ θ x₁ y₁ := by
  have := isDFR_ewMeasure_of_le_one one_pos le_rfl one_pos hθ0 hθ1
  set z₁ := bgwZ a b₁ b₂ x₁ y₁
  set z₂ := bgwZ a b₁ b₂ x₂ y₂
  set z₁' := bgwZ a b₁ b₂ (x₁ + t) (y₁ + s)
  set z₂' := bgwZ a b₁ b₂ (x₂ + t) (y₂ + s)
  have hz₁_nn : 0 ≤ z₁ := bgwZ_nonneg hb₁.le hb₂.le hx₁ hy₁
  have hz₁₂ : z₁ ≤ z₂ := by
    dsimp only [z₁, z₂]; rw [bgwZ_apply, bgwZ_apply]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₁ hx ha0.le) hb₁.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₁ hy ha0.le) hb₂.le)
  have hΔ_nn : 0 ≤ z₁' - z₁ := by
    dsimp only [z₁, z₁']; rw [bgwZ_apply, bgwZ_apply]
    have hxt : x₁ ^ a ≤ (x₁ + t) ^ a := Real.rpow_le_rpow hx₁ (by linarith) ha0.le
    have hys : y₁ ^ a ≤ (y₁ + s) ^ a := Real.rpow_le_rpow hy₁ (by linarith) ha0.le
    nlinarith [hb₁.le, hb₂.le]
  have hz₂'_le : z₂' ≤ z₂ + (z₁' - z₁) := by
    dsimp only [z₁, z₂, z₁', z₂']; rw [bgwZ_apply, bgwZ_apply, bgwZ_apply, bgwZ_apply]
    have hdx := rpow_add_sub_rpow_anti_of_le_one ha0 ha1 hx₁ hx ht
    have hdy := rpow_add_sub_rpow_anti_of_le_one ha0 ha1 hy₁ hy hs
    nlinarith [hb₁.le, hb₂.le]
  have hz₂'_nn : 0 ≤ z₂' := bgwZ_nonneg hb₁.le hb₂.le (by linarith) (by linarith)
  have hG_eq : ∀ {z : ℝ}, 0 ≤ z →
      1 - (1 - Real.exp (-z)) ^ θ = survivalFun (ewMeasure 1 1 θ) z := by
    intro z hz
    rw [survivalFun_ewMeasure_eq one_pos one_pos hθ0 z, ewSurvival_of_nonneg hz,
      Real.rpow_one, neg_one_mul]
  have hdfr := survivalFun_mul_le_add_mul (ewMeasure 1 1 θ) hz₁_nn hz₁₂ hΔ_nn
  rw [add_sub_cancel] at hdfr
  have hanti : survivalFun (ewMeasure 1 1 θ) (z₂ + (z₁' - z₁)) ≤
      survivalFun (ewMeasure 1 1 θ) z₂' := by
    rw [← hG_eq (by linarith), ← hG_eq hz₂'_nn]
    have hexp : Real.exp (-(z₂ + (z₁' - z₁))) ≤ Real.exp (-z₂') :=
      Real.exp_le_exp.mpr (neg_le_neg hz₂'_le)
    have h1e_nn : 0 ≤ 1 - Real.exp (-z₂') :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hrpow : (1 - Real.exp (-z₂')) ^ θ ≤ (1 - Real.exp (-(z₂ + (z₁' - z₁)))) ^ θ :=
      Real.rpow_le_rpow h1e_nn (by linarith) hθ0.le
    linarith
  have hs₁_nn : 0 ≤ survivalFun (ewMeasure 1 1 θ) z₁ := survivalFun_nonneg _ _
  rw [bgwSurvival_of_nonneg (by linarith) (by linarith),
    bgwSurvival_of_nonneg (hx₁.trans hx) (hy₁.trans hy),
    bgwSurvival_of_nonneg (by linarith) (by linarith),
    bgwSurvival_of_nonneg hx₁ hy₁,
    hG_eq (by linarith : 0 ≤ z₁'), hG_eq (hz₁_nn.trans hz₁₂), hG_eq hz₂'_nn, hG_eq hz₁_nn]
  exact hdfr.trans (mul_le_mul_of_nonneg_right hanti hs₁_nn)

/-- Measure-level multivariate DHR survival-ratio inequality for `jointSurvival` of
`bgwMeasure a b₁ b₂ θ` when $0 < a \le 1$, $b_1, b_2 > 0$, and $0 < \theta \le 1$. -/
theorem jointSurvival_bgwMeasure_mul_le_add_mul_of_le_one {a b₁ b₂ θ x₁ x₂ y₁ y₂ t s : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    jointSurvival (bgwMeasure a b₁ b₂ θ) (x₁ + t) (y₁ + s) *
        jointSurvival (bgwMeasure a b₁ b₂ θ) x₂ y₂ ≤
      jointSurvival (bgwMeasure a b₁ b₂ θ) (x₂ + t) (y₂ + s) *
        jointSurvival (bgwMeasure a b₁ b₂ θ) x₁ y₁ := by
  simp_rw [jointSurvival_bgwMeasure_eq ha0 hb₁ hb₂ hθ0 hθ1]
  exact bgwSurvival_mul_le_add_mul_of_le_one ha0 ha1 hb₁ hb₂ hθ0 hθ1 hx₁ hx hy₁ hy ht hs

/-- Genuine-carrier counterexample at $(a, b_1, b_2, \theta) = (2, 1, 1, 1)$ refuting joint
antitonicity of `bgwHazardGrad₁` when $a > 1$:
$\eta_1(1, 1) = 2 < 4 = \eta_1(2, 1)$. -/
theorem bgwHazardGrad₁_not_anti_counterexample :
    bgwHazardGrad₁ 2 1 1 1 1 1 < bgwHazardGrad₁ 2 1 1 1 2 1 ∧
      ¬ AntitoneOn (Function.uncurry (bgwHazardGrad₁ 2 1 1 1)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have heval : ∀ x y : ℝ, 0 < x → 0 ≤ y → bgwHazardGrad₁ 2 1 1 1 x y = 2 * x := by
    intro x y hx hy
    rw [bgwHazardGrad₁_of_pos_of_nonneg two_pos one_pos one_pos one_pos le_rfl hx hy]
    simp only [sub_self, Real.rpow_zero, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one,
      one_mul, mul_one, sub_sub_cancel]
    field_simp [(Real.exp_pos (-bgwZ 2 1 1 x y)).ne']
  have hlt : bgwHazardGrad₁ 2 1 1 1 1 1 < bgwHazardGrad₁ 2 1 1 1 2 1 := by
    rw [heval 1 1 one_pos zero_le_one, heval 2 1 two_pos zero_le_one]; norm_num
  refine ⟨hlt, fun hanti ↦ ?_⟩
  have hle := hanti (⟨one_pos, one_pos⟩ : ((1 : ℝ), (1 : ℝ)) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0)
    (⟨two_pos, one_pos⟩ : ((2 : ℝ), (1 : ℝ)) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0)
    ⟨by norm_num, le_rfl⟩
  exact not_lt_of_ge hle hlt

/-- Genuine-carrier counterexample at $(a, b_1, b_2, \theta) = (2, 1, 1, 1)$ refuting joint
antitonicity of `bgwHazardGrad₂` when $a > 1$:
$\eta_2(1, 1) = 2 < 4 = \eta_2(1, 2)$. -/
theorem bgwHazardGrad₂_not_anti_counterexample :
    bgwHazardGrad₂ 2 1 1 1 1 1 < bgwHazardGrad₂ 2 1 1 1 1 2 ∧
      ¬ AntitoneOn (Function.uncurry (bgwHazardGrad₂ 2 1 1 1)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hlt : bgwHazardGrad₂ 2 1 1 1 1 1 < bgwHazardGrad₂ 2 1 1 1 1 2 := by
    rw [bgwHazardGrad₂_eq_swap, bgwHazardGrad₂_eq_swap]
    exact bgwHazardGrad₁_not_anti_counterexample.1
  refine ⟨hlt, fun hanti ↦ ?_⟩
  have hle := hanti (⟨one_pos, one_pos⟩ : ((1 : ℝ), (1 : ℝ)) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0)
    (⟨one_pos, two_pos⟩ : ((1 : ℝ), (2 : ℝ)) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0)
    ⟨le_rfl, by norm_num⟩
  exact not_lt_of_ge hle hlt

/-- Genuine-carrier counterexample at $(a, b_1, b_2, \theta) = (2, 1, 1, 1)$ refuting joint
antitonicity of `bgwHazardRate` when $a > 1$:
$h(1, 1) = 4 < 16 = h(2, 2)$. -/
theorem bgwHazardRate_not_anti_counterexample :
    bgwHazardRate 2 1 1 1 1 1 < bgwHazardRate 2 1 1 1 2 2 ∧
      ¬ AntitoneOn (Function.uncurry (bgwHazardRate 2 1 1 1)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have h11 := bgwHazardRate_theta_one_of_pos (a := 2) (b₁ := 1) (b₂ := 1) (x := 1) (y := 1)
    two_pos one_pos one_pos one_pos one_pos
  have h22 := bgwHazardRate_theta_one_of_pos (a := 2) (b₁ := 1) (b₂ := 1) (x := 2) (y := 2)
    two_pos one_pos one_pos two_pos two_pos
  simp only [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one] at h11 h22
  have hlt : bgwHazardRate 2 1 1 1 1 1 < bgwHazardRate 2 1 1 1 2 2 := by
    rw [h11, h22]; norm_num
  refine ⟨hlt, fun hanti ↦ ?_⟩
  have hle := hanti (⟨one_pos, one_pos⟩ : ((1 : ℝ), (1 : ℝ)) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0)
    (⟨two_pos, two_pos⟩ : ((2 : ℝ), (2 : ℝ)) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0)
    ⟨by norm_num, by norm_num⟩
  exact not_lt_of_ge hle hlt

/-- Genuine-carrier counterexample at $(a, b_1, b_2, \theta) = (2, 1, 1, 1)$ refuting multivariate
residual-life survival-ratio DHR along uniform shifts $(t, s) = (1, 1)$ at
$(x_1, y_1) = (1, 1) \le (2, 2) = (x_2, y_2)$ when $a > 1$. -/
theorem bgwSurvival_dhr_counterexample :
    bgwSurvival 2 1 1 1 (2 + 1) (2 + 1) * bgwSurvival 2 1 1 1 1 1 <
      bgwSurvival 2 1 1 1 (1 + 1) (1 + 1) * bgwSurvival 2 1 1 1 2 2 ∧
    jointSurvival (bgwMeasure 2 1 1 1) (2 + 1) (2 + 1) *
      jointSurvival (bgwMeasure 2 1 1 1) 1 1 <
      jointSurvival (bgwMeasure 2 1 1 1) (1 + 1) (1 + 1) *
        jointSurvival (bgwMeasure 2 1 1 1) 2 2 := by
  have hlt : bgwSurvival 2 1 1 1 (2 + 1) (2 + 1) * bgwSurvival 2 1 1 1 1 1 <
      bgwSurvival 2 1 1 1 (1 + 1) (1 + 1) * bgwSurvival 2 1 1 1 2 2 := by
    rw [bgwSurvival_of_nonneg (by norm_num) (by norm_num),
      bgwSurvival_of_nonneg (by norm_num) (by norm_num),
      bgwSurvival_of_nonneg (by norm_num) (by norm_num),
      bgwSurvival_of_nonneg (by norm_num) (by norm_num)]
    simp only [Real.rpow_one, sub_sub_cancel, bgwZ_apply, Real.rpow_ofNat, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨hlt, ?_⟩
  simp_rw [jointSurvival_bgwMeasure_eq two_pos one_pos one_pos one_pos le_rfl]
  exact hlt

/-- Genuine-carrier counterexample at $(a, b_1, b_2, \theta) = (1, 1, 1, 1 / 2)$, $(x, y) = (1, 2)$,
and $b = 2 \ne 1 = a$ refuting the printed $y^{b - 1}$ exponent in the local dependence formula:
the true mixed logarithmic partial derivative $\partial_y \partial_x \ln f(1, 2)$ equals
`bgwLocalDep 1 1 1 (1 / 2) 1 2 > 0`, whereas the printed $y^{b - 1}$ expression evaluates to
`2 * bgwLocalDep 1 1 1 (1 / 2) 1 2`. -/
theorem bgwLocalDep_printed_counterexample :
    deriv (fun v ↦ deriv (fun u ↦ Real.log (bgwPDFReal 1 1 1 (1 / 2) u v)) 1) 2 ≠
      (1 : ℝ) ^ 2 * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) * (2 : ℝ) ^ ((2 : ℝ) - 1) *
        Real.exp (-bgwZ 1 1 1 1 2) *
        ((2 - (1 / 2 : ℝ)) / (1 - Real.exp (-bgwZ 1 1 1 1 2)) ^ 2 -
          (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * Real.exp (-bgwZ 1 1 1 1 2)) ^ 2) ∧
    bgwLocalDep 1 1 1 (1 / 2) 1 2 ≠
      (1 : ℝ) ^ 2 * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) * (2 : ℝ) ^ ((2 : ℝ) - 1) *
        Real.exp (-bgwZ 1 1 1 1 2) *
        ((2 - (1 / 2 : ℝ)) / (1 - Real.exp (-bgwZ 1 1 1 1 2)) ^ 2 -
          (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * Real.exp (-bgwZ 1 1 1 1 2)) ^ 2) := by
  have hpos : 0 < bgwLocalDep 1 1 1 (1 / 2) 1 2 :=
    bgwLocalDep_pos one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos two_pos
  have hval :
      (1 : ℝ) ^ 2 * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) * (2 : ℝ) ^ ((2 : ℝ) - 1) *
        Real.exp (-bgwZ 1 1 1 1 2) *
        ((2 - (1 / 2 : ℝ)) / (1 - Real.exp (-bgwZ 1 1 1 1 2)) ^ 2 -
          (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * Real.exp (-bgwZ 1 1 1 1 2)) ^ 2) =
      2 * bgwLocalDep 1 1 1 (1 / 2) 1 2 := by
    rw [bgwLocalDep_of_pos one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos two_pos]
    simp only [sub_self, Real.rpow_zero, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    ring
  have hne : bgwLocalDep 1 1 1 (1 / 2) 1 2 ≠
      (1 : ℝ) ^ 2 * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) * (2 : ℝ) ^ ((2 : ℝ) - 1) *
        Real.exp (-bgwZ 1 1 1 1 2) *
        ((2 - (1 / 2 : ℝ)) / (1 - Real.exp (-bgwZ 1 1 1 1 2)) ^ 2 -
          (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * Real.exp (-bgwZ 1 1 1 1 2)) ^ 2) := by
    rw [hval]; linarith
  refine ⟨?_, hne⟩
  rw [deriv_deriv_log_bgwPDFReal one_pos one_pos one_pos (by norm_num) (by norm_num)
    one_pos two_pos]
  exact hne

/-- Intended-domain witness at $(a, b_1, b_2, \theta) = (1 / 2, 1, 3 / 2, 1 / 2)$ simultaneously
verifying strict local dependence, `TP₂` density and CDF, LCSD, symmetric LTD, PRD (both survival
and Markov kernel forms), PQD, nonnegative covariance, and bivariate hazard-rate DHR. -/
theorem dependence_ageing_bgwMeasure_witness :
    0 < bgwLocalDep (1 / 2) 1 (3 / 2) (1 / 2) 1 1 ∧
      IsTP2Density (Function.uncurry (bgwPDFReal (1 / 2) 1 (3 / 2) (1 / 2))) ∧
      IsTP2Cdf (bgwMeasure (1 / 2) 1 (3 / 2) (1 / 2)) ∧
      IsLeftCornerSetDecreasing (bgwMeasure (1 / 2) 1 (3 / 2) (1 / 2)) ∧
      IsLeftTailDecreasing (bgwMeasure (1 / 2) 1 (3 / 2) (1 / 2)) ∧
      IsLeftTailDecreasing ((bgwMeasure (1 / 2) 1 (3 / 2) (1 / 2)).map Prod.swap) ∧
      IsPosRegressionDepKernel (bgwCondSurvival (1 / 2) 1 (3 / 2) (1 / 2)) ∧
      IsPosRegressionDepKernel
        (fun x y ↦ (bgwCondKernel (1 / 2) 1 (3 / 2) (1 / 2) x).real (Set.Ioi y)) ∧
      IsPosQuadrantDep (bgwMeasure (1 / 2) 1 (3 / 2) (1 / 2)) ∧
      0 ≤ cov[Prod.fst, Prod.snd; bgwMeasure (1 / 2) 1 (3 / 2) (1 / 2)] ∧
      AntitoneOn (Function.uncurry (bgwHazardRate (1 / 2) 1 (3 / 2) (1 / 2)))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  ⟨bgwLocalDep_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos one_pos,
    isTP2Density_bgwPDFReal (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isTP2Cdf_bgwMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isLeftCornerSetDecreasing_bgwMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    isLeftTailDecreasing_bgwMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    isLeftTailDecreasing_bgwMeasure_swap (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    isPosRegressionDepKernel_bgwCondSurvival (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    isPosRegressionDepKernel_bgwCondKernel (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    isPosQuadrantDep_bgwMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    covariance_fst_snd_bgwMeasure_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    antitoneOn_bgwHazardRate_of_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end Papers.arxiv_2107_11998

end
