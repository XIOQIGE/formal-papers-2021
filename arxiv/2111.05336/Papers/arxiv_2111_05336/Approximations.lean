module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWM1
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2111_05336.ThetaKernel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic, Log-Normal, and Maximum Likelihood Approximations of the Jacobi Theta Distribution

This module formalizes Section 4 (``, lines 254–318) of Caleb Deen Bastian,
Grzegorz A. Rempala, and Herschel Rabitz, *"The Jacobi theta distribution"*, `arXiv:2111.05336`,
in Lean 4 under standard Lean axioms.

## Main declarations

* **First-order asymptotic CDF, density, mode mass, and truncation bounds (Section 4.1)**:
  `ProbabilityTheory.jacobiThetaAsympCDF`, `ProbabilityTheory.jacobiThetaAsympPDF`,
  `ProbabilityTheory.hasDerivAt_jacobiThetaAsympCDF`,
  `ProbabilityTheory.jacobiThetaAsympPDF_nonneg_of_mem_Ioc`,
  `ProbabilityTheory.jacobiThetaAsympCDF_mode`, `ProbabilityTheory.jacobiThetaAsympCDF_mode_lt_one`,
  `ProbabilityTheory.jacobiThetaAsympCDF_lt_jacobiThetaCDFReal`,
  `ProbabilityTheory.jacobiThetaCDFReal_sub_jacobiThetaAsympCDF_le`,
  `ProbabilityTheory.cdf_jacobiThetaMeasure_sub_jacobiThetaAsympCDF_bounds`.
* **Asymptotic quantile-based parameter estimator (Section 4.1)**:
  `ProbabilityTheory.jacobiThetaAsympEstimator`,
  `ProbabilityTheory.jacobiThetaAsympCDF_eq_and_le_iff`,
  `ProbabilityTheory.tendsto_jacobiThetaAsympEstimator`,
  `ProbabilityTheory.ae_tendsto_jacobiThetaAsympEstimator`.
* **Log-normal moment-matching approximation, higher moments, and entropy (Section 4.2)**:
  `ProbabilityTheory.jacobiThetaLogNormalMu`, `ProbabilityTheory.jacobiThetaLogNormalSigma`,
  `ProbabilityTheory.jacobiThetaLogNormalVar`, `ProbabilityTheory.integral_id_jacobiThetaLogNormal`,
  `ProbabilityTheory.variance_id_jacobiThetaLogNormal`,
  `ProbabilityTheory.logNormalPDFReal_jacobiThetaLogNormal`,
  `ProbabilityTheory.cdf_jacobiThetaLogNormal`,
  `ProbabilityTheory.centralMoment_three_id_logNormalMeasure`,
  `ProbabilityTheory.centralMoment_four_id_logNormalMeasure`,
  `ProbabilityTheory.skewness_jacobiThetaLogNormal`,
  `ProbabilityTheory.kurtosis_jacobiThetaLogNormal`,
  `ProbabilityTheory.jacobiThetaLogNormal_entropy_bits`,
  `ProbabilityTheory.integrable_log_rnDeriv_logNormalMeasure`,
  `ProbabilityTheory.neg_integral_log_rnDeriv_logNormalMeasure`,
  `ProbabilityTheory.neg_integral_logb_two_rnDeriv_logNormalMeasure`,
  `ProbabilityTheory.neg_integral_log_rnDeriv_jacobiThetaLogNormal`,
  `ProbabilityTheory.neg_integral_logb_two_rnDeriv_jacobiThetaLogNormal`.
* **Log-normal maximum likelihood estimator and bias correction (Section 4.3)**:
  `ProbabilityTheory.logNormalMuMLE`, `ProbabilityTheory.jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.hasLaw_logNormalMuMLE`, `ProbabilityTheory.tendsto_variance_logNormalMuMLE`,
  `ProbabilityTheory.hasLaw_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.integral_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.tendsto_integral_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.variance_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.tendsto_mul_variance_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.hasLaw_biasCorrected_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.integral_biasCorrected_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.variance_biasCorrected_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.exists_jacobiThetaLogNormalMLE_model`,
  `ProbabilityTheory.jacobiThetaLogNormalMLE_ne_shifted_law_mean_variance`.

## Source correspondence

Anchored to `csch.tex` (`arXiv:2111.05336`, Section 4,
``, lines 254–318):

* **Section 4.1, Proposition (First-order, line 259)**:
  `ProbabilityTheory.jacobiThetaAsympCDF`, `ProbabilityTheory.jacobiThetaAsympPDF`,
  `ProbabilityTheory.hasDerivAt_jacobiThetaAsympCDF`,
  `ProbabilityTheory.jacobiThetaAsympPDF_nonneg_of_mem_Ioc`,
  `ProbabilityTheory.jacobiThetaAsympCDF_mode`,
  `ProbabilityTheory.jacobiThetaAsympCDF_lt_jacobiThetaCDFReal`, and
  `ProbabilityTheory.jacobiThetaCDFReal_sub_jacobiThetaAsympCDF_le`.
* **Section 4.1, Proposition (Estimator, line 279)**:
  `ProbabilityTheory.jacobiThetaAsympEstimator`,
  `ProbabilityTheory.jacobiThetaAsympCDF_eq_and_le_iff`, and
  `ProbabilityTheory.ae_tendsto_jacobiThetaAsympEstimator`.
* **Section 4.2, Log-normal approximation (`\eqref{eq:first}`, `\eqref{eq:second}`,
  lines 292–295)**:
  `ProbabilityTheory.jacobiThetaLogNormalMu`, `ProbabilityTheory.jacobiThetaLogNormalSigma`,
  `ProbabilityTheory.jacobiThetaLogNormalVar`,
  `ProbabilityTheory.integral_id_jacobiThetaLogNormal`,
  `ProbabilityTheory.variance_id_jacobiThetaLogNormal`,
  `ProbabilityTheory.logNormalPDFReal_jacobiThetaLogNormal`,
  `ProbabilityTheory.cdf_jacobiThetaLogNormal`,
  `ProbabilityTheory.skewness_jacobiThetaLogNormal`,
  `ProbabilityTheory.kurtosis_jacobiThetaLogNormal`,
  `ProbabilityTheory.jacobiThetaLogNormal_entropy_bits`,
  `ProbabilityTheory.neg_integral_log_rnDeriv_jacobiThetaLogNormal`, and
  `ProbabilityTheory.neg_integral_logb_two_rnDeriv_jacobiThetaLogNormal`.
* **Section 4.3, Proposition (MLE, line 314)**:
  `ProbabilityTheory.logNormalMuMLE`, `ProbabilityTheory.jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.hasLaw_logNormalMuMLE`, `ProbabilityTheory.hasLaw_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.integral_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.variance_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.tendsto_mul_variance_jacobiThetaLogNormalMLE`,
  `ProbabilityTheory.hasLaw_biasCorrected_jacobiThetaLogNormalMLE`, and
  `ProbabilityTheory.jacobiThetaLogNormalMLE_ne_shifted_law_mean_variance`.

## Source discrepancies

* **Line 259 (total mass at `x = m * π^2 / 2`)**: the text writes
  `P(Nf ≤ m π^2 / 2) = 2 √(2 / (e π)) ≈ 0.968`. The value `2 √(2 / (e π))` is the first-order
  asymptotic CDF `jacobiThetaAsympCDF m (m * π^2 / 2)` (`jacobiThetaAsympCDF_mode`); the exact
  probability `cdf (jacobiThetaMeasure m) (m * π^2 / 2)` is strictly greater by the positive
  higher-order tail `2 √(2 / π) ∑_{k ≥ 1} exp (-(2k + 1)^2 / 2)`
  (`jacobiThetaAsympCDF_lt_jacobiThetaCDFReal`).
* **Line 314 (log-normal MLE distribution, mean, and variance)**: for i.i.d.
  `X_i ~ LogNormal(μ, σ^2)` with `μ = log((1 / 6) √(5 / 7) π^2 m)` and `σ^2 = log(7 / 5)`, the
  plug-in estimator
  `m̂ = (6 / π^2) √(7 / 5) (∏_{i=1}^n X_i)^{1/n} = exp(μ̂ + log((6 / π^2) √(7 / 5)))`
  has exact law `LogNormal(μ + log((6 / π^2) √(7 / 5)), σ^2 / n) = LogNormal(log m, σ^2 / n)`
  (`hasLaw_jacobiThetaLogNormalMLE`), mean `m exp(σ^2 / (2n))` (`integral_jacobiThetaLogNormalMLE`,
  converging to `m` as `n → ∞`), and variance `m^2 exp(σ^2 / n) (exp(σ^2 / n) - 1)`
  (`variance_jacobiThetaLogNormalMLE`, with `n * Var(m̂) → m^2 σ^2` in
  `tendsto_mul_variance_jacobiThetaLogNormalMLE`). Line 314 instead states the shifted log-mean
  `μ - σ^2 / (2n) + log((6 / π^2) √(7 / 5))` together with exact mean `m` and variance
  `m^2 (exp(σ^2 / n) - 1)`, explicitly refuted for `m̂` in
  `jacobiThetaLogNormalMLE_ne_shifted_law_mean_variance`; these are the exact distribution, mean,
  and variance of the bias-corrected estimator `exp(-σ^2 / (2n)) m̂`
  (`hasLaw_biasCorrected_jacobiThetaLogNormalMLE`, `integral_biasCorrected_jacobiThetaLogNormalMLE`,
  `variance_biasCorrected_jacobiThetaLogNormalMLE`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2111_05336

open _root_.Real _root_.ProbabilityTheory
open TauCeti.Probability TauCeti.Real

namespace ProbabilityTheory

/-! ### 1. First-order asymptotic CDF, density, mode mass, and truncation bounds -/

/-- First-order asymptotic cumulative distribution function of the Jacobi theta distribution with
parameter `m`, obtained by retaining the `k = 0` term of the Gaussian-series expansion on `(0, ∞)`
and `0` on `(-∞, 0]`. -/
def jacobiThetaAsympCDF (m x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 2 * √(m * π / x) * Real.exp (-m * π ^ 2 / (4 * x))

/-- Defining equation for `jacobiThetaAsympCDF`. -/
theorem jacobiThetaAsympCDF_def (m x : ℝ) :
    jacobiThetaAsympCDF m x =
      if x ≤ 0 then 0 else 2 * √(m * π / x) * Real.exp (-m * π ^ 2 / (4 * x)) := rfl

/-- Evaluation of `jacobiThetaAsympCDF` on `(0, ∞)`. -/
theorem jacobiThetaAsympCDF_of_pos {m x : ℝ} (hx : 0 < x) :
    jacobiThetaAsympCDF m x = 2 * √(m * π / x) * Real.exp (-m * π ^ 2 / (4 * x)) := by
  rw [jacobiThetaAsympCDF_def, ite_eq_right (not_le.mpr hx)]

/-- `jacobiThetaAsympCDF` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem jacobiThetaAsympCDF_of_nonpos {m x : ℝ} (hx : x ≤ 0) : jacobiThetaAsympCDF m x = 0 := by
  rw [jacobiThetaAsympCDF_def, ite_eq_left hx]

/-- `jacobiThetaAsympCDF m` is non-negative everywhere on `ℝ`. -/
theorem jacobiThetaAsympCDF_nonneg (m x : ℝ) : 0 ≤ jacobiThetaAsympCDF m x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [hx]
  · rw [jacobiThetaAsympCDF_of_pos hx]; positivity

/-- `jacobiThetaAsympCDF m` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_jacobiThetaAsympCDF (m : ℝ) : Measurable (jacobiThetaAsympCDF m) := by
  have h : jacobiThetaAsympCDF m = fun x ↦
      if x ≤ 0 then 0 else 2 * √(m * π / x) * Real.exp (-m * π ^ 2 / (4 * x)) :=
    funext (jacobiThetaAsympCDF_def m)
  rw [h]; exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

/-- First-order asymptotic probability density function of the Jacobi theta distribution with
parameter `m`, given on `(0, ∞)` by differentiating `jacobiThetaAsympCDF m` and `0` on `(-∞, 0]`. -/
def jacobiThetaAsympPDF (m x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else
    √π * Real.exp (-π ^ 2 * m / (4 * x)) * (π ^ 2 * m - 2 * x) * √(m / x) / (2 * x ^ 2)

/-- Defining equation for `jacobiThetaAsympPDF`. -/
theorem jacobiThetaAsympPDF_def (m x : ℝ) :
    jacobiThetaAsympPDF m x =
      if x ≤ 0 then 0 else
        √π * Real.exp (-π ^ 2 * m / (4 * x)) * (π ^ 2 * m - 2 * x) * √(m / x) / (2 * x ^ 2) := rfl

/-- Evaluation of `jacobiThetaAsympPDF` on `(0, ∞)`. -/
theorem jacobiThetaAsympPDF_of_pos {m x : ℝ} (hx : 0 < x) :
    jacobiThetaAsympPDF m x =
      √π * Real.exp (-π ^ 2 * m / (4 * x)) * (π ^ 2 * m - 2 * x) * √(m / x) / (2 * x ^ 2) := by
  rw [jacobiThetaAsympPDF_def, ite_eq_right (not_le.mpr hx)]

/-- `jacobiThetaAsympPDF` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem jacobiThetaAsympPDF_of_nonpos {m x : ℝ} (hx : x ≤ 0) : jacobiThetaAsympPDF m x = 0 := by
  rw [jacobiThetaAsympPDF_def, ite_eq_left hx]

/-- `jacobiThetaAsympPDF m` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_jacobiThetaAsympPDF (m : ℝ) : Measurable (jacobiThetaAsympPDF m) := by
  have h : jacobiThetaAsympPDF m = fun x ↦
      if x ≤ 0 then 0 else
        √π * Real.exp (-π ^ 2 * m / (4 * x)) * (π ^ 2 * m - 2 * x) * √(m / x) / (2 * x ^ 2) :=
    funext (jacobiThetaAsympPDF_def m)
  rw [h]; exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

/-- On `(0, ∞)`, `jacobiThetaAsympCDF m` is differentiable with derivative `jacobiThetaAsympPDF m x`
(Section 4.1, Proposition (First-order), line 259). -/
theorem hasDerivAt_jacobiThetaAsympCDF {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (jacobiThetaAsympCDF m) (jacobiThetaAsympPDF m x) x := by
  have hne : x ≠ 0 := hx.ne'
  have hsqrt_arg_pos : 0 < m * π / x := by positivity
  have hd_arg : HasDerivAt (fun y : ℝ ↦ m * π / y) (-(m * π) / x ^ 2) x := by
    refine ((hasDerivAt_inv hne).const_mul (m * π)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
    · ring
    · field_simp [hne]
  have hd_sqrt : HasDerivAt (fun y : ℝ ↦ √(m * π / y))
      ((-(m * π) / x ^ 2) / (2 * √(m * π / x))) x :=
    HasDerivAt.sqrt hd_arg hsqrt_arg_pos.ne'
  have hd_exp_arg : HasDerivAt (fun y : ℝ ↦ -m * π ^ 2 / (4 * y))
      (m * π ^ 2 / (4 * x ^ 2)) x := by
    refine ((hasDerivAt_inv hne).const_mul (-m * π ^ 2 / 4)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
    · ring
    · field_simp [hne]
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-m * π ^ 2 / (4 * y)))
      (Real.exp (-m * π ^ 2 / (4 * x)) * (m * π ^ 2 / (4 * x ^ 2))) x :=
    hd_exp_arg.exp
  have hd_prod := (hd_sqrt.mul hd_exp).const_mul 2
  refine (hd_prod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [Pi.mul_apply, jacobiThetaAsympCDF_of_pos hy]
    ring
  rw [jacobiThetaAsympPDF_of_pos hx]
  have hsplit : √(m * π / x) = √π * √(m / x) := by
    rw [show m * π / x = π * (m / x) by ring, Real.sqrt_mul Real.pi_pos.le]
  have hsq : √(m * π / x) ^ 2 = m * π / x := Real.sq_sqrt hsqrt_arg_pos.le
  have hsq_pos : 0 < √(m * π / x) := Real.sqrt_pos.mpr hsqrt_arg_pos
  have hexp_eq : Real.exp (-m * π ^ 2 / (4 * x)) = Real.exp (-π ^ 2 * m / (4 * x)) := by
    congr 1; ring
  rw [hexp_eq]
  have h_alg : 2 * ((-(m * π) / x ^ 2) / (2 * √(m * π / x)) * Real.exp (-π ^ 2 * m / (4 * x)) +
      √(m * π / x) * (Real.exp (-π ^ 2 * m / (4 * x)) * (m * π ^ 2 / (4 * x ^ 2)))) =
      √(m * π / x) * Real.exp (-π ^ 2 * m / (4 * x)) * (π ^ 2 * m - 2 * x) / (2 * x ^ 2) := by
    have h_first : (-(m * π) / x ^ 2) / (2 * √(m * π / x)) = -√(m * π / x) / (2 * x) := by
      have hnum : -(m * π) / x ^ 2 = -(√(m * π / x) ^ 2) / x := by
        rw [hsq]; field_simp [hne]
      rw [hnum, sq]; field_simp [hne, hsq_pos.ne']
    rw [h_first]; field_simp [hne]; ring
  rw [h_alg, hsplit]; ring

/-- On `(0, m * π^2 / 2]`, the first-order asymptotic density `jacobiThetaAsympPDF m x` is
non-negative (Section 4.1, line 259). -/
theorem jacobiThetaAsympPDF_nonneg_of_mem_Ioc {m x : ℝ} (hm : 0 < m)
    (hx : x ∈ Ioc 0 (m * π ^ 2 / 2)) : 0 ≤ jacobiThetaAsympPDF m x := by
  rw [jacobiThetaAsympPDF_of_pos hx.1]
  have hnum : 0 ≤ π ^ 2 * m - 2 * x := by linarith [hx.2]
  have hx0 : 0 < x := hx.1
  positivity

/-- On `(0, m * π^2 / 2)`, the first-order asymptotic density `jacobiThetaAsympPDF m x` is
strictly positive. -/
theorem jacobiThetaAsympPDF_pos_of_mem_Ioo {m x : ℝ} (hm : 0 < m)
    (hx : x ∈ Ioo 0 (m * π ^ 2 / 2)) : 0 < jacobiThetaAsympPDF m x := by
  rw [jacobiThetaAsympPDF_of_pos hx.1]
  have hnum : 0 < π ^ 2 * m - 2 * x := by linarith [hx.2]
  have hx0 : 0 < x := hx.1
  positivity

/-- Value of the first-order asymptotic CDF at the upper endpoint `x = m * π^2 / 2`:
`jacobiThetaAsympCDF m (m * π^2 / 2) = 2 * √(2 / (e * π))` (Section 4.1, line 259). -/
theorem jacobiThetaAsympCDF_mode {m : ℝ} (hm : 0 < m) :
    jacobiThetaAsympCDF m (m * π ^ 2 / 2) = 2 * √(2 / (Real.exp 1 * π)) := by
  have hx : 0 < m * π ^ 2 / 2 := by positivity
  rw [jacobiThetaAsympCDF_of_pos hx]
  have h1 : m * π / (m * π ^ 2 / 2) = 2 / π := by field_simp [hm.ne', Real.pi_pos.ne']
  have h2 : -m * π ^ 2 / (4 * (m * π ^ 2 / 2)) = -(1 / 2 : ℝ) := by
    field_simp [hm.ne', Real.pi_pos.ne']; ring
  have hexp : Real.exp (-(1 / 2 : ℝ)) = √(1 / Real.exp 1) := by
    rw [Real.exp_neg, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_eq_rpow,
      ← Real.exp_mul, one_mul, inv_eq_one_div]
  rw [h1, h2, hexp, mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2; ring

/-- The asymptotic mass `2 * √(2 / (e * π))` at `x = m * π^2 / 2` lies strictly below `1`. -/
theorem jacobiThetaAsympCDF_mode_lt_one : 2 * √(2 / (Real.exp 1 * π)) < 1 := by
  have he : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have h8 : (8 : ℝ) < Real.exp 1 * π := by nlinarith
  have hsq : (2 * √(2 / (Real.exp 1 * π))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    have hpos : 0 < Real.exp 1 * π := by positivity
    rw [show (2 : ℝ) ^ 2 * (2 / (Real.exp 1 * π)) = 8 / (Real.exp 1 * π) by ring, div_lt_one hpos]
    exact h8
  nlinarith [Real.sqrt_nonneg (2 / (Real.exp 1 * π))]

private lemma summable_exp_neg_odd_sq_mul_const {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (Real.exp_nonneg (-c)) (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

/-- For `0 < m` and `0 < x`, the first-order asymptotic CDF is strictly bounded above by the exact
Jacobi theta CDF `jacobiThetaCDFReal m x`. -/
theorem jacobiThetaAsympCDF_lt_jacobiThetaCDFReal {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaAsympCDF m x < jacobiThetaCDFReal m x := by
  set c : ℝ := m * π ^ 2 / (4 * x)
  have hc : 0 < c := by positivity
  let f : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c))
  have hf_sum : Summable f := summable_exp_neg_odd_sq_mul_const hc
  rw [jacobiThetaAsympCDF_of_pos hx, jacobiThetaCDFReal_eq_gaussian_tsum hx]
  have htsum : (∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))) =
      f 0 + ∑' k : ℕ, f (k + 1) := by
    have heq : (fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))) = f := by
      ext k; dsimp [f, c]; congr 1; ring
    rw [heq, hf_sum.tsum_eq_zero_add]
  have hf0 : f 0 = Real.exp (-m * π ^ 2 / (4 * x)) := by
    dsimp [f, c]; congr 1; ring
  have htail_pos : 0 < ∑' k : ℕ, f (k + 1) :=
    ((summable_nat_add_iff 1).mpr hf_sum).tsum_pos (fun k ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hpref : 0 < 2 * √(m * π / x) := by positivity
  rw [htsum, hf0, mul_add]
  linarith [mul_pos hpref htail_pos]

/-- Non-negativity of the first-order asymptotic truncation error `jacobiThetaCDFReal m x -
jacobiThetaAsympCDF m x` for `0 < m` and `0 < x`. -/
theorem jacobiThetaAsympCDF_le_jacobiThetaCDFReal {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaAsympCDF m x ≤ jacobiThetaCDFReal m x :=
  (jacobiThetaAsympCDF_lt_jacobiThetaCDFReal hm hx).le

/-- Geometric tail bound on the first-order asymptotic truncation error for `0 < m` and `0 < x`:
`jacobiThetaCDFReal m x - jacobiThetaAsympCDF m x ≤
  2 * √(m * π / x) * exp (-9 * m * π^2 / (4 * x)) / (1 - exp (-2 * m * π^2 / x))`. -/
theorem jacobiThetaCDFReal_sub_jacobiThetaAsympCDF_le {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaCDFReal m x - jacobiThetaAsympCDF m x ≤
      2 * √(m * π / x) * Real.exp (-9 * m * π ^ 2 / (4 * x)) /
        (1 - Real.exp (-2 * m * π ^ 2 / x)) := by
  set c : ℝ := m * π ^ 2 / (4 * x)
  have hc : 0 < c := by positivity
  let f : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c))
  have hf_sum : Summable f := summable_exp_neg_odd_sq_mul_const hc
  rw [jacobiThetaAsympCDF_of_pos hx, jacobiThetaCDFReal_eq_gaussian_tsum hx]
  have htsum : (∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))) =
      f 0 + ∑' k : ℕ, f (k + 1) := by
    have heq : (fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))) = f := by
      ext k; dsimp [f, c]; congr 1; ring
    rw [heq, hf_sum.tsum_eq_zero_add]
  have hf0 : f 0 = Real.exp (-m * π ^ 2 / (4 * x)) := by
    dsimp [f, c]; congr 1; ring
  have hdiff : 2 * √(m * π / x) * (f 0 + ∑' k : ℕ, f (k + 1)) -
      2 * √(m * π / x) * Real.exp (-m * π ^ 2 / (4 * x)) =
      2 * √(m * π / x) * ∑' k : ℕ, f (k + 1) := by
    rw [hf0]; ring
  rw [htsum, hdiff]
  set r : ℝ := Real.exp (-8 * c)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom_sum : Summable fun k : ℕ ↦ Real.exp (-9 * c) * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have htail_le : (∑' k : ℕ, f (k + 1)) ≤ Real.exp (-9 * c) / (1 - r) := by
    calc
      (∑' k : ℕ, f (k + 1)) ≤ ∑' k : ℕ, Real.exp (-9 * c) * r ^ k := by
        refine ((summable_nat_add_iff 1).mpr hf_sum).tsum_le_tsum (fun k ↦ ?_) hgeom_sum
        dsimp [f, r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
        have hsq : (9 : ℝ) + 8 * (k : ℝ) ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast; nlinarith
        nlinarith
      _ = Real.exp (-9 * c) * ∑' k : ℕ, r ^ k := tsum_mul_left
      _ = Real.exp (-9 * c) / (1 - r) := by
        rw [tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hc9 : -9 * c = -9 * m * π ^ 2 / (4 * x) := by dsimp [c]; ring
  have hc8 : -8 * c = -2 * m * π ^ 2 / x := by dsimp [c]; ring
  calc
    2 * √(m * π / x) * ∑' k : ℕ, f (k + 1)
      ≤ 2 * √(m * π / x) * (Real.exp (-9 * c) / (1 - r)) :=
        mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = 2 * √(m * π / x) * Real.exp (-9 * m * π ^ 2 / (4 * x)) /
          (1 - Real.exp (-2 * m * π ^ 2 / x)) := by
        dsimp [r]; rw [hc9, hc8]; ring

/-- Two-sided truncation error bounds comparing the canonical Jacobi theta measure CDF
`cdf (jacobiThetaMeasure m) x` and `jacobiThetaAsympCDF m x` for `0 < m` and `0 < x`. -/
theorem cdf_jacobiThetaMeasure_sub_jacobiThetaAsympCDF_bounds {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    0 < cdf (jacobiThetaMeasure m) x - jacobiThetaAsympCDF m x ∧
      cdf (jacobiThetaMeasure m) x - jacobiThetaAsympCDF m x ≤
        2 * √(m * π / x) * Real.exp (-9 * m * π ^ 2 / (4 * x)) /
          (1 - Real.exp (-2 * m * π ^ 2 / x)) := by
  rw [cdf_jacobiThetaMeasure_eq hm x]
  exact ⟨sub_pos.mpr (jacobiThetaAsympCDF_lt_jacobiThetaCDFReal hm hx),
    jacobiThetaCDFReal_sub_jacobiThetaAsympCDF_le hm hx⟩

/-! ### 2. Asymptotic quantile-based estimator and almost-sure consistency -/

/-- Asymptotic quantile-based estimator `x * (-2 * W_{-1}(-π * u^2 / 8) / π^2)` for the Jacobi
theta parameter `m` at quantile level `u` and empirical quantile `x = F_n^{-1}(u)`
(Section 4.1, Proposition (Estimator), line 279). -/
def jacobiThetaAsympEstimator (u x : ℝ) : ℝ :=
  x * (-2 * Real.lambertWM1 (-π * u ^ 2 / 8) / π ^ 2)

/-- Defining equation for `jacobiThetaAsympEstimator`. -/
theorem jacobiThetaAsympEstimator_def (u x : ℝ) :
    jacobiThetaAsympEstimator u x = x * (-2 * Real.lambertWM1 (-π * u ^ 2 / 8) / π ^ 2) := rfl

private lemma neg_pi_mul_sq_div_eight_mem_Ico {u : ℝ}
    (hu : u ∈ Ioc 0 (2 * √(2 / (Real.exp 1 * π)))) :
    -π * u ^ 2 / 8 ∈ Ico (-Real.exp (-1)) 0 := by
  refine ⟨?_, ?_⟩
  · have hsq : u ^ 2 ≤ (2 * √(2 / (Real.exp 1 * π))) ^ 2 := pow_le_pow_left₀ hu.1.le hu.2 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have h1 : π * u ^ 2 / 8 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
      have h2 : π * u ^ 2 ≤ 8 / Real.exp 1 := by
        calc
          π * u ^ 2 ≤ π * (2 ^ 2 * (2 / (Real.exp 1 * π))) :=
            mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
          _ = 8 / Real.exp 1 := by field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']; ring
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
      rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at h3
      linarith
    linarith [show -π * u ^ 2 / 8 = -(π * u ^ 2 / 8) by ring]
  · have hu0 : 0 < u := hu.1
    have hpos : 0 < π * u ^ 2 / 8 := by positivity
    linarith [show -π * u ^ 2 / 8 = -(π * u ^ 2 / 8) by ring]

/-- Lower bound `2 * x / π^2 ≤ jacobiThetaAsympEstimator u x` in the modal-tail regime
`u ∈ (0, 2 * √(2 / (e * π))]` and `0 < x`. -/
theorem two_mul_div_pi_sq_le_jacobiThetaAsympEstimator {u x : ℝ}
    (hu : u ∈ Ioc 0 (2 * √(2 / (Real.exp 1 * π)))) (hx : 0 < x) :
    2 * x / π ^ 2 ≤ jacobiThetaAsympEstimator u x := by
  have harg := neg_pi_mul_sq_div_eight_mem_Ico hu
  have hW : Real.lambertWM1 (-π * u ^ 2 / 8) ≤ -1 := Real.lambertWM1_le_neg_one harg.1 harg.2
  rw [jacobiThetaAsympEstimator_def]
  have hfactor : 2 / π ^ 2 ≤ -2 * Real.lambertWM1 (-π * u ^ 2 / 8) / π ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg π)
  calc
    2 * x / π ^ 2 = x * (2 / π ^ 2) := by ring
    _ ≤ x * (-2 * Real.lambertWM1 (-π * u ^ 2 / 8) / π ^ 2) :=
        mul_le_mul_of_nonneg_left hfactor hx.le

/-- Strict positivity of `jacobiThetaAsympEstimator u x` for `u ∈ (0, 2 * √(2 / (e * π))]` and
`0 < x`. -/
theorem jacobiThetaAsympEstimator_pos {u x : ℝ}
    (hu : u ∈ Ioc 0 (2 * √(2 / (Real.exp 1 * π)))) (hx : 0 < x) :
    0 < jacobiThetaAsympEstimator u x :=
  lt_of_lt_of_le (by positivity) (two_mul_div_pi_sq_le_jacobiThetaAsympEstimator hu hx)

private lemma sq_exp_arg_mem_Ico {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy0 : 0 < y)
    (hy : y ≤ a / √(2 * b * Real.exp 1)) :
    -(2 * b * y ^ 2 / a ^ 2) ∈ Ico (-Real.exp (-1)) 0 := by
  refine ⟨?_, ?_⟩
  · have hden_pos : 0 < √(2 * b * Real.exp 1) := by positivity
    have hmul : y * √(2 * b * Real.exp 1) ≤ a := (le_div_iff₀ hden_pos).mp hy
    have hsq : y ^ 2 * (2 * b * Real.exp 1) ≤ a ^ 2 := by
      calc
        y ^ 2 * (2 * b * Real.exp 1)
          = (y * √(2 * b * Real.exp 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    have hle : 2 * b * y ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
      nlinarith
    linarith
  · have hpos : 0 < 2 * b * y ^ 2 / a ^ 2 := by positivity
    linarith

private lemma mul_sqrt_mul_exp_neg_eq_iff_mul_exp {a b y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy0 : 0 < y) (hz : 0 < z) :
    a * √z * Real.exp (-b * z) = y ↔
      (-2 * b * z) * Real.exp (-2 * b * z) = -(2 * b * y ^ 2 / a ^ 2) := by
  have hsq_eq : a * √z * Real.exp (-b * z) = y ↔
      (a * √z * Real.exp (-b * z)) ^ 2 = y ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h
      have h1 : 0 ≤ a * √z * Real.exp (-b * z) := by positivity
      exact (sq_eq_sq₀ h1 hy0.le).mp h
  rw [hsq_eq]
  have hpow : (a * √z * Real.exp (-b * z)) ^ 2 = a ^ 2 * z * Real.exp (-2 * b * z) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hz.le, ← Real.exp_nat_mul]
    congr 1; push_cast; ring_nf
  rw [hpow]
  have hfac : -(2 * b / a ^ 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
  constructor
  · intro h
    calc
      (-2 * b * z) * Real.exp (-2 * b * z)
        = -(2 * b / a ^ 2) * (a ^ 2 * z * Real.exp (-2 * b * z)) := by
          field_simp [ha.ne']
      _ = -(2 * b / a ^ 2) * y ^ 2 := by rw [h]
      _ = -(2 * b * y ^ 2 / a ^ 2) := by ring
  · intro h
    apply mul_left_cancel₀ hfac
    calc
      -(2 * b / a ^ 2) * (a ^ 2 * z * Real.exp (-2 * b * z))
        = (-2 * b * z) * Real.exp (-2 * b * z) := by field_simp [ha.ne']
      _ = -(2 * b * y ^ 2 / a ^ 2) := h
      _ = -(2 * b / a ^ 2) * y ^ 2 := by ring

private lemma mul_sqrt_mul_exp_neg_eq_and_one_le_iff {a b y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy0 : 0 < y) (hy : y ≤ a / √(2 * b * Real.exp 1)) (hz : 0 < z) :
    a * √z * Real.exp (-b * z) = y ∧ 1 ≤ 2 * b * z ↔
      z = -Real.lambertWM1 (-(2 * b * y ^ 2 / a ^ 2)) / (2 * b) := by
  have harg := sq_exp_arg_mem_Ico ha hb hy0 hy
  constructor
  · rintro ⟨heq, h1⟩
    have hw : -2 * b * z ≤ -1 := by linarith
    have hweq := (mul_sqrt_mul_exp_neg_eq_iff_mul_exp ha hb hy0 hz).mp heq
    have hW : Real.lambertWM1 (-(2 * b * y ^ 2 / a ^ 2)) = -2 * b * z :=
      (Real.lambertWM1_eq_iff harg.1 harg.2 hw).mpr hweq
    rw [hW]
    field_simp [hb.ne']
  · intro hz_eq
    have hw_eq : -2 * b * z = Real.lambertWM1 (-(2 * b * y ^ 2 / a ^ 2)) := by
      rw [hz_eq]; field_simp [hb.ne']
    have hW_le : Real.lambertWM1 (-(2 * b * y ^ 2 / a ^ 2)) ≤ -1 :=
      Real.lambertWM1_le_neg_one harg.1 harg.2
    have hweq : (-2 * b * z) * Real.exp (-2 * b * z) = -(2 * b * y ^ 2 / a ^ 2) := by
      rw [hw_eq]
      exact Real.lambertWM1_mul_exp harg.1 harg.2
    refine ⟨(mul_sqrt_mul_exp_neg_eq_iff_mul_exp ha hb hy0 hz).mpr hweq, ?_⟩
    linarith

/-- Exact inversion of the first-order asymptotic CDF equation on `x ≤ m * π^2 / 2` (equivalently
`2 * x / π^2 ≤ m`): for `u ∈ (0, 2 * √(2 / (e * π))]`, `0 < x`, and `0 ≤ m`,
`2 * √(m * π / x) * exp (-m * π^2 / (4 * x)) = u ∧ 2 * x / π^2 ≤ m ↔
  m = jacobiThetaAsympEstimator u x` (Section 4.1, Proposition (Estimator), line 279). -/
theorem jacobiThetaAsympCDF_eq_and_le_iff {u x m : ℝ}
    (hu : u ∈ Ioc 0 (2 * √(2 / (Real.exp 1 * π)))) (hx : 0 < x) (hm : 0 ≤ m) :
    2 * √(m * π / x) * Real.exp (-m * π ^ 2 / (4 * x)) = u ∧ 2 * x / π ^ 2 ≤ m ↔
      m = jacobiThetaAsympEstimator u x := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · constructor
    · rintro ⟨h_eq, _⟩
      simp only [zero_mul, zero_div, Real.sqrt_zero, mul_zero] at h_eq
      linarith [hu.1]
    · intro h0
      linarith [jacobiThetaAsympEstimator_pos hu hx]
  · set a : ℝ := 2 * √(π / x)
    set b : ℝ := π ^ 2 / (4 * x)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hy_top : u ≤ a / √(2 * b * Real.exp 1) := by
      refine hu.2.trans_eq ?_
      dsimp [a, b]
      have hden : √(2 * (π ^ 2 / (4 * x)) * Real.exp 1) =
          √(π / x) * √(Real.exp 1 * π / 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hx.ne']; ring
      rw [hden, Real.sqrt_div zero_le_two, Real.sqrt_div (by positivity)]
      field_simp [(Real.sqrt_pos.mpr (div_pos Real.pi_pos hx)).ne',
        (Real.sqrt_pos.mpr (mul_pos (Real.exp_pos 1) Real.pi_pos)).ne']
      rw [← Real.sqrt_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
    have h_inv := mul_sqrt_mul_exp_neg_eq_and_one_le_iff ha hb hu.1 hy_top hm_pos
    have h_lhs1 : a * √m * Real.exp (-b * m) =
        2 * √(m * π / x) * Real.exp (-m * π ^ 2 / (4 * x)) := by
      dsimp [a, b]
      rw [mul_assoc 2, ← Real.sqrt_mul (div_pos Real.pi_pos hx).le,
        show π / x * m = m * π / x by ring,
        show -(π ^ 2 / (4 * x)) * m = -m * π ^ 2 / (4 * x) by ring]
    have h_lhs2 : (1 ≤ 2 * b * m) ↔ (2 * x / π ^ 2 ≤ m) := by
      dsimp [b]
      rw [show 2 * (π ^ 2 / (4 * x)) * m = m / (2 * x / π ^ 2) by
        field_simp [hx.ne', Real.pi_pos.ne']; ring,
        one_le_div (by positivity : 0 < 2 * x / π ^ 2)]
    have h_rhs : -Real.lambertWM1 (-(2 * b * u ^ 2 / a ^ 2)) / (2 * b) =
        jacobiThetaAsympEstimator u x := by
      dsimp [a, b]
      rw [mul_pow, Real.sq_sqrt (div_pos Real.pi_pos hx).le, jacobiThetaAsympEstimator_def]
      have harg : -(2 * (π ^ 2 / (4 * x)) * u ^ 2 / (2 ^ 2 * (π / x))) = -π * u ^ 2 / 8 := by
        field_simp [hx.ne', Real.pi_pos.ne']; ring
      rw [harg]
      field_simp [hx.ne', Real.pi_pos.ne']; ring
    rw [h_lhs1, h_lhs2, h_rhs] at h_inv
    exact h_inv

/-- Equivalent form of `jacobiThetaAsympCDF_eq_and_le_iff` stated directly in terms of
`jacobiThetaAsympCDF m x`. -/
theorem jacobiThetaAsympCDF_eq_and_le_iff' {u x m : ℝ}
    (hu : u ∈ Ioc 0 (2 * √(2 / (Real.exp 1 * π)))) (hx : 0 < x) (hm : 0 ≤ m) :
    jacobiThetaAsympCDF m x = u ∧ 2 * x / π ^ 2 ≤ m ↔ m = jacobiThetaAsympEstimator u x := by
  rw [jacobiThetaAsympCDF_of_pos hx]
  exact jacobiThetaAsympCDF_eq_and_le_iff hu hx hm

/-- Deterministic convergence of the asymptotic estimator: if `x_seq n → x₀`, then
`jacobiThetaAsympEstimator u (x_seq n) → jacobiThetaAsympEstimator u x₀`. -/
theorem tendsto_jacobiThetaAsympEstimator {u x₀ : ℝ} {x_seq : ℕ → ℝ}
    (hx : Tendsto x_seq atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ jacobiThetaAsympEstimator u (x_seq n)) atTop
      (𝓝 (jacobiThetaAsympEstimator u x₀)) := by
  have hcont : Continuous fun x : ℝ ↦ jacobiThetaAsympEstimator u x :=
    continuous_id.mul continuous_const
  exact hcont.continuousAt.tendsto.comp hx

/-- Almost-sure convergence of the asymptotic quantile estimator when the empirical quantile
sequence `x_seq n` converges almost surely to `x₀` (Section 4.1, Proposition (Estimator),
line 279). -/
theorem ae_tendsto_jacobiThetaAsympEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u x₀ : ℝ} {x_seq : ℕ → Ω → ℝ}
    (hx : ∀ᵐ ω ∂P, Tendsto (fun n ↦ x_seq n ω) atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ jacobiThetaAsympEstimator u (x_seq n ω)) atTop
      (𝓝 (jacobiThetaAsympEstimator u x₀)) :=
  hx.mono fun _ hω ↦ tendsto_jacobiThetaAsympEstimator hω

/-! ### 3. Log-normal moment-matching approximation, higher moments, and entropy -/

/-- Moment-matched log-normal location parameter `μ = log((1 / 6) √(5 / 7) π^2 m)`
(Section 4.2, `\eqref{eq:first}`, line 292). -/
def jacobiThetaLogNormalMu (m : ℝ) : ℝ :=
  Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m)

/-- Defining equation for `jacobiThetaLogNormalMu`. -/
theorem jacobiThetaLogNormalMu_def (m : ℝ) :
    jacobiThetaLogNormalMu m = Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) := rfl

/-- Moment-matched log-normal scale parameter `σ = √(log(7 / 5))`
(Section 4.2, `\eqref{eq:second}`, line 292). -/
def jacobiThetaLogNormalSigma : ℝ :=
  √(Real.log (7 / 5))

/-- Defining equation for `jacobiThetaLogNormalSigma`. -/
theorem jacobiThetaLogNormalSigma_def :
    jacobiThetaLogNormalSigma = √(Real.log (7 / 5)) := rfl

/-- Moment-matched log-normal log-variance `σ^2 = log(7 / 5)` as a non-negative real. -/
def jacobiThetaLogNormalVar : ℝ≥0 :=
  ⟨Real.log (7 / 5), Real.log_nonneg (by norm_num)⟩

/-- Defining equation for `jacobiThetaLogNormalVar`. -/
theorem jacobiThetaLogNormalVar_def :
    jacobiThetaLogNormalVar = ⟨Real.log (7 / 5), Real.log_nonneg (by norm_num)⟩ := rfl

@[simp, grind =]
theorem coe_jacobiThetaLogNormalVar : (jacobiThetaLogNormalVar : ℝ) = Real.log (7 / 5) := rfl

/-- `jacobiThetaLogNormalVar` is strictly positive (hence nonzero). -/
theorem jacobiThetaLogNormalVar_ne_zero : jacobiThetaLogNormalVar ≠ 0 := by
  intro h
  have h0 : Real.log (7 / 5) = 0 := congrArg NNReal.toReal h
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 7 / 5)]

/-- `jacobiThetaLogNormalSigma` is strictly positive. -/
theorem jacobiThetaLogNormalSigma_pos : 0 < jacobiThetaLogNormalSigma :=
  Real.sqrt_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 7 / 5))

/-- `jacobiThetaLogNormalSigma ^ 2 = jacobiThetaLogNormalVar`. -/
theorem jacobiThetaLogNormalSigma_sq :
    jacobiThetaLogNormalSigma ^ 2 = (jacobiThetaLogNormalVar : ℝ) :=
  Real.sq_sqrt (Real.log_nonneg (by norm_num))

/-- For `0 < m`, `exp (jacobiThetaLogNormalMu m) = (1 / 6) * √(5 / 7) * π ^ 2 * m`. -/
theorem exp_jacobiThetaLogNormalMu {m : ℝ} (hm : 0 < m) :
    Real.exp (jacobiThetaLogNormalMu m) = 1 / 6 * √(5 / 7) * π ^ 2 * m :=
  Real.exp_log (by positivity)

/-- `exp (jacobiThetaLogNormalVar : ℝ) = 7 / 5`. -/
theorem exp_jacobiThetaLogNormalVar : Real.exp (jacobiThetaLogNormalVar : ℝ) = 7 / 5 :=
  Real.exp_log (by norm_num)

/-- First-moment matching: for `0 < m`, the mean of
`logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar` equals `m * π^2 / 6`
(Section 4.2, line 292). -/
theorem integral_id_jacobiThetaLogNormal {m : ℝ} (hm : 0 < m) :
    ∫ x, x ∂logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar =
      m * π ^ 2 / 6 := by
  rw [integral_id_logNormalMeasure,
    show jacobiThetaLogNormalMu m + (jacobiThetaLogNormalVar : ℝ) / 2 =
      jacobiThetaLogNormalMu m + (jacobiThetaLogNormalVar : ℝ) * (1 / 2 : ℝ) by ring,
    Real.exp_add, Real.exp_mul, exp_jacobiThetaLogNormalMu hm, exp_jacobiThetaLogNormalVar,
    ← Real.sqrt_eq_rpow]
  have hsqrt : √(5 / 7 : ℝ) * √(7 / 5 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num), show (5 / 7 : ℝ) * (7 / 5) = 1 by norm_num, Real.sqrt_one]
  calc
    1 / 6 * √(5 / 7) * π ^ 2 * m * √(7 / 5)
      = (1 / 6 * π ^ 2 * m) * (√(5 / 7) * √(7 / 5)) := by ring
    _ = m * π ^ 2 / 6 := by rw [hsqrt]; ring

/-- Second-moment (variance) matching: for `0 < m`, the variance of
`logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar` equals `m^2 * π^4 / 90`
(Section 4.2, line 292). -/
theorem variance_id_jacobiThetaLogNormal {m : ℝ} (hm : 0 < m) :
    Var[id; logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar] =
      m ^ 2 * π ^ 4 / 90 := by
  rw [variance_id_logNormalMeasure,
    show 2 * jacobiThetaLogNormalMu m + (jacobiThetaLogNormalVar : ℝ) =
      (2 : ℕ) * jacobiThetaLogNormalMu m + (jacobiThetaLogNormalVar : ℝ) by norm_num,
    Real.exp_add, Real.exp_nat_mul, exp_jacobiThetaLogNormalMu hm, exp_jacobiThetaLogNormalVar]
  have hsq : (1 / 6 * √(5 / 7) * π ^ 2 * m) ^ 2 = (1 / 36) * (5 / 7) * π ^ 4 * m ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hsq]; ring

/-- Second raw moment of the moment-matched log-normal approximation (`7 * m^2 * π^4 / 180`). -/
theorem integral_sq_jacobiThetaLogNormal {m : ℝ} (hm : 0 < m) :
    ∫ x, x ^ 2 ∂logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar =
      7 * m ^ 2 * π ^ 4 / 180 := by
  rw [integral_sq_logNormalMeasure,
    show 2 * jacobiThetaLogNormalMu m + 2 * (jacobiThetaLogNormalVar : ℝ) =
      (2 : ℕ) * jacobiThetaLogNormalMu m + (2 : ℕ) * (jacobiThetaLogNormalVar : ℝ) by norm_num,
    Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, exp_jacobiThetaLogNormalMu hm,
    exp_jacobiThetaLogNormalVar]
  have hsq : (1 / 6 * √(5 / 7) * π ^ 2 * m) ^ 2 = (1 / 36) * (5 / 7) * π ^ 4 * m ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hsq]; ring

/-- Closed-form probability density function of the moment-matched log-normal approximation for
`0 < x` (Section 4.2, line 292). -/
theorem logNormalPDFReal_jacobiThetaLogNormal (m : ℝ) {x : ℝ} (hx : 0 < x) :
    logNormalPDFReal (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar x =
      Real.exp (-(Real.log (1 / 6 * √(5 / 7) * π ^ 2 * m) - Real.log x) ^ 2 /
        (2 * Real.log (7 / 5))) / (x * √(2 * π * Real.log (7 / 5))) := by
  rw [logNormalPDFReal_of_pos hx, coe_jacobiThetaLogNormalVar, jacobiThetaLogNormalMu_def,
    inv_mul_eq_div]
  congr 2; ring

/-- Closed-form cumulative distribution function of the moment-matched log-normal approximation for
`0 < x` (Section 4.2, line 292). -/
theorem cdf_jacobiThetaLogNormal (m : ℝ) {x : ℝ} (hx : 0 < x) :
    cdf (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) x =
      (1 + erf ((Real.log x - jacobiThetaLogNormalMu m) /
        (jacobiThetaLogNormalSigma * √2))) / 2 := by
  rw [cdf_logNormalMeasure_eq (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar_ne_zero x,
    ite_eq_right (not_le.mpr hx), coe_jacobiThetaLogNormalVar, jacobiThetaLogNormalSigma_def,
    mul_comm 2 (Real.log (7 / 5)), Real.sqrt_mul (Real.log_nonneg (by norm_num))]

/-- Third central moment of `logNormalMeasure m v`:
`((exp v - 1) ^ 2 * (exp v + 2)) * exp (3 * m + 3 * v / 2)`. -/
theorem centralMoment_three_id_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    centralMoment id 3 (logNormalMeasure m v) =
      (Real.exp (v : ℝ) - 1) ^ 2 * (Real.exp (v : ℝ) + 2) *
        Real.exp (3 * m + 3 * (v : ℝ) / 2) := by
  rw [centralMoment]
  set μ₁ : ℝ := Real.exp (m + (v : ℝ) / 2)
  have hint : (logNormalMeasure m v)[id] = μ₁ := by
    simpa [μ₁] using integral_id_logNormalMeasure m v
  simp_rw [hint]
  have hi0 : Integrable (fun _ : ℝ ↦ μ₁ ^ 3) (logNormalMeasure m v) := integrable_const _
  have hi1 : Integrable (fun x : ℝ ↦ (3 * μ₁ ^ 2) * x) (logNormalMeasure m v) :=
    ((integrable_pow_logNormalMeasure m v 1).const_mul (3 * μ₁ ^ 2)).congr
      (Eventually.of_forall fun x ↦ by simp)
  have hi2 : Integrable (fun x : ℝ ↦ (3 * μ₁) * x ^ 2) (logNormalMeasure m v) :=
    (integrable_pow_logNormalMeasure m v 2).const_mul (3 * μ₁)
  have hi3 : Integrable (fun x : ℝ ↦ x ^ 3) (logNormalMeasure m v) :=
    integrable_pow_logNormalMeasure m v 3
  have hexp : ∀ x : ℝ, (x - μ₁) ^ 3 =
      (x ^ 3 - (3 * μ₁) * x ^ 2) + ((3 * μ₁ ^ 2) * x - μ₁ ^ 3) := fun x ↦ by ring
  simp only [Pi.pow_apply, Pi.sub_apply, id_eq, hexp]
  rw [integral_add (f := fun x ↦ x ^ 3 - (3 * μ₁) * x ^ 2)
        (g := fun x ↦ (3 * μ₁ ^ 2) * x - μ₁ ^ 3) (hi3.sub hi2) (hi1.sub hi0),
    integral_sub (f := fun x ↦ x ^ 3) (g := fun x ↦ (3 * μ₁) * x ^ 2) hi3 hi2,
    integral_sub (f := fun x ↦ (3 * μ₁ ^ 2) * x) (g := fun _ ↦ μ₁ ^ 3) hi1 hi0,
    integral_const_mul, integral_const_mul, integral_const]
  have hm1 : (∫ x, x ∂logNormalMeasure m v) = μ₁ := integral_id_logNormalMeasure m v
  have hm2 : (∫ x, x ^ 2 ∂logNormalMeasure m v) = Real.exp (2 * m + 2 * (v : ℝ)) :=
    integral_sq_logNormalMeasure m v
  have hm3 : (∫ x, x ^ 3 ∂logNormalMeasure m v) = Real.exp (3 * m + 9 * (v : ℝ) / 2) := by
    rw [integral_pow_logNormalMeasure m v 3]; congr 1; push_cast; ring
  rw [hm1, hm2, hm3]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp [μ₁]
  have h1 : Real.exp (3 * m + 9 * (v : ℝ) / 2) =
      Real.exp (3 * (v : ℝ)) * Real.exp (3 * m + 3 * (v : ℝ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (m + (v : ℝ) / 2) * Real.exp (2 * m + 2 * (v : ℝ)) =
      Real.exp (v : ℝ) * Real.exp (3 * m + 3 * (v : ℝ) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (m + (v : ℝ) / 2) ^ 2 * Real.exp (m + (v : ℝ) / 2) =
      Real.exp (3 * m + 3 * (v : ℝ) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h4 : Real.exp (m + (v : ℝ) / 2) ^ 3 = Real.exp (3 * m + 3 * (v : ℝ) / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hv3 : Real.exp (3 * (v : ℝ)) = Real.exp (v : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1
  simp only [mul_assoc]
  rw [h1, h2, h3, h4, hv3]; ring

/-- Fourth central moment of `logNormalMeasure m v`:
`((exp v - 1) ^ 2 * (exp v ^ 4 + 2 * exp v ^ 3 + 3 * exp v ^ 2 - 3)) * exp (4 * m + 2 * v)`. -/
theorem centralMoment_four_id_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    centralMoment id 4 (logNormalMeasure m v) =
      (Real.exp (v : ℝ) - 1) ^ 2 *
        (Real.exp (v : ℝ) ^ 4 + 2 * Real.exp (v : ℝ) ^ 3 + 3 * Real.exp (v : ℝ) ^ 2 - 3) *
          Real.exp (4 * m + 2 * (v : ℝ)) := by
  rw [centralMoment]
  set μ₁ : ℝ := Real.exp (m + (v : ℝ) / 2)
  have hint : (logNormalMeasure m v)[id] = μ₁ := by
    simpa [μ₁] using integral_id_logNormalMeasure m v
  simp_rw [hint]
  have hi0 : Integrable (fun _ : ℝ ↦ μ₁ ^ 4) (logNormalMeasure m v) := integrable_const _
  have hi1 : Integrable (fun x : ℝ ↦ (4 * μ₁ ^ 3) * x) (logNormalMeasure m v) :=
    ((integrable_pow_logNormalMeasure m v 1).const_mul (4 * μ₁ ^ 3)).congr
      (Eventually.of_forall fun x ↦ by simp)
  have hi2 : Integrable (fun x : ℝ ↦ (6 * μ₁ ^ 2) * x ^ 2) (logNormalMeasure m v) :=
    (integrable_pow_logNormalMeasure m v 2).const_mul (6 * μ₁ ^ 2)
  have hi3 : Integrable (fun x : ℝ ↦ (4 * μ₁) * x ^ 3) (logNormalMeasure m v) :=
    (integrable_pow_logNormalMeasure m v 3).const_mul (4 * μ₁)
  have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) (logNormalMeasure m v) :=
    integrable_pow_logNormalMeasure m v 4
  have hexp : ∀ x : ℝ, (x - μ₁) ^ 4 =
      ((x ^ 4 - (4 * μ₁) * x ^ 3) + (6 * μ₁ ^ 2) * x ^ 2) -
        ((4 * μ₁ ^ 3) * x - μ₁ ^ 4) := fun x ↦ by ring
  simp only [Pi.pow_apply, Pi.sub_apply, id_eq, hexp]
  rw [integral_sub (f := fun x ↦ (x ^ 4 - (4 * μ₁) * x ^ 3) + (6 * μ₁ ^ 2) * x ^ 2)
        (g := fun x ↦ (4 * μ₁ ^ 3) * x - μ₁ ^ 4) ((hi4.sub hi3).add hi2) (hi1.sub hi0),
    integral_add (f := fun x ↦ x ^ 4 - (4 * μ₁) * x ^ 3)
        (g := fun x ↦ (6 * μ₁ ^ 2) * x ^ 2) (hi4.sub hi3) hi2,
    integral_sub (f := fun x ↦ x ^ 4) (g := fun x ↦ (4 * μ₁) * x ^ 3) hi4 hi3,
    integral_sub (f := fun x ↦ (4 * μ₁ ^ 3) * x) (g := fun _ ↦ μ₁ ^ 4) hi1 hi0,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  have hm1 : (∫ x, x ∂logNormalMeasure m v) = μ₁ := integral_id_logNormalMeasure m v
  have hm2 : (∫ x, x ^ 2 ∂logNormalMeasure m v) = Real.exp (2 * m + 2 * (v : ℝ)) :=
    integral_sq_logNormalMeasure m v
  have hm3 : (∫ x, x ^ 3 ∂logNormalMeasure m v) = Real.exp (3 * m + 9 * (v : ℝ) / 2) := by
    rw [integral_pow_logNormalMeasure m v 3]; congr 1; push_cast; ring
  have hm4 : (∫ x, x ^ 4 ∂logNormalMeasure m v) = Real.exp (4 * m + 8 * (v : ℝ)) := by
    rw [integral_pow_logNormalMeasure m v 4]; congr 1; push_cast; ring
  rw [hm1, hm2, hm3, hm4]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp [μ₁]
  have h4 : Real.exp (4 * m + 8 * (v : ℝ)) =
      Real.exp (6 * (v : ℝ)) * Real.exp (4 * m + 2 * (v : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (m + (v : ℝ) / 2) * Real.exp (3 * m + 9 * (v : ℝ) / 2) =
      Real.exp (3 * (v : ℝ)) * Real.exp (4 * m + 2 * (v : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (m + (v : ℝ) / 2) ^ 2 * Real.exp (2 * m + 2 * (v : ℝ)) =
      Real.exp (v : ℝ) * Real.exp (4 * m + 2 * (v : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have h1 : Real.exp (m + (v : ℝ) / 2) ^ 3 * Real.exp (m + (v : ℝ) / 2) =
      Real.exp (4 * m + 2 * (v : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h0 : Real.exp (m + (v : ℝ) / 2) ^ 4 = Real.exp (4 * m + 2 * (v : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hv3 : Real.exp (3 * (v : ℝ)) = Real.exp (v : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1
  have hv6 : Real.exp (6 * (v : ℝ)) = Real.exp (v : ℝ) ^ 6 := by
    rw [← Real.exp_nat_mul]; congr 1
  simp only [mul_assoc]
  rw [h4, h3, h2, h1, h0, hv3, hv6]; ring

/-- Exact skewness of the moment-matched log-normal approximation, independent of `m`:
`17 * √(2 / 5) / 5` (Section 4.2, line 292). -/
theorem skewness_jacobiThetaLogNormal (m : ℝ) :
    centralMoment id 3 (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) /
      √(Var[id; logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar]) ^ 3 =
      17 * √(2 / 5) / 5 := by
  set μ := jacobiThetaLogNormalMu m
  set v := jacobiThetaLogNormalVar
  rw [centralMoment_three_id_logNormalMeasure, variance_id_logNormalMeasure,
    exp_jacobiThetaLogNormalVar]
  have hvar : (7 / 5 - 1) * Real.exp (2 * μ + (v : ℝ)) =
      (2 / 5 : ℝ) * Real.exp (μ + (v : ℝ) / 2) ^ 2 := by
    rw [show (7 / 5 - 1 : ℝ) = 2 / 5 by norm_num, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [hvar, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_nonneg _), mul_pow,
    show √(2 / 5 : ℝ) ^ 3 = (2 / 5 : ℝ) * √(2 / 5 : ℝ) by
      rw [pow_succ, pow_two, Real.mul_self_sqrt (by norm_num), mul_comm],
    show Real.exp (3 * μ + 3 * (v : ℝ) / 2) = Real.exp (μ + (v : ℝ) / 2) ^ 3 by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
  have hexp_ne : Real.exp (μ + (v : ℝ) / 2) ≠ 0 := Real.exp_ne_zero _
  have hsqrt_ne : √(2 / 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnum : (7 / 5 - 1 : ℝ) ^ 2 * (7 / 5 + 2) * Real.exp (μ + (v : ℝ) / 2) ^ 3 /
      ((2 / 5 : ℝ) * √(2 / 5 : ℝ) * Real.exp (μ + (v : ℝ) / 2) ^ 3) =
      (68 / 125 : ℝ) / ((2 / 5 : ℝ) * √(2 / 5 : ℝ)) := by
    field_simp [hexp_ne]; norm_num
  rw [hnum]
  have hsq5 : √(2 / 5 : ℝ) * √(2 / 5 : ℝ) = 2 / 5 := Real.mul_self_sqrt (by norm_num)
  calc
    (68 / 125 : ℝ) / ((2 / 5 : ℝ) * √(2 / 5 : ℝ))
      = (34 / 25 : ℝ) / √(2 / 5 : ℝ) := by ring
    _ = (34 / 25 : ℝ) * √(2 / 5 : ℝ) / (√(2 / 5 : ℝ) * √(2 / 5 : ℝ)) := by
        field_simp [hsqrt_ne]
    _ = 17 * √(2 / 5 : ℝ) / 5 := by rw [hsq5]; ring

/-- Exact raw kurtosis of the moment-matched log-normal approximation, independent of `m`:
`7631 / 625` (Section 4.2, line 292). -/
theorem kurtosis_jacobiThetaLogNormal (m : ℝ) :
    centralMoment id 4 (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) /
      Var[id; logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar] ^ 2 =
      7631 / 625 := by
  set μ := jacobiThetaLogNormalMu m
  set v := jacobiThetaLogNormalVar
  rw [centralMoment_four_id_logNormalMeasure, variance_id_logNormalMeasure,
    exp_jacobiThetaLogNormalVar, mul_pow,
    show Real.exp (2 * μ + (v : ℝ)) ^ 2 = Real.exp (4 * μ + 2 * (v : ℝ)) by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
  have hexp_ne : Real.exp (4 * μ + 2 * (v : ℝ)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp_ne]; norm_num

/-- Exact differential entropy identity in base `2` for the moment-matched log-normal
approximation when `0 < m` (Section 4.2, line 294). -/
theorem jacobiThetaLogNormal_entropy_bits {m : ℝ} (hm : 0 < m) :
    Real.logb 2 (jacobiThetaLogNormalSigma * √(2 * π) *
        Real.exp (jacobiThetaLogNormalMu m + 1 / 2)) =
      Real.logb 2 (1 / 3 * √(5 * Real.exp 1 / 7) * π ^ ((5 : ℝ) / 2) * m *
        √(Real.log (√(7 / 5)))) := by
  congr 1
  rw [jacobiThetaLogNormalSigma_def, Real.exp_add, exp_jacobiThetaLogNormalMu hm]
  have hlog_sqrt : Real.log (7 / 5 : ℝ) = 2 * Real.log (√(7 / 5 : ℝ)) := by
    rw [Real.log_sqrt (by norm_num)]; ring
  have hsig : √(Real.log (7 / 5 : ℝ)) = √2 * √(Real.log (√(7 / 5 : ℝ))) := by
    rw [hlog_sqrt, Real.sqrt_mul zero_le_two]
  have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
  have hexp_half : Real.exp (1 / 2 : ℝ) = √(Real.exp 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h57e : √(5 / 7 : ℝ) * √(Real.exp 1) = √(5 * Real.exp 1 / 7) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hpi52 : π ^ 2 * √π = π ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast π 2, ← Real.rpow_add Real.pi_pos]
    congr 1; push_cast; ring
  calc
    √(Real.log (7 / 5)) * √(2 * π) * (1 / 6 * √(5 / 7) * π ^ 2 * m * Real.exp (1 / 2))
      = (√2 * √(Real.log (√(7 / 5)))) * (√2 * √π) *
          (1 / 6 * √(5 / 7) * π ^ 2 * m * √(Real.exp 1)) := by
        rw [hsig, h2pi, hexp_half]
    _ = (1 / 6) * (√2 * √2) * (√(5 / 7) * √(Real.exp 1)) * (π ^ 2 * √π) * m *
          √(Real.log (√(7 / 5))) := by ring
    _ = 1 / 3 * √(5 * Real.exp 1 / 7) * π ^ ((5 : ℝ) / 2) * m *
          √(Real.log (√(7 / 5))) := by
        rw [hsq2, h57e, hpi52]; ring

private lemma ae_eq_log_rnDeriv_logNormalMeasure (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (fun x : ℝ ↦ Real.log ((logNormalMeasure μ v).rnDeriv volume x).toReal) =ᵐ[logNormalMeasure μ v]
      fun x ↦ -Real.log x - Real.log √(2 * π * (v : ℝ)) -
        (Real.log x - μ) ^ 2 / (2 * (v : ℝ)) := by
  have hac : logNormalMeasure μ v ≪ volume := by
    rw [logNormalMeasure_eq_withDensity μ hv]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_eq (rnDeriv_logNormalMeasure μ hv), ae_pos_logNormalMeasure μ v] with
    x hrx hx
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv.bot_lt
  have hden_pos : 0 < x * √(2 * π * (v : ℝ)) := by positivity
  rw [hrx, toReal_logNormalPDF, logNormalPDFReal_of_pos hx,
    Real.log_mul (inv_ne_zero hden_pos.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp, Real.log_mul hx.ne' (by positivity)]
  ring

/-- Integrability of `x ↦ Real.log ((logNormalMeasure μ v).rnDeriv volume x).toReal`
with respect to `logNormalMeasure μ v` when `v ≠ 0`. -/
theorem integrable_log_rnDeriv_logNormalMeasure (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ Real.log ((logNormalMeasure μ v).rnDeriv volume x).toReal)
      (logNormalMeasure μ v) := by
  let g : ℝ → ℝ := fun x ↦
    -Real.log x - Real.log √(2 * π * (v : ℝ)) - (Real.log x - μ) ^ 2 / (2 * (v : ℝ))
  have hg_meas : Measurable g := by
    dsimp [g]; exact ((Real.measurable_log.neg).sub measurable_const).sub
      (((Real.measurable_log.sub_const μ).pow_const 2).div_const _)
  have hid_int : Integrable (fun y : ℝ ↦ y) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsq_int : Integrable (fun y : ℝ ↦ (y - μ) ^ 2) (gaussianReal μ v) :=
    (memLp_two_iff_integrable_sq (measurable_id.sub_const μ).aestronglyMeasurable).mp
      ((memLp_id_gaussianReal 2).sub (memLp_const μ))
  have hg_int : Integrable g (logNormalMeasure μ v) := by
    rw [logNormalMeasure_map_exp μ v, integrable_map_measure hg_meas.aestronglyMeasurable
      Real.measurable_exp.aemeasurable]
    have hcomp : (g ∘ Real.exp) =
        fun y : ℝ ↦ -y - Real.log √(2 * π * (v : ℝ)) - (y - μ) ^ 2 / (2 * (v : ℝ)) := by
      funext y; dsimp [g]; simp [Real.log_exp]
    rw [hcomp]
    exact ((hid_int.neg).sub (integrable_const _)).sub (hsq_int.div_const _)
  exact hg_int.congr (ae_eq_log_rnDeriv_logNormalMeasure μ hv).symm

/-- Exact differential entropy (in nats) of `logNormalMeasure μ v` when `v ≠ 0`:
`-∫ x, Real.log ((logNormalMeasure μ v).rnDeriv volume x).toReal ∂(logNormalMeasure μ v) =
  Real.log (√v * √(2 * π) * exp (μ + 1 / 2))`. -/
theorem neg_integral_log_rnDeriv_logNormalMeasure (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    -∫ x : ℝ, Real.log ((logNormalMeasure μ v).rnDeriv volume x).toReal
        ∂logNormalMeasure μ v =
      Real.log (√(v : ℝ) * √(2 * π) * Real.exp (μ + 1 / 2)) := by
  let g : ℝ → ℝ := fun x ↦
    -Real.log x - Real.log √(2 * π * (v : ℝ)) - (Real.log x - μ) ^ 2 / (2 * (v : ℝ))
  have hg_meas : Measurable g := by
    dsimp [g]; exact ((Real.measurable_log.neg).sub measurable_const).sub
      (((Real.measurable_log.sub_const μ).pow_const 2).div_const _)
  have hid_int : Integrable (fun y : ℝ ↦ y) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsq_int : Integrable (fun y : ℝ ↦ (y - μ) ^ 2) (gaussianReal μ v) :=
    (memLp_two_iff_integrable_sq (measurable_id.sub_const μ).aestronglyMeasurable).mp
      ((memLp_id_gaussianReal 2).sub (memLp_const μ))
  have hint_g :
      ∫ x : ℝ, g x ∂logNormalMeasure μ v = -μ - Real.log √(2 * π * (v : ℝ)) - 1 / 2 := by
    rw [logNormalMeasure_map_exp μ v,
      integral_map Real.measurable_exp.aemeasurable hg_meas.aestronglyMeasurable]
    have hcomp : (fun y : ℝ ↦ g (Real.exp y)) =
        fun y : ℝ ↦ -y - Real.log √(2 * π * (v : ℝ)) - (y - μ) ^ 2 / (2 * (v : ℝ)) := by
      funext y; dsimp [g]; simp [Real.log_exp]
    rw [hcomp,
      integral_sub (f := fun y ↦ -y - Real.log √(2 * π * (v : ℝ)))
        (g := fun y ↦ (y - μ) ^ 2 / (2 * (v : ℝ)))
        ((hid_int.neg).sub (integrable_const _)) (hsq_int.div_const _),
      integral_sub (f := fun y ↦ -y) (g := fun _ ↦ Real.log √(2 * π * (v : ℝ)))
        hid_int.neg (integrable_const _),
      integral_neg, integral_const, integral_div, integral_id_gaussianReal]
    have hvar : ∫ y : ℝ, (y - μ) ^ 2 ∂gaussianReal μ v = (v : ℝ) := by
      have hv_eq := variance_eq_integral (μ := gaussianReal μ v) measurable_id.aemeasurable
      rw [variance_id_gaussianReal] at hv_eq
      simpa [integral_id_gaussianReal] using hv_eq.symm
    have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hvar]; field_simp [hv_ne]
  rw [integral_congr_ae (ae_eq_log_rnDeriv_logNormalMeasure μ hv), hint_g]
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv.bot_lt
  have hsqrt_eq : √(2 * π * (v : ℝ)) = √(v : ℝ) * √(2 * π) := by
    rw [mul_comm (2 * π) (v : ℝ), Real.sqrt_mul hv_pos.le]
  rw [show -(-μ - Real.log √(2 * π * (v : ℝ)) - 1 / 2) =
        Real.log √(2 * π * (v : ℝ)) + Real.log (Real.exp (μ + 1 / 2)) by
      rw [Real.log_exp]; ring,
    ← Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne', hsqrt_eq]

/-- Exact differential entropy (in bits, base `2`) of `logNormalMeasure μ v` when `v ≠ 0`. -/
theorem neg_integral_logb_two_rnDeriv_logNormalMeasure (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    -∫ x : ℝ, Real.logb 2 ((logNormalMeasure μ v).rnDeriv volume x).toReal
        ∂logNormalMeasure μ v =
      Real.logb 2 (√(v : ℝ) * √(2 * π) * Real.exp (μ + 1 / 2)) := by
  have hdiv :
      (fun x : ℝ ↦ Real.logb 2 ((logNormalMeasure μ v).rnDeriv volume x).toReal) =
        fun x : ℝ ↦ Real.log ((logNormalMeasure μ v).rnDeriv volume x).toReal / Real.log 2 := by
    funext x; rfl
  rw [hdiv, integral_div, ← neg_div, neg_integral_log_rnDeriv_logNormalMeasure μ hv]
  rfl

/-- Exact differential entropy (in nats) of the moment-matched log-normal approximation for
`0 < m`, linking `-∫ x, Real.log ((μ.rnDeriv volume x).toReal) ∂μ` directly to the closed-form
entropy expression (Section 4.2, line 294). -/
theorem neg_integral_log_rnDeriv_jacobiThetaLogNormal {m : ℝ} (hm : 0 < m) :
    -∫ x : ℝ, Real.log ((logNormalMeasure (jacobiThetaLogNormalMu m)
          jacobiThetaLogNormalVar).rnDeriv volume x).toReal
        ∂logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar =
      Real.log (1 / 3 * √(5 * Real.exp 1 / 7) * π ^ ((5 : ℝ) / 2) * m *
        √(Real.log (√(7 / 5)))) := by
  rw [neg_integral_log_rnDeriv_logNormalMeasure (jacobiThetaLogNormalMu m)
    jacobiThetaLogNormalVar_ne_zero]
  have hbits := jacobiThetaLogNormal_entropy_bits hm
  simp only [Real.logb] at hbits
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [div_left_inj₀ hlog2] at hbits
  simpa [jacobiThetaLogNormalSigma_def, coe_jacobiThetaLogNormalVar] using hbits

/-- Exact differential entropy (in bits, base `2`) of the moment-matched log-normal approximation
for `0 < m`, linking `-∫ x, Real.logb 2 ((μ.rnDeriv volume x).toReal) ∂μ` directly to
`jacobiThetaLogNormal_entropy_bits` (Section 4.2, line 294). -/
theorem neg_integral_logb_two_rnDeriv_jacobiThetaLogNormal {m : ℝ} (hm : 0 < m) :
    -∫ x : ℝ, Real.logb 2 ((logNormalMeasure (jacobiThetaLogNormalMu m)
          jacobiThetaLogNormalVar).rnDeriv volume x).toReal
        ∂logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar =
      Real.logb 2 (1 / 3 * √(5 * Real.exp 1 / 7) * π ^ ((5 : ℝ) / 2) * m *
        √(Real.log (√(7 / 5)))) := by
  have hdiv :
      (fun x : ℝ ↦ Real.logb 2 ((logNormalMeasure (jacobiThetaLogNormalMu m)
          jacobiThetaLogNormalVar).rnDeriv volume x).toReal) =
        fun x : ℝ ↦ Real.log ((logNormalMeasure (jacobiThetaLogNormalMu m)
          jacobiThetaLogNormalVar).rnDeriv volume x).toReal / Real.log 2 := by
    funext x; rfl
  rw [hdiv, integral_div, ← neg_div, neg_integral_log_rnDeriv_jacobiThetaLogNormal hm]
  rfl

/-! ### 4. Log-normal maximum likelihood estimator and bias correction -/

/-- Sample log-mean MLE `μ̂ = (∑_{i=1}^n log(X_i)) / n` (Section 4.3, line 316). -/
def logNormalMuMLE {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, Real.log (X i ω)) / n

/-- Defining equation for `logNormalMuMLE`. -/
theorem logNormalMuMLE_def {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) :
    logNormalMuMLE X = fun ω ↦ (∑ i : Fin n, Real.log (X i ω)) / n := rfl

/-- Evaluation of `logNormalMuMLE` at a sample outcome `ω`. -/
@[simp, grind =]
theorem logNormalMuMLE_apply {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) :
    logNormalMuMLE X ω = (∑ i : Fin n, Real.log (X i ω)) / n := rfl

/-- Log-normal maximum likelihood estimator
`m̂ = (6 / π^2) * √(7 / 5) * (∏_{i=1}^n X_i)^{1/n}` for the Jacobi theta parameter `m`
(Section 4.3, Proposition (MLE), line 314). -/
def jacobiThetaLogNormalMLE {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (6 / π ^ 2) * √(7 / 5) * (∏ i : Fin n, X i ω) ^ ((1 : ℝ) / n)

/-- Defining equation for `jacobiThetaLogNormalMLE`. -/
theorem jacobiThetaLogNormalMLE_def {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) :
    jacobiThetaLogNormalMLE X =
      fun ω ↦ (6 / π ^ 2) * √(7 / 5) * (∏ i : Fin n, X i ω) ^ ((1 : ℝ) / n) := rfl

/-- Evaluation of `jacobiThetaLogNormalMLE` at a sample outcome `ω`. -/
@[simp, grind =]
theorem jacobiThetaLogNormalMLE_apply {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) :
    jacobiThetaLogNormalMLE X ω =
      (6 / π ^ 2) * √(7 / 5) * (∏ i : Fin n, X i ω) ^ ((1 : ℝ) / n) := rfl

private lemma hasLaw_log_of_hasLaw_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hY : HasLaw Y (logNormalMeasure μ v) P) :
    HasLaw (fun ω ↦ Real.log (Y ω)) (gaussianReal μ v) P where
  aemeasurable := Real.measurable_log.comp_aemeasurable hY.aemeasurable
  map_eq := by
    change P.map (Real.log ∘ Y) = gaussianReal μ v
    rw [← AEMeasurable.map_map_of_aemeasurable Real.measurable_log.aemeasurable hY.aemeasurable,
      hY.map_eq, logNormalMeasure_map_exp,
      Measure.map_map Real.measurable_log Real.measurable_exp]
    have hcomp : Real.log ∘ Real.exp = id := funext Real.log_exp
    rw [hcomp, Measure.map_id]

private lemma hasLaw_finset_sum_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal μ v) P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, Z i ω)
      (gaussianReal ((s.card : ℝ) * μ) ((s.card : ℝ≥0) * v)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    exact
      { aemeasurable := aemeasurable_const
        map_eq := by rw [Measure.map_const, measure_univ, one_smul] }
  | @insert a s ha ih =>
    have hind_as : IndepFun (Z a) (fun ω ↦ ∑ i ∈ s, Z i ω) P := by
      convert (hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hZ i).aemeasurable) ha).symm
      simp
    have hsum_law := gaussianReal_add_gaussianReal_of_indepFun hind_as (hZ a) ih
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, Z i ω) = Z a + fun ω ↦ ∑ i ∈ s, Z i ω := by
      ext ω; simp [Finset.sum_insert ha]
    have hgauss_eq :
        gaussianReal (((insert a s).card : ℝ) * μ) (((insert a s).card : ℝ≥0) * v) =
          gaussianReal (μ + (s.card : ℝ) * μ) (v + (s.card : ℝ≥0) * v) := by
      rw [Finset.card_insert_of_notMem ha]
      congr 1 <;> push_cast <;> ring
    rw [hfn, hgauss_eq]
    exact
      { aemeasurable := (hZ a).aemeasurable.add ih.aemeasurable
        map_eq := hsum_law }

/-- Exact Gaussian sampling distribution of the sample log-mean `logNormalMuMLE X`:
for `0 < n` and i.i.d. `X_i ~ LogNormal(μ(m), σ^2)`,
`logNormalMuMLE X ~ Gaussian(μ(m), σ^2 / n)` (Section 4.3, line 316). -/
theorem hasLaw_logNormalMuMLE {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {m : ℝ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i,
      HasLaw (X i) (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) P) :
    HasLaw (logNormalMuMLE X)
      (gaussianReal (jacobiThetaLogNormalMu m) (jacobiThetaLogNormalVar / (n : ℝ≥0))) P := by
  have : IsProbabilityMeasure P := (hX ⟨0, hn⟩).isProbabilityMeasure
  let Z : Fin n → Ω → ℝ := fun i ω ↦ Real.log (X i ω)
  have hindZ : iIndepFun Z P := hindep.comp (fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log)
  have hZ : ∀ i, HasLaw (Z i)
      (gaussianReal (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) P :=
    fun i ↦ hasLaw_log_of_hasLaw_logNormalMeasure (hX i)
  have hsum := hasLaw_finset_sum_gaussianReal hindZ hZ Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hdiv := gaussianReal_div_const hsum (n : ℝ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hvar_eq : ∀ (v : ℝ≥0), (v : ℝ) = (n : ℝ) ^ 2 →
      (n : ℝ≥0) * jacobiThetaLogNormalVar / v = jacobiThetaLogNormalVar / (n : ℝ≥0) := by
    intro v hv
    ext
    change ((n : ℝ) * (jacobiThetaLogNormalVar : ℝ)) / (v : ℝ) =
      (jacobiThetaLogNormalVar : ℝ) / (n : ℝ)
    rw [hv]
    field_simp [hn_ne]
  rw [mul_div_cancel_left₀ _ hn_ne, hvar_eq _ rfl] at hdiv
  exact hdiv

/-- The variance `σ^2 / n` of `logNormalMuMLE X` converges to `0` as `n → ∞`. -/
theorem tendsto_variance_logNormalMuMLE :
    Tendsto (fun n : ℕ ↦ ((jacobiThetaLogNormalVar / (n : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Identity relating `log m` and `jacobiThetaLogNormalMu m` for `0 < m`:
`log m = jacobiThetaLogNormalMu m + log((6 / π^2) * √(7 / 5))`. -/
theorem log_eq_jacobiThetaLogNormalMu_add {m : ℝ} (hm : 0 < m) :
    Real.log m = jacobiThetaLogNormalMu m + Real.log ((6 / π ^ 2) * √(7 / 5)) := by
  rw [jacobiThetaLogNormalMu_def, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  have hsqrt : √(5 / 7 : ℝ) * √(7 / 5 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num), show (5 / 7 : ℝ) * (7 / 5) = 1 by norm_num, Real.sqrt_one]
  symm
  calc
    1 / 6 * √(5 / 7) * π ^ 2 * m * (6 / π ^ 2 * √(7 / 5))
      = m * (√(5 / 7) * √(7 / 5)) := by field_simp [Real.pi_pos.ne']
    _ = m := by rw [hsqrt, mul_one]

/-- Exact log-normal sampling distribution of the plug-in MLE `jacobiThetaLogNormalMLE X`:
for `0 < m`, `0 < n`, and i.i.d. `X_i ~ LogNormal(μ(m), σ^2)`,
`jacobiThetaLogNormalMLE X ~ LogNormal(log m, σ^2 / n)` (Section 4.3, line 314). -/
theorem hasLaw_jacobiThetaLogNormalMLE {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {m : ℝ} (hm : 0 < m) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i,
      HasLaw (X i) (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) P) :
    HasLaw (jacobiThetaLogNormalMLE X)
      (logNormalMeasure (Real.log m) (jacobiThetaLogNormalVar / (n : ℝ≥0))) P := by
  set c : ℝ := Real.log ((6 / π ^ 2) * √(7 / 5))
  have hc_exp : Real.exp c = (6 / π ^ 2) * √(7 / 5) := Real.exp_log (by positivity)
  have hmu_add := gaussianReal_add_const (hasLaw_logNormalMuMLE hn hindep hX) c
  rw [← log_eq_jacobiThetaLogNormalMu_add hm] at hmu_add
  have hexp_law : HasLaw (fun ω ↦ Real.exp (logNormalMuMLE X ω + c))
      (logNormalMeasure (Real.log m) (jacobiThetaLogNormalVar / (n : ℝ≥0))) P :=
    { aemeasurable := Real.measurable_exp.comp_aemeasurable hmu_add.aemeasurable
      map_eq := by
        change P.map (Real.exp ∘ fun ω ↦ logNormalMuMLE X ω + c) = _
        rw [← AEMeasurable.map_map_of_aemeasurable Real.measurable_exp.aemeasurable
          hmu_add.aemeasurable, hmu_add.map_eq, logNormalMeasure_map_exp] }
  have hpos_all : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < X i ω := by
    rw [ae_all_iff]
    intro i
    have hpos_law := ae_pos_logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar
    rw [← (hX i).map_eq, ae_map_iff (hX i).aemeasurable measurableSet_Ioi] at hpos_law
    exact hpos_law
  have hae : (fun ω ↦ Real.exp (logNormalMuMLE X ω + c)) =ᵐ[P] jacobiThetaLogNormalMLE X := by
    filter_upwards [hpos_all] with ω hω
    rw [Real.exp_add, hc_exp, jacobiThetaLogNormalMLE_apply, mul_comm _ ((6 / π ^ 2) * √(7 / 5))]
    congr 1
    rw [logNormalMuMLE_apply, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹,
      ← Real.log_prod (fun i _ ↦ (hω i).ne'),
      ← one_div, Real.rpow_def_of_pos (Finset.prod_pos fun i _ ↦ hω i), mul_comm]
  exact hexp_law.congr hae.symm

/-- Exact expectation of `jacobiThetaLogNormalMLE X` under `logNormalMeasure (log m) (v / n)`
for `0 < m` and `0 < n`: `m * exp(σ^2 / (2n))`. -/
theorem integral_jacobiThetaLogNormalMLE (n : ℕ) {m : ℝ} (hm : 0 < m) :
    ∫ x, x ∂logNormalMeasure (Real.log m) (jacobiThetaLogNormalVar / (n : ℝ≥0)) =
      m * Real.exp ((jacobiThetaLogNormalVar : ℝ) / (2 * n)) := by
  rw [integral_id_logNormalMeasure, Real.exp_add, Real.exp_log hm, NNReal.coe_div,
    NNReal.coe_natCast]
  congr 2; ring

/-- Asymptotic unbiasedness of `jacobiThetaLogNormalMLE`: as `n → ∞`, its expected value
`m * exp(σ^2 / (2n))` converges to `m`. -/
theorem tendsto_integral_jacobiThetaLogNormalMLE (m : ℝ) :
    Tendsto (fun n : ℕ ↦ m * Real.exp ((jacobiThetaLogNormalVar : ℝ) / (2 * n))) atTop (𝓝 m) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (jacobiThetaLogNormalVar : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  simpa using tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hdiv)

/-- Exact variance of `jacobiThetaLogNormalMLE X` under `logNormalMeasure (log m) (v / n)`
for `0 < m` and `0 < n`: `m^2 * exp(σ^2 / n) * (exp(σ^2 / n) - 1)`. -/
theorem variance_jacobiThetaLogNormalMLE (n : ℕ) {m : ℝ} (hm : 0 < m) :
    Var[id; logNormalMeasure (Real.log m) (jacobiThetaLogNormalVar / (n : ℝ≥0))] =
      m ^ 2 * Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) *
        (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1) := by
  rw [variance_id_logNormalMeasure,
    show 2 * Real.log m + ((jacobiThetaLogNormalVar / (n : ℝ≥0) : ℝ≥0) : ℝ) =
      (2 : ℕ) * Real.log m + ((jacobiThetaLogNormalVar / (n : ℝ≥0) : ℝ≥0) : ℝ) by norm_num,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log hm, NNReal.coe_div, NNReal.coe_natCast]
  ring

/-- Exact log-normal distribution of the bias-corrected estimator
`exp(-σ^2 / (2n)) * jacobiThetaLogNormalMLE X`, matching the law stated on line 314 of
`csch.tex`. -/
theorem hasLaw_biasCorrected_jacobiThetaLogNormalMLE {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {m : ℝ} (hm : 0 < m) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hX : ∀ i,
      HasLaw (X i) (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) P) :
    HasLaw (fun ω ↦ Real.exp (-((jacobiThetaLogNormalVar : ℝ) / (2 * n))) *
        jacobiThetaLogNormalMLE X ω)
      (logNormalMeasure (jacobiThetaLogNormalMu m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
        Real.log ((6 / π ^ 2) * √(7 / 5))) (jacobiThetaLogNormalVar / (n : ℝ≥0))) P := by
  have hmle := hasLaw_jacobiThetaLogNormalMLE hn hm hindep hX
  set s : ℝ := -((jacobiThetaLogNormalVar : ℝ) / (2 * n))
  have heq_mu : Real.log m + s =
      jacobiThetaLogNormalMu m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
        Real.log ((6 / π ^ 2) * √(7 / 5)) := by
    rw [log_eq_jacobiThetaLogNormalMu_add hm]; dsimp [s]; ring
  rw [← heq_mu]
  refine
    { aemeasurable := (hmle.aemeasurable.const_mul _)
      map_eq := ?_ }
  change P.map ((fun x : ℝ ↦ Real.exp s * x) ∘ jacobiThetaLogNormalMLE X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
    hmle.aemeasurable, hmle.map_eq, logNormalMeasure_map_exp,
    Measure.map_map (measurable_const_mul _) Real.measurable_exp,
    logNormalMeasure_map_exp, ← gaussianReal_map_add_const s,
    Measure.map_map Real.measurable_exp (measurable_add_const s)]
  congr 1; ext y; simp [Real.exp_add, mul_comm]

/-- Unbiased expectation `m` of the bias-corrected estimator
`exp(-σ^2 / (2n)) * jacobiThetaLogNormalMLE X` for `0 < m` and `0 < n`
(Section 4.3, line 314). -/
theorem integral_biasCorrected_jacobiThetaLogNormalMLE {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    ∫ x, x ∂logNormalMeasure (jacobiThetaLogNormalMu m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
        Real.log ((6 / π ^ 2) * √(7 / 5))) (jacobiThetaLogNormalVar / (n : ℝ≥0)) = m := by
  have heq_mu : jacobiThetaLogNormalMu m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
      Real.log ((6 / π ^ 2) * √(7 / 5)) =
      Real.log m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) := by
    rw [log_eq_jacobiThetaLogNormalMu_add hm]; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [heq_mu, integral_id_logNormalMeasure, NNReal.coe_div, NNReal.coe_natCast,
    show Real.log m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
      (jacobiThetaLogNormalVar : ℝ) / n / 2 = Real.log m by field_simp [hn_ne]; ring,
    Real.exp_log hm]

/-- Exact variance `m^2 * (exp(σ^2 / n) - 1)` of the bias-corrected estimator
`exp(-σ^2 / (2n)) * jacobiThetaLogNormalMLE X` for `0 < m` and `0 < n`
(Section 4.3, line 314). -/
theorem variance_biasCorrected_jacobiThetaLogNormalMLE {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    Var[id; logNormalMeasure (jacobiThetaLogNormalMu m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
        Real.log ((6 / π ^ 2) * √(7 / 5))) (jacobiThetaLogNormalVar / (n : ℝ≥0))] =
      m ^ 2 * (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1) := by
  have heq_mu : jacobiThetaLogNormalMu m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
      Real.log ((6 / π ^ 2) * √(7 / 5)) =
      Real.log m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) := by
    rw [log_eq_jacobiThetaLogNormalMu_add hm]; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [heq_mu, variance_id_logNormalMeasure, NNReal.coe_div, NNReal.coe_natCast,
    show 2 * (Real.log m - (jacobiThetaLogNormalVar : ℝ) / (2 * n)) +
      (jacobiThetaLogNormalVar : ℝ) / n = (2 : ℕ) * Real.log m by
      push_cast; field_simp [hn_ne]; ring,
    Real.exp_nat_mul, Real.exp_log hm]
  ring

/-- First-order asymptotic variance scaling of `jacobiThetaLogNormalMLE`:
for `0 < m`, `n * Var(m̂_n) → m ^ 2 * σ ^ 2` as `n → ∞` (Section 4.3, line 314). -/
theorem tendsto_mul_variance_jacobiThetaLogNormalMLE {m : ℝ} (hm : 0 < m) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * Var[id; logNormalMeasure (Real.log m) (jacobiThetaLogNormalVar / (n : ℝ≥0))])
      atTop (𝓝 (m ^ 2 * (jacobiThetaLogNormalVar : ℝ))) := by
  have hv_pos : 0 < (jacobiThetaLogNormalVar : ℝ) := jacobiThetaLogNormalVar_ne_zero.bot_lt
  have h_arg_tend : Tendsto (fun n : ℕ ↦ (jacobiThetaLogNormalVar : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_arg_within :
      Tendsto (fun n : ℕ ↦ (jacobiThetaLogNormalVar : ℝ) / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_arg_tend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos hv_pos (Nat.cast_pos.mpr hn)
  have h_slope :
      Tendsto (fun n : ℕ ↦ ((jacobiThetaLogNormalVar : ℝ) / (n : ℝ))⁻¹ *
          (Real.exp ((jacobiThetaLogNormalVar : ℝ) / (n : ℝ)) - 1))
        atTop (𝓝 1) := by
    simpa only [Function.comp_def, zero_add, Real.exp_zero, smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right.comp h_arg_within
  have h_exp : Tendsto (fun n : ℕ ↦ Real.exp ((jacobiThetaLogNormalVar : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp h_arg_tend
  have h_prod :
      Tendsto (fun n : ℕ ↦ (m ^ 2 * (jacobiThetaLogNormalVar : ℝ)) *
          Real.exp ((jacobiThetaLogNormalVar : ℝ) / (n : ℝ)) *
          (((jacobiThetaLogNormalVar : ℝ) / (n : ℝ))⁻¹ *
            (Real.exp ((jacobiThetaLogNormalVar : ℝ) / (n : ℝ)) - 1)))
        atTop (𝓝 ((m ^ 2 * (jacobiThetaLogNormalVar : ℝ)) * 1 * 1)) :=
    (tendsto_const_nhds.mul h_exp).mul h_slope
  rw [mul_one, mul_one] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [variance_jacobiThetaLogNormalMLE n hm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : (jacobiThetaLogNormalVar : ℝ) ≠ 0 := hv_pos.ne'
  field_simp [hn_ne, hv_ne]

/-- Joint non-vacuity witness for the i.i.d. log-normal MLE model (`0 < n`, `0 < m`). -/
theorem exists_jacobiThetaLogNormalMLE_model {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin n → Ω → ℝ),
      iIndepFun X P ∧
      (∀ i, HasLaw (X i)
        (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) P) ∧
      HasLaw (jacobiThetaLogNormalMLE X)
        (logNormalMeasure (Real.log m) (jacobiThetaLogNormalVar / (n : ℝ≥0))) P := by
  let μln := logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μln
  have hP : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun (fun i (ω : Fin n → ℝ) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hX : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℝ ↦ ω i) μln P :=
    fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μln) i).hasLaw
  exact ⟨Fin n → ℝ, inferInstance, P, hP, fun i ω ↦ ω i, hind, hX,
    hasLaw_jacobiThetaLogNormalMLE hn hm hind hX⟩

/-- Case-1 disproof for Section 4.3 (`csch.tex:314`, `arXiv:2111.05336`): under the i.i.d.
log-normal hypotheses of `hasLaw_jacobiThetaLogNormalMLE` (`0 < n`, `0 < m`), the unshifted MLE
`jacobiThetaLogNormalMLE X` satisfies none of the shifted distribution, mean `m`, or variance
`m^2 (exp(σ^2/n) - 1)` formulas printed on line 314. -/
theorem jacobiThetaLogNormalMLE_ne_shifted_law_mean_variance {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hn : 0 < n) {m : ℝ} (hm : 0 < m)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i,
      HasLaw (X i) (logNormalMeasure (jacobiThetaLogNormalMu m) jacobiThetaLogNormalVar) P) :
    P.map (jacobiThetaLogNormalMLE X) ≠
        logNormalMeasure (jacobiThetaLogNormalMu m - (jacobiThetaLogNormalVar : ℝ) / (2 * n) +
          Real.log ((6 / π ^ 2) * √(7 / 5))) (jacobiThetaLogNormalVar / (n : ℝ≥0)) ∧
      ∫ ω, jacobiThetaLogNormalMLE X ω ∂P ≠ m ∧
      Var[jacobiThetaLogNormalMLE X; P] ≠
        m ^ 2 * (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1) := by
  have hmle := hasLaw_jacobiThetaLogNormalMLE hn hm hindep hX
  have hv_pos : 0 < (jacobiThetaLogNormalVar : ℝ) := jacobiThetaLogNormalVar_ne_zero.bot_lt
  have h_exp_half : 1 < Real.exp ((jacobiThetaLogNormalVar : ℝ) / (2 * n)) :=
    Real.one_lt_exp_iff.mpr (div_pos hv_pos (by positivity))
  have h_exp_full : 1 < Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) :=
    Real.one_lt_exp_iff.mpr (div_pos hv_pos (Nat.cast_pos.mpr hn))
  have hmean :
      ∫ ω, jacobiThetaLogNormalMLE X ω ∂P =
        m * Real.exp ((jacobiThetaLogNormalVar : ℝ) / (2 * n)) := by
    rw [hmle.integral_eq, integral_jacobiThetaLogNormalMLE n hm]
  have hmean_gt : m < ∫ ω, jacobiThetaLogNormalMLE X ω ∂P := by
    rw [hmean]; exact lt_mul_of_one_lt_right hm h_exp_half
  have hvar :
      Var[jacobiThetaLogNormalMLE X; P] =
        m ^ 2 * Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) *
          (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1) := by
    rw [hmle.variance_eq, variance_jacobiThetaLogNormalMLE n hm]
  have hvar_gt :
      m ^ 2 * (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1) <
        Var[jacobiThetaLogNormalMLE X; P] := by
    rw [hvar]
    have hbase_pos : 0 < m ^ 2 * (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1) :=
      mul_pos (sq_pos_of_pos hm) (sub_pos.mpr h_exp_full)
    calc
      m ^ 2 * (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1)
        < (m ^ 2 * (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1)) *
            Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) :=
          lt_mul_of_one_lt_right hbase_pos h_exp_full
      _ = m ^ 2 * Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) *
            (Real.exp ((jacobiThetaLogNormalVar : ℝ) / n) - 1) := by ring
  refine ⟨?_, hmean_gt.ne', hvar_gt.ne'⟩
  intro hlaw_eq
  have hint_eq := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) hlaw_eq
  rw [hmle.map_eq, integral_jacobiThetaLogNormalMLE n hm,
    integral_biasCorrected_jacobiThetaLogNormalMLE hn hm] at hint_eq
  linarith [hmean, hmean_gt]

end ProbabilityTheory

end Papers.arxiv_2111_05336

end
