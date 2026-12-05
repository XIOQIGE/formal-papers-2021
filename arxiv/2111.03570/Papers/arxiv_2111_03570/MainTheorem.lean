module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco De Angelis, Ander Gray, "Why the
   1-Wasserstein distance is the area between the two marginal CDFs", arXiv:2111.03570,
   https://arxiv.org/abs/2111.03570. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_03570.CopulaTransport
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Attainment of the 1-Wasserstein Distance at the $M$ Copula and Area Between Marginal CDFs

This module formalizes Section 2 (Theorem 2.1, Equations (4)–(7), and Figure 1) of Marco
De Angelis and Ander Gray, *"Why the 1-Wasserstein distance is the area between the two marginal
CDFs"* (`arXiv:2111.03570v1`), proved under standard Lean axioms.

Using the Vallender representation and the Fréchet–Hoeffding bounds $W \le C \le M$ on bivariate
copulas, the Vallender integrand is minimized pointwise at the comonotonicity copula
$M(u, v) = \min\{u, v\}$, where it collapses to $|F_\mu(t) - F_\nu(t)|$. Consequently, the
1-Wasserstein infimum over all copulas is attained at $C = M$, reduces on the diagonal $u = v$
to the $L^1([0, 1])$ distance between the marginal quantile functions, and equals the total area
$\int_{\mathbb{R}} |F_\mu(t) - F_\nu(t)| \, dt$ between the two marginal cumulative distribution
functions. The final section instantiates the pointwise and integral ordering on the
Gaussian–uniform benchmark $X \sim \mathcal{N}(15, 1)$, $Y \sim U(12, 16)$.

## Main declarations

* `Papers.arxiv_2111_03570.vallenderIntegrand_frechetUpper_le`,
  `Papers.arxiv_2111_03570.vallenderIntegrand_le_frechetLower`,
  `Papers.arxiv_2111_03570.vallenderIntegrand_frechetUpper_eq_abs_sub`: pointwise
  Fréchet–Hoeffding ordering of the Vallender integrand and its collapse to $|F_\mu(t) - F_\nu(t)|$
  at $C = M$.
* `Papers.arxiv_2111_03570.lintegral_enorm_sub_frechetUpper_le`,
  `Papers.arxiv_2111_03570.integral_abs_sub_frechetUpper_le`,
  `Papers.arxiv_2111_03570.lintegral_enorm_sub_copulaCoupling_frechetUpper_le`,
  `Papers.arxiv_2111_03570.integral_abs_sub_copulaCoupling_frechetUpper_le`: optimality of the
  $M$ copula across all copula couplings.
* `Papers.arxiv_2111_03570.lintegral_enorm_sub_frechetUpper_eq_diagonal`,
  `Papers.arxiv_2111_03570.integral_abs_sub_frechetUpper_eq_diagonal`: diagonal reduction of the
  $M$-copula integral to the unit interval $[0, 1]$.
* `Papers.arxiv_2111_03570.copulaCoupling_frechetUpper_attains_wassersteinOne`,
  `Papers.arxiv_2111_03570.wassersteinOne_eq_lintegral_quantile_sub`,
  `Papers.arxiv_2111_03570.wassersteinOne_toReal_eq_intervalIntegral_quantile_sub`,
  `Papers.arxiv_2111_03570.wassersteinOne_eq_lintegral_cdf_sub`,
  `Papers.arxiv_2111_03570.wassersteinOne_toReal_eq_integral_cdf_sub`,
  `Papers.arxiv_2111_03570.th_main`: attainment of $W_1$ at the $M$ copula, the quantile
  integral representation, and the area-between-CDFs theorem.
* `Papers.arxiv_2111_03570.wizardNormal`,
  `Papers.arxiv_2111_03570.wizardUniform`,
  `Papers.arxiv_2111_03570.wizard_hat_integrand_bounds`,
  `Papers.arxiv_2111_03570.wizard_hat_area_ordering`,
  `Papers.arxiv_2111_03570.wizard_hat_strict_area_ordering`: Gaussian–uniform benchmark
  $X \sim \mathcal{N}(15, 1)$, $Y \sim U(12, 16)$ illustrating the pointwise and area inequalities.

## Source correspondence

* Section 2, Equation `\label{eq:integrand_inequality}`:
  `vallenderIntegrand_frechetUpper_le`, `vallenderIntegrand_le_frechetLower`,
  `vallenderIntegrand_frechetUpper_eq_abs_sub`.
* Section 2, Equations `\label{eq:M_lower_expectation}` and `\label{eq:w1_M_copula}`:
  `lintegral_enorm_sub_frechetUpper_le`, `integral_abs_sub_frechetUpper_le`,
  `lintegral_enorm_sub_copulaCoupling_frechetUpper_le`,
  `integral_abs_sub_copulaCoupling_frechetUpper_le`.
* Section 2, Equation `\label{eq:w1_M_copula_2}`:
  `lintegral_enorm_sub_frechetUpper_eq_diagonal`, `integral_abs_sub_frechetUpper_eq_diagonal`.
* Section 2, Theorem 2.1 (`\label{th:main}`, Equation `\label{eq:main_integral}`), and area
  between marginal CDFs: `copulaCoupling_frechetUpper_attains_wassersteinOne`,
  `wassersteinOne_eq_lintegral_quantile_sub`,
  `wassersteinOne_toReal_eq_intervalIntegral_quantile_sub`,
  `wassersteinOne_eq_lintegral_cdf_sub`, `wassersteinOne_toReal_eq_integral_cdf_sub`,
  `th_main_ennreal`, `th_main`.
* Section 2, Figure 1 (`\label{fig:wizard_hat}`): `wizardNormal`, `wizardUniform`,
  `wizard_hat_integrand_bounds`, `wizard_hat_area_ordering`, `wizard_hat_strict_area_ordering`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2111_03570

/-! ### 1. Pointwise Integrand Inequality and Collapse at the `M` Copula -/

/-- Pointwise Fréchet–Hoeffding lower bound on the Vallender integrand: replacing any copula `C`
by the upper Fréchet–Hoeffding copula `Copula.frechetUpper` minimizes the integrand
`F_μ(t) + F_ν(t) - 2 C(F_μ(t), F_ν(t))` at every `t : ℝ`. -/
theorem vallenderIntegrand_frechetUpper_le (μ ν : Measure ℝ)
    (C : ProbabilityTheory.Copula) (t : ℝ) :
    cdf μ t + cdf ν t - 2 * Copula.frechetUpper (cdfUnit μ t) (cdfUnit ν t) ≤
      cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t) := by
  have hle : C (cdfUnit μ t) (cdfUnit ν t) ≤
      Copula.frechetUpper (cdfUnit μ t) (cdfUnit ν t) := by
    rw [Copula.frechetUpper_apply]
    exact C.le_frechetUpper (cdfUnit μ t) (cdfUnit ν t)
  linarith

/-- Pointwise Fréchet–Hoeffding upper bound on the Vallender integrand: replacing any copula `C`
by the lower Fréchet–Hoeffding copula `Copula.frechetLower` maximizes the integrand
`F_μ(t) + F_ν(t) - 2 C(F_μ(t), F_ν(t))` at every `t : ℝ`. -/
theorem vallenderIntegrand_le_frechetLower (μ ν : Measure ℝ)
    (C : ProbabilityTheory.Copula) (t : ℝ) :
    cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t) ≤
      cdf μ t + cdf ν t - 2 * Copula.frechetLower (cdfUnit μ t) (cdfUnit ν t) := by
  have hle : Copula.frechetLower (cdfUnit μ t) (cdfUnit ν t) ≤
      C (cdfUnit μ t) (cdfUnit ν t) := by
    rw [Copula.frechetLower_apply]
    exact C.frechetLower_le (cdfUnit μ t) (cdfUnit ν t)
  linarith

/-- At the upper Fréchet–Hoeffding copula `Copula.frechetUpper`, the Vallender integrand
simplifies algebraically to the vertical distance `|F_μ(t) - F_ν(t)|` between the marginal
cumulative distribution functions. -/
theorem vallenderIntegrand_frechetUpper_eq_abs_sub (μ ν : Measure ℝ) (t : ℝ) :
    cdf μ t + cdf ν t - 2 * Copula.frechetUpper (cdfUnit μ t) (cdfUnit ν t) =
      |cdf μ t - cdf ν t| := by
  rw [Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit]
  rcases le_total (cdf μ t) (cdf ν t) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Explicit algebraic formula for the Vallender integrand at the lower Fréchet–Hoeffding
copula `Copula.frechetLower`. -/
theorem vallenderIntegrand_frechetLower_eq (μ ν : Measure ℝ) (t : ℝ) :
    cdf μ t + cdf ν t - 2 * Copula.frechetLower (cdfUnit μ t) (cdfUnit ν t) =
      cdf μ t + cdf ν t - 2 * max (cdf μ t + cdf ν t - 1) 0 := by
  rw [Copula.frechetLower_apply, coe_cdfUnit, coe_cdfUnit]

/-! ### 2. Optimality of the `M` Copula and Diagonal Reduction -/

/-- Extended Vallender integral inequality: the `Copula.frechetUpper` integrand gives the
smallest extended Lebesgue integral over `ℝ` among all bivariate copulas. -/
theorem lintegral_vallender_frechetUpper_le (μ ν : Measure ℝ)
    (C : ProbabilityTheory.Copula) :
    (∫⁻ t : ℝ,
        ENNReal.ofReal (cdf μ t + cdf ν t - 2 * Copula.frechetUpper (cdfUnit μ t) (cdfUnit ν t))) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t)) :=
  lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (vallenderIntegrand_frechetUpper_le μ ν C t)

/-- Bochner Vallender integral inequality for integrable real probability laws. -/
theorem integral_vallender_frechetUpper_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    (∫ t : ℝ, cdf μ t + cdf ν t - 2 * Copula.frechetUpper (cdfUnit μ t) (cdfUnit ν t)) ≤
      ∫ t : ℝ, cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t) :=
  integral_mono (integrable_vallenderIntegrand μ ν hμ hν Copula.frechetUpper)
    (integrable_vallenderIntegrand μ ν hμ hν C) (vallenderIntegrand_frechetUpper_le μ ν C)

/-- Optimality of `Copula.frechetUpper` for the extended quantile transport integral over
`[0, 1]²`. -/
theorem lintegral_enorm_sub_frechetUpper_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ProbabilityTheory.Copula) :
    ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂Copula.frechetUpper.measure ≤
      ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂C.measure := by
  rw [← lintegral_vallender_eq_lintegral_quantile μ ν Copula.frechetUpper,
    ← lintegral_vallender_eq_lintegral_quantile μ ν C]
  exact lintegral_vallender_frechetUpper_le μ ν C

/-- Upper bound by `Copula.frechetLower` for the extended quantile transport integral over
`[0, 1]²`. -/
theorem lintegral_enorm_sub_le_frechetLower (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ProbabilityTheory.Copula) :
    ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂C.measure ≤
      ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂Copula.frechetLower.measure := by
  rw [← lintegral_vallender_eq_lintegral_quantile μ ν C,
    ← lintegral_vallender_eq_lintegral_quantile μ ν Copula.frechetLower]
  exact lintegral_mono fun t ↦
    ENNReal.ofReal_le_ofReal (vallenderIntegrand_le_frechetLower μ ν C t)

/-- Optimality of `Copula.frechetUpper` for the Bochner quantile transport integral over
`[0, 1]²` when `μ` and `ν` have finite first moments. -/
theorem integral_abs_sub_frechetUpper_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂Copula.frechetUpper.measure ≤
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂C.measure := by
  rw [← integral_vallender_eq_integral_quantile μ ν hμ hν Copula.frechetUpper,
    ← integral_vallender_eq_integral_quantile μ ν hμ hν C]
  exact integral_vallender_frechetUpper_le μ ν hμ hν C

/-- Upper bound by `Copula.frechetLower` for the Bochner quantile transport integral over
`[0, 1]²` when `μ` and `ν` have finite first moments. -/
theorem integral_abs_sub_le_frechetLower (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂C.measure ≤
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂Copula.frechetLower.measure := by
  rw [← integral_vallender_eq_integral_quantile μ ν hμ hν C,
    ← integral_vallender_eq_integral_quantile μ ν hμ hν Copula.frechetLower]
  exact integral_mono (integrable_vallenderIntegrand μ ν hμ hν C)
    (integrable_vallenderIntegrand μ ν hμ hν Copula.frechetLower)
    (vallenderIntegrand_le_frechetLower μ ν C)

/-- Coupling-expectation optimality of `Copula.frechetUpper` in `ℝ≥0∞`:
`𝔼_M ‖X - Y‖ₑ ≤ 𝔼_C ‖X - Y‖ₑ` for every bivariate copula `C`. -/
theorem lintegral_enorm_sub_copulaCoupling_frechetUpper_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ProbabilityTheory.Copula) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν Copula.frechetUpper) ≤
      ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C) := by
  rw [lintegral_enorm_sub_copulaCoupling_eq_quantile,
    lintegral_enorm_sub_copulaCoupling_eq_quantile]
  exact lintegral_enorm_sub_frechetUpper_le μ ν C

/-- Coupling-expectation upper bound by `Copula.frechetLower` in `ℝ≥0∞`:
`𝔼_C ‖X - Y‖ₑ ≤ 𝔼_W ‖X - Y‖ₑ` for every bivariate copula `C`. -/
theorem lintegral_enorm_sub_copulaCoupling_le_frechetLower (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ProbabilityTheory.Copula) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C) ≤
      ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν Copula.frechetLower) := by
  rw [lintegral_enorm_sub_copulaCoupling_eq_quantile,
    lintegral_enorm_sub_copulaCoupling_eq_quantile]
  exact lintegral_enorm_sub_le_frechetLower μ ν C

/-- Coupling-expectation optimality of `Copula.frechetUpper` in `ℝ`:
`𝔼_M |X - Y| ≤ 𝔼_C |X - Y|` for every bivariate copula `C`. -/
theorem integral_abs_sub_copulaCoupling_frechetUpper_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν Copula.frechetUpper) ≤
      ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C) := by
  rw [integral_abs_sub_copulaCoupling_eq_quantile, integral_abs_sub_copulaCoupling_eq_quantile]
  exact integral_abs_sub_frechetUpper_le μ ν hμ hν C

/-- Coupling-expectation upper bound by `Copula.frechetLower` in `ℝ`:
`𝔼_C |X - Y| ≤ 𝔼_W |X - Y|` for every bivariate copula `C`. -/
theorem integral_abs_sub_copulaCoupling_le_frechetLower (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C) ≤
      ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν Copula.frechetLower) := by
  rw [integral_abs_sub_copulaCoupling_eq_quantile, integral_abs_sub_copulaCoupling_eq_quantile]
  exact integral_abs_sub_le_frechetLower μ ν hμ hν C

/-- Diagonal reduction for `Copula.frechetUpper` in `ℝ≥0∞` on `[0, 1]`:
since `Copula.frechetUpper.measure` is concentrated on the diagonal `{(u, u) : u ∈ [0, 1]}`,
the double integral over `[0, 1]²` reduces to the single integral over `[0, 1]`. -/
theorem lintegral_enorm_sub_frechetUpper_eq_diagonal (μ ν : Measure ℝ) :
    ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂Copula.frechetUpper.measure =
      ∫⁻ u in Set.Icc (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ := by
  have hf : Measurable fun p : ℝ × ℝ ↦ ‖μ.quantile p.1 - ν.quantile p.2‖ₑ := by fun_prop
  have hd : Measurable fun u : ℝ ↦ (u, u) := by fun_prop
  rw [Measure.restrict_eq_self_of_ae_mem Copula.frechetUpper.ae_mem_Icc_measure,
    Copula.measure_frechetUpper, lintegral_map hf hd, unitUniformMeasure_def]

/-- Diagonal reduction for `Copula.frechetUpper` in `ℝ≥0∞` on `(0, 1)`. -/
theorem lintegral_enorm_sub_frechetUpper_eq_diagonal_Ioo (μ ν : Measure ℝ) :
    ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂Copula.frechetUpper.measure =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ := by
  rw [lintegral_enorm_sub_frechetUpper_eq_diagonal, ← unitUniformMeasure_def,
    unitUniformMeasure_eq_Ioo]

/-- Diagonal reduction for `Copula.frechetUpper` in `ℝ` as a set integral over `[0, 1]`. -/
theorem integral_abs_sub_frechetUpper_eq_diagonal_Icc (μ ν : Measure ℝ) :
    ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂Copula.frechetUpper.measure =
      ∫ u in Set.Icc (0 : ℝ) 1, |μ.quantile u - ν.quantile u| := by
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |μ.quantile p.1 - ν.quantile p.2|)
      (unitUniformMeasure.map fun u : ℝ ↦ (u, u)) := by fun_prop
  have hd : Measurable fun u : ℝ ↦ (u, u) := by fun_prop
  rw [Measure.restrict_eq_self_of_ae_mem Copula.frechetUpper.ae_mem_Icc_measure,
    Copula.measure_frechetUpper, integral_map hd.aemeasurable hf, unitUniformMeasure_def]

/-- Diagonal reduction for `Copula.frechetUpper` in `ℝ` as an interval integral over `0..1`. -/
theorem integral_abs_sub_frechetUpper_eq_diagonal (μ ν : Measure ℝ) :
    ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂Copula.frechetUpper.measure =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| := by
  rw [integral_abs_sub_frechetUpper_eq_diagonal_Icc, ← unitUniformMeasure_def,
    integral_unitUniformMeasure]

/-! ### 3. Main Theorem: Attainment at the `M` Copula and Area Between Marginal CDFs -/

private lemma enorm_sub_copulaCoupling_eq_ofReal_integral {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C) =
      ENNReal.ofReal (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling μ ν C)) := by
  have hint := integrable_abs_sub_of_isCoupling hμ hν (isCoupling_copulaCoupling μ ν C)
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _)]
  refine lintegral_congr fun z ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]

/-- **Attainment of the 1-Wasserstein distance at the `M` copula**: for any two real probability
laws `μ` and `ν`, the infimum defining `wassersteinOne μ ν` is attained at
`copulaCoupling μ ν Copula.frechetUpper`. -/
theorem copulaCoupling_frechetUpper_attains_wassersteinOne (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν Copula.frechetUpper) = wassersteinOne μ ν := by
  rw [wassersteinOne_eq_iInf_copulaCoupling]
  refine le_antisymm ?_ (iInf_le _ Copula.frechetUpper)
  exact le_iInf fun C ↦ lintegral_enorm_sub_copulaCoupling_frechetUpper_le μ ν C

/-- Existential attainment statement: there exists a bivariate copula `C` (namely
`Copula.frechetUpper`) attaining `wassersteinOne μ ν`. -/
theorem exists_copula_attains_wassersteinOne (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ C : ProbabilityTheory.Copula, C = Copula.frechetUpper ∧
      ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C) = wassersteinOne μ ν :=
  ⟨Copula.frechetUpper, rfl, copulaCoupling_frechetUpper_attains_wassersteinOne μ ν⟩

/-- Real-valued Bochner attainment of `wassersteinOne μ ν` at `Copula.frechetUpper` for
integrable real probability laws. -/
theorem copulaCoupling_frechetUpper_attains_wassersteinOne_toReal (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν Copula.frechetUpper) = (wassersteinOne μ ν).toReal := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne μ ν,
    enorm_sub_copulaCoupling_eq_ofReal_integral hμ hν Copula.frechetUpper,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- Extended 1-Wasserstein distance as the `L¹([0, 1])` distance between the marginal quantile
functions (unconditional for all real probability measures). -/
theorem wassersteinOne_eq_lintegral_quantile_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν = ∫⁻ u in Set.Icc (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne μ ν,
    lintegral_enorm_sub_copulaCoupling_eq_quantile,
    lintegral_enorm_sub_frechetUpper_eq_diagonal]

/-- Extended 1-Wasserstein distance as the `L¹((0, 1))` distance between the marginal quantile
functions. -/
theorem wassersteinOne_eq_lintegral_quantile_sub_Ioo (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ := by
  rw [wassersteinOne_eq_lintegral_quantile_sub, ← unitUniformMeasure_def, unitUniformMeasure_eq_Ioo]

/-- Real-valued 1-Wasserstein distance as the interval integral over `0..1` of the absolute
difference of the marginal quantile functions. -/
theorem wassersteinOne_toReal_eq_intervalIntegral_quantile_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal = ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne_toReal μ ν hμ hν,
    integral_abs_sub_copulaCoupling_eq_quantile, integral_abs_sub_frechetUpper_eq_diagonal]

/-- Real-valued 1-Wasserstein distance as the set integral over `[0, 1]` of the absolute
difference of the marginal quantile functions. -/
theorem wassersteinOne_toReal_eq_integral_quantile_sub_Icc (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal = ∫ u in Set.Icc (0 : ℝ) 1, |μ.quantile u - ν.quantile u| := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne_toReal μ ν hμ hν,
    integral_abs_sub_copulaCoupling_eq_quantile, integral_abs_sub_frechetUpper_eq_diagonal_Icc]

/-- **Area between marginal CDFs (`ℝ≥0∞`, unconditional)**: for any two real probability measures
`μ` and `ν`, `wassersteinOne μ ν` equals the extended Lebesgue integral of `‖F_μ(t) - F_ν(t)‖ₑ`
over `ℝ`. -/
theorem wassersteinOne_eq_lintegral_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν = ∫⁻ t : ℝ, ‖cdf μ t - cdf ν t‖ₑ := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne μ ν,
    lintegral_enorm_sub_copulaCoupling_eq_vallender]
  refine lintegral_congr fun t ↦ ?_
  rw [vallenderIntegrand_frechetUpper_eq_abs_sub, Real.eNorm_eq_ofReal_abs]

/-- **Area between marginal CDFs (`ℝ≥0∞`, Vallender form)**: for any two real probability measures
`μ` and `ν`, `wassersteinOne μ ν` equals `∫⁻ t, ENNReal.ofReal (F_μ(t) + F_ν(t) -
2 min(F_μ(t), F_ν(t)))`. -/
theorem wassersteinOne_eq_lintegral_vallender_frechetUpper (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν =
      ∫⁻ t : ℝ, ENNReal.ofReal (cdf μ t + cdf ν t - 2 * min (cdf μ t) (cdf ν t)) := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne μ ν,
    lintegral_enorm_sub_copulaCoupling_eq_vallender]
  refine lintegral_congr fun t ↦ ?_
  rw [Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit]

/-- Integrability of the CDF difference `t ↦ |F_μ(t) - F_ν(t)|` over `ℝ` for integrable real
probability laws `μ` and `ν`. -/
theorem integrable_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun t : ℝ ↦ |cdf μ t - cdf ν t|) := by
  have hint := integrable_vallenderIntegrand μ ν hμ hν Copula.frechetUpper
  have heq : (fun t : ℝ ↦
      cdf μ t + cdf ν t - 2 * Copula.frechetUpper (cdfUnit μ t) (cdfUnit ν t)) =
      fun t : ℝ ↦ |cdf μ t - cdf ν t| :=
    funext (vallenderIntegrand_frechetUpper_eq_abs_sub μ ν)
  rwa [heq] at hint

/-- **Area between marginal CDFs (`ℝ`, Bochner integral)**: for any two integrable real
probability measures `μ` and `ν`, the 1-Wasserstein distance equals the area
`∫ t : ℝ, |F_μ(t) - F_ν(t)|` between their cumulative distribution functions. -/
theorem wassersteinOne_toReal_eq_integral_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal = ∫ t : ℝ, |cdf μ t - cdf ν t| := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne_toReal μ ν hμ hν,
    integral_abs_sub_copulaCoupling_eq_vallender μ ν hμ hν Copula.frechetUpper]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  exact vallenderIntegrand_frechetUpper_eq_abs_sub μ ν t

/-- **Area between marginal CDFs (`ℝ`, Vallender minimum form)**: for any two integrable real
probability measures `μ` and `ν`, `(wassersteinOne μ ν).toReal =
∫ t : ℝ, F_μ(t) + F_ν(t) - 2 min(F_μ(t), F_ν(t))`. -/
theorem wassersteinOne_toReal_eq_integral_vallender_frechetUpper (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal =
      ∫ t : ℝ, cdf μ t + cdf ν t - 2 * min (cdf μ t) (cdf ν t) := by
  rw [← copulaCoupling_frechetUpper_attains_wassersteinOne_toReal μ ν hμ hν,
    integral_abs_sub_copulaCoupling_eq_vallender μ ν hμ hν Copula.frechetUpper]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit]

/-- Direct equality between the `L¹([0, 1])` quantile distance and the extended area between
the two marginal cumulative distribution functions. -/
theorem lintegral_quantile_sub_eq_lintegral_cdf_sub (μ ν : Measure ℝ) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ =
      ∫⁻ t : ℝ, ‖cdf μ t - cdf ν t‖ₑ := by
  rw [← unitUniformMeasure_def, unitUniformMeasure_eq_Ioo]
  exact TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub μ ν

/-- Direct equality between the interval integral of the quantile difference over `0..1` and the
area `∫ t : ℝ, |F_μ(t) - F_ν(t)|` between the two marginal CDFs. -/
theorem integral_quantile_sub_eq_integral_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u|) = ∫ t : ℝ, |cdf μ t - cdf ν t| := by
  rw [← wassersteinOne_toReal_eq_intervalIntegral_quantile_sub μ ν hμ hν,
    wassersteinOne_toReal_eq_integral_cdf_sub μ ν hμ hν]

/-- **Main theorem (extended-real form)**: for any two real probability laws `μ` and `ν`,
`Copula.frechetUpper` minimizes the copula transport cost, attains `wassersteinOne μ ν`,
reduces to the `L¹([0, 1])` quantile integral, and equals the area between the marginal CDFs. -/
theorem th_main_ennreal (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ C : ProbabilityTheory.Copula,
      ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν Copula.frechetUpper) ≤
        ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C)) ∧
    (∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν Copula.frechetUpper) = wassersteinOne μ ν) ∧
    (wassersteinOne μ ν = ∫⁻ u in Set.Icc (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ) ∧
    (wassersteinOne μ ν = ∫⁻ t : ℝ, ‖cdf μ t - cdf ν t‖ₑ) :=
  ⟨lintegral_enorm_sub_copulaCoupling_frechetUpper_le μ ν,
    copulaCoupling_frechetUpper_attains_wassersteinOne μ ν,
    wassersteinOne_eq_lintegral_quantile_sub μ ν,
    wassersteinOne_eq_lintegral_cdf_sub μ ν⟩

/-- **Main theorem (Bochner integral form)**: for any two integrable real probability laws `μ` and
`ν`, `Copula.frechetUpper` minimizes `𝔼_C |X - Y|`, attains `(wassersteinOne μ ν).toReal`,
equals the interval integral `∫ u in (0 : ℝ)..1, |F_μ⁻¹(u) - F_ν⁻¹(u)|`, and equals the area
`∫ t : ℝ, |F_μ(t) - F_ν(t)|` between the two marginal cumulative distribution functions. -/
theorem th_main (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∀ C : ProbabilityTheory.Copula,
      ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν Copula.frechetUpper) ≤
        ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C)) ∧
    (∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν Copula.frechetUpper) =
      (wassersteinOne μ ν).toReal) ∧
    ((wassersteinOne μ ν).toReal = ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u|) ∧
    ((wassersteinOne μ ν).toReal = ∫ t : ℝ, |cdf μ t - cdf ν t|) ∧
    ((wassersteinOne μ ν).toReal =
      ∫ t : ℝ, cdf μ t + cdf ν t - 2 * min (cdf μ t) (cdf ν t)) :=
  ⟨integral_abs_sub_copulaCoupling_frechetUpper_le μ ν hμ hν,
    copulaCoupling_frechetUpper_attains_wassersteinOne_toReal μ ν hμ hν,
    wassersteinOne_toReal_eq_intervalIntegral_quantile_sub μ ν hμ hν,
    wassersteinOne_toReal_eq_integral_cdf_sub μ ν hμ hν,
    wassersteinOne_toReal_eq_integral_vallender_frechetUpper μ ν hμ hν⟩

/-! ### 4. Gaussian–Uniform Benchmark (`X ∼ N(15, 1)` and `Y ∼ U(12, 16)`) -/

/-- The normal marginal distribution `mathcal{N}(15, 1)` from the Gaussian–uniform benchmark. -/
def wizardNormal : Measure ℝ := ProbabilityTheory.gaussianReal 15 1

/-- Definitional unfolding of `wizardNormal`. -/
theorem wizardNormal_def : wizardNormal = ProbabilityTheory.gaussianReal 15 1 := (rfl)

/-- The uniform marginal distribution `U(12, 16)` from the Gaussian–uniform benchmark. -/
def wizardUniform : Measure ℝ := TauCeti.Probability.uniformMeasure 12 16

/-- Definitional unfolding of `wizardUniform`. -/
theorem wizardUniform_def : wizardUniform = TauCeti.Probability.uniformMeasure 12 16 := (rfl)

/-- `wizardNormal` is a probability measure. -/
instance instIsProbabilityMeasureWizardNormal : IsProbabilityMeasure wizardNormal := by
  rw [wizardNormal_def]
  infer_instance

/-- `wizardUniform` is a probability measure. -/
instance instIsProbabilityMeasureWizardUniform : IsProbabilityMeasure wizardUniform := by
  rw [wizardUniform_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- `wizardNormal` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassWizardNormal : NullSingletonClass wizardNormal := by
  rw [wizardNormal_def]
  exact ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero

/-- `wizardUniform` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassWizardUniform : NullSingletonClass wizardUniform :=
  ⟨fun x ↦ by
    rw [wizardUniform_def, TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩

/-- The cumulative distribution function of `wizardNormal` is continuous on `ℝ`. -/
theorem continuous_cdf_wizardNormal : Continuous (cdf wizardNormal) :=
  Measure.continuous_cdf_of_noAtoms wizardNormal

/-- The cumulative distribution function of `wizardUniform` is continuous on `ℝ`. -/
theorem continuous_cdf_wizardUniform : Continuous (cdf wizardUniform) :=
  Measure.continuous_cdf_of_noAtoms wizardUniform

/-- `wizardNormal` has a finite first moment (`Integrable id wizardNormal`). -/
theorem integrable_id_wizardNormal : Integrable id wizardNormal := by
  rw [wizardNormal_def]
  refine (TauCeti.Probability.integrable_abs_gaussianReal 15 1).mono'
    measurable_id.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [id_eq, Real.norm_eq_abs]

/-- `wizardUniform` has a finite first moment (`Integrable id wizardUniform`). -/
theorem integrable_id_wizardUniform : Integrable id wizardUniform := by
  rw [wizardUniform_def]
  exact TauCeti.Probability.integrable_uniformMeasure
    (continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

/-- Pointwise Fréchet–Hoeffding envelope for the Vallender integrand of `X ∼ N(15, 1)` and
`Y ∼ U(12, 16)`: for every copula `C` and every `t : ℝ`, the integrand is bounded below by the
`M`-copula curve `|F_X(t) - F_Y(t)|` and bounded above by the `W`-copula curve. -/
theorem wizard_hat_integrand_bounds (C : ProbabilityTheory.Copula) (t : ℝ) :
    |cdf wizardNormal t - cdf wizardUniform t| ≤
      cdf wizardNormal t + cdf wizardUniform t -
        2 * C (cdfUnit wizardNormal t) (cdfUnit wizardUniform t) ∧
    cdf wizardNormal t + cdf wizardUniform t -
        2 * C (cdfUnit wizardNormal t) (cdfUnit wizardUniform t) ≤
      cdf wizardNormal t + cdf wizardUniform t -
        2 * Copula.frechetLower (cdfUnit wizardNormal t) (cdfUnit wizardUniform t) := by
  refine ⟨?_, vallenderIntegrand_le_frechetLower wizardNormal wizardUniform C t⟩
  rw [← vallenderIntegrand_frechetUpper_eq_abs_sub wizardNormal wizardUniform t]
  exact vallenderIntegrand_frechetUpper_le wizardNormal wizardUniform C t

/-- Area ordering for `X ∼ N(15, 1)` and `Y ∼ U(12, 16)`: for every bivariate copula `C`, the
area underneath the Vallender curve lies between
`(wassersteinOne wizardNormal wizardUniform).toReal` (attained at `C = Copula.frechetUpper`, where
it equals `∫ t, |F_X(t) - F_Y(t)|`) and the `W`-copula area. -/
theorem wizard_hat_area_ordering (C : ProbabilityTheory.Copula) :
    (wassersteinOne wizardNormal wizardUniform).toReal ≤
      (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * C (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) ∧
    (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * C (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) ≤
      (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * Copula.frechetLower (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) ∧
    ((∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * Copula.frechetUpper (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) =
      (wassersteinOne wizardNormal wizardUniform).toReal ∧
    (wassersteinOne wizardNormal wizardUniform).toReal =
      ∫ t : ℝ, |cdf wizardNormal t - cdf wizardUniform t|) := by
  have hN := integrable_id_wizardNormal
  have hU := integrable_id_wizardUniform
  have hW1 : (wassersteinOne wizardNormal wizardUniform).toReal =
      ∫ t : ℝ, |cdf wizardNormal t - cdf wizardUniform t| :=
    wassersteinOne_toReal_eq_integral_cdf_sub wizardNormal wizardUniform hN hU
  have hM : (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
      2 * Copula.frechetUpper (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) =
      (wassersteinOne wizardNormal wizardUniform).toReal := by
    rw [hW1]
    exact integral_congr_ae
      (.of_forall (vallenderIntegrand_frechetUpper_eq_abs_sub wizardNormal wizardUniform))
  refine ⟨?_, ?_, hM, hW1⟩
  · rw [← hM]
    exact integral_vallender_frechetUpper_le wizardNormal wizardUniform hN hU C
  · exact integral_mono (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU C)
      (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.frechetLower)
      (vallenderIntegrand_le_frechetLower wizardNormal wizardUniform C)

private lemma cdf_wizardNormal_fifteen : cdf wizardNormal 15 = 1 / 2 := by
  have hsym : (ProbabilityTheory.gaussianReal 15 1).map (fun x : ℝ ↦ 30 - x) =
      ProbabilityTheory.gaussianReal 15 1 := by
    rw [ProbabilityTheory.gaussianReal_map_const_sub]
    norm_num
  have hmeas : Measurable (fun x : ℝ ↦ (30 : ℝ) - x) := by fun_prop
  have hpre : (fun x : ℝ ↦ (30 : ℝ) - x) ⁻¹' Set.Iic 15 = Set.Ici 15 := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Ici]
    constructor <;> intro h <;> linarith
  have hcdf_eq : cdf wizardNormal 15 = wizardNormal.real (Set.Ici 15) := by
    rw [cdf_eq_real, wizardNormal_def]
    conv_lhs => rw [← hsym]
    rw [map_measureReal_apply hmeas measurableSet_Iic, hpre]
  have hsplit : Set.Ici (15 : ℝ) = Set.Ioi 15 ∪ {15} := by
    ext x
    simp [le_iff_lt_or_eq, or_comm]
  have hdisj : Disjoint (Set.Ioi (15 : ℝ)) {15} :=
    disjoint_singleton_right.mpr self_notMem_Ioi
  have hici : wizardNormal.real (Set.Ici 15) =
      wizardNormal.real (Set.Ioi 15) + wizardNormal.real {15} :=
    hsplit ▸ measureReal_union hdisj (measurableSet_singleton 15)
  have hoi : wizardNormal.real (Set.Ioi 15) = 1 - cdf wizardNormal 15 :=
    wizardNormal.measureReal_Ioi_eq_one_sub_cdf 15
  have hsing : wizardNormal.real {15} = 0 := by
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  linarith

private lemma cdf_wizardUniform_fifteen : cdf wizardUniform 15 = 3 / 4 := by
  rw [wizardUniform_def, TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
  split_ifs with h1 h2
  · linarith
  · linarith
  · norm_num

private lemma continuous_vallenderIntegrand_wizard (C : ProbabilityTheory.Copula) :
    Continuous fun t : ℝ ↦ cdf wizardNormal t + cdf wizardUniform t -
      2 * C (cdfUnit wizardNormal t) (cdfUnit wizardUniform t) := by
  have hunit1 : Continuous (cdfUnit wizardNormal) :=
    continuous_induced_rng.mpr (by simpa [Function.comp_def, coe_cdfUnit] using
      continuous_cdf_wizardNormal)
  have hunit2 : Continuous (cdfUnit wizardUniform) :=
    continuous_induced_rng.mpr (by simpa [Function.comp_def, coe_cdfUnit] using
      continuous_cdf_wizardUniform)
  have hC : Continuous fun t : ℝ ↦ C (cdfUnit wizardNormal t) (cdfUnit wizardUniform t) :=
    C.continuous_uncurry.comp (hunit1.prodMk hunit2)
  exact (continuous_cdf_wizardNormal.add continuous_cdf_wizardUniform).sub (continuous_const.mul hC)

/-- Strict area separation on the Gaussian–uniform benchmark `X ∼ N(15, 1)`, `Y ∼ U(12, 16)`:
the `M`-copula area is strictly smaller than the independence-copula area, which in turn is
strictly smaller than the `W`-copula area. -/
theorem wizard_hat_strict_area_ordering :
    (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * Copula.frechetUpper (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) <
      (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * Copula.indep (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) ∧
    (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * Copula.indep (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) <
      (∫ t : ℝ, cdf wizardNormal t + cdf wizardUniform t -
        2 * Copula.frechetLower (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)) := by
  have hN := integrable_id_wizardNormal
  have hU := integrable_id_wizardUniform
  let fM : ℝ → ℝ := fun t ↦ cdf wizardNormal t + cdf wizardUniform t -
    2 * Copula.frechetUpper (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)
  let fI : ℝ → ℝ := fun t ↦ cdf wizardNormal t + cdf wizardUniform t -
    2 * Copula.indep (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)
  let fW : ℝ → ℝ := fun t ↦ cdf wizardNormal t + cdf wizardUniform t -
    2 * Copula.frechetLower (cdfUnit wizardNormal t) (cdfUnit wizardUniform t)
  have hfM_15 : fM 15 = 1 / 4 := by
    dsimp [fM]
    rw [Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit,
      cdf_wizardNormal_fifteen, cdf_wizardUniform_fifteen]
    norm_num
  have hfI_15 : fI 15 = 1 / 2 := by
    dsimp [fI]
    rw [Copula.indep_apply, coe_cdfUnit, coe_cdfUnit,
      cdf_wizardNormal_fifteen, cdf_wizardUniform_fifteen]
    norm_num
  have hfW_15 : fW 15 = 3 / 4 := by
    dsimp [fW]
    rw [Copula.frechetLower_apply, coe_cdfUnit, coe_cdfUnit,
      cdf_wizardNormal_fifteen, cdf_wizardUniform_fifteen]
    norm_num
  have hMI_pos : 0 < ∫ t : ℝ, (fI t - fM t) := by
    refine integral_pos_of_integrable_nonneg_ne_zero
      ((continuous_vallenderIntegrand_wizard Copula.indep).sub
        (continuous_vallenderIntegrand_wizard Copula.frechetUpper))
      ((integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.indep).sub
        (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.frechetUpper))
      (fun t ↦ sub_nonneg.mpr
        (vallenderIntegrand_frechetUpper_le wizardNormal wizardUniform Copula.indep t))
      (x := 15) (by rw [hfI_15, hfM_15]; norm_num)
  have hIW_pos : 0 < ∫ t : ℝ, (fW t - fI t) := by
    refine integral_pos_of_integrable_nonneg_ne_zero
      ((continuous_vallenderIntegrand_wizard Copula.frechetLower).sub
        (continuous_vallenderIntegrand_wizard Copula.indep))
      ((integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.frechetLower).sub
        (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.indep))
      (fun t ↦ sub_nonneg.mpr
        (vallenderIntegrand_le_frechetLower wizardNormal wizardUniform Copula.indep t))
      (x := 15) (by rw [hfW_15, hfI_15]; norm_num)
  rw [integral_sub
    (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.indep)
    (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.frechetUpper),
    sub_pos] at hMI_pos
  rw [integral_sub
    (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.frechetLower)
    (integrable_vallenderIntegrand wizardNormal wizardUniform hN hU Copula.indep),
    sub_pos] at hIW_pos
  exact ⟨hMI_pos, hIW_pos⟩

end Papers.arxiv_2111_03570

end
