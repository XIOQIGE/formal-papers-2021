module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saeed Bajalan, Nastaran Bajalan, "Novel ANN method for solving ordinary and fractional
Black-Scholes equation", arXiv:2105.11240 (v1), https://arxiv.org/abs/2105.11240
(DOI: 10.1155/2021/5511396). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_11240.AdamAndConvexity
public import Papers.arxiv_2105_11240.TimeDiscretization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Finance.BlackScholes.Greeks
import TauCeti.Probability.Finance.BlackScholes.Limits

/-!
# Benchmark Examples and Experimental Configurations

Formalizes Section 4 (lines 467–815) of Bajalan and Bajalan (`arXiv:2105.11240v1`):

1. **Standard normal integral bridge**: connects the paper's cumulative normal integral
   $N(x) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^x \exp(-\frac{1}{2} y^2)\,\mathrm{d}y$ (Section 4)
   to `ProbabilityTheory.cdf (gaussianReal 0 1) x`.
2. **Example 4.1 (European Call Option, lines 472–499)**: formalizes
   $r = 0.05$, $\sigma = 0.2$, $K = 10$, $T = 1$, $b = 15$, the closed-form Black–Scholes
   call solution `example1ExactCall`, the PDE verification $L U = 0$, terminal and
   zero-spot conditions, the repaired far-field asymptotic $\lim_{S \to \infty} (U(S, t) - (S - K
   \mathrm{e}^{-r(T - t)})) = 0$, domain-mapping strike alignment ($l = 0.6$), and compiling
   counterexamples to literal Eq. (31) (`+∂_t U`) and literal Eq. (25)
   (`exp(-rt)`).
3. **Example 4.2 (Time-Fractional Model, lines 582–611)**: formalizes the
   parameters ($r = 0.05$, $\sigma = 0.25$, $a = \frac{1}{2}\sigma^2$, $b = r - a$, $c = r$),
   source term $f(S, t)$ (Eq. 29), exact solution $U_{\mathrm{exact}}(S, t) = (t + 1)^2 S^2
   (1 - S)$ (`Papers.arxiv_2105_11240.example2Exact`), exact Caputo derivative evaluation via
   `RiemannLiouville`, verification of the repaired time-fractional PDE and boundary/initial
   conditions ($U(0, t) = 0$, $U(1, t) = 0$, $U(S, 0) = S^2(1 - S)$), and compiling
   counterexamples to the literal PDE misprint ($\partial_{tt}, \partial_t$ in Eq. 27), literal
   left boundary $U(0, t) = t$ (Eq. 28, line 592), and literal initial condition $U(S, 0) =
   S^2(S - 1)$
   (Eq. 28, line 594).
4. **Example 4.3 (European Put Option, lines 693–812)**: formalizes
   $r = 0.05$, $\sigma = 0.2$, $K = 10$, $T = 1$, $b = 15$, the closed-form Black–Scholes
   put solution `example3ExactPut`, the PDE verification $L U = 0$, terminal,
   zero-spot, and far-field boundary conditions, put–call parity linking Examples 4.1 and 4.3, and
   compiling counterexamples to literal Eq. (31) and literal Eq. (32) (line 705).

## Main declarations

- `standardNormalCdfIntegral`, `standardNormalCdfIntegral_eq_cdf`:
  Gaussian integral bridge.
- `example1ExactCall`, `example1ExactCall_eq_formula`,
  `Papers.arxiv_2105_11240.blackScholesOperator_example1ExactCall_eq_zero`,
  `Papers.arxiv_2105_11240.tendsto_example1ExactCall_farField`,
  `Papers.arxiv_2105_11240.example1_literal_eq_euroex_counterexample`,
  `example1_literal_farField_counterexample`: Example 4.1 verification and errata
  counterexamples.
- `Papers.arxiv_2105_11240.example2Source`, `Papers.arxiv_2105_11240.example2Exact`,
  `Papers.arxiv_2105_11240.caputoDeriv_example2Exact`,
  `Papers.arxiv_2105_11240.fractionalBlackScholesOperator_example2Exact_eq_zero`,
  `Papers.arxiv_2105_11240.example2_literal_pde_counterexample`,
  `Papers.arxiv_2105_11240.example2_literal_leftBC_counterexample`,
  `example2_literal_initial_counterexample`: Example 4.2 exact fractional PDE
  verification and errata counterexamples.
- `Papers.arxiv_2105_11240.example3ExactPut`, `Papers.arxiv_2105_11240.example3ExactPut_eq_formula`,
  `Papers.arxiv_2105_11240.blackScholesOperator_example3ExactPut_eq_zero`,
  `Papers.arxiv_2105_11240.tendsto_example3ExactPut_farField`,
  `Papers.arxiv_2105_11240.example1_example3_putCallParity`,
  `Papers.arxiv_2105_11240.example3_literal_eq_euroex_counterexample`,
  `Papers.arxiv_2105_11240.example3_literal_spotZero_counterexample`: Example 4.3 verification and
  errata counterexamples.

## Source correspondence

- Compiled source `elsarticle-template.tex`, Section 4 (lines 467–815):
  - Example 4.1 (Eqs. 25–26, lines 472–499): `example1ExactCall`,
    `example1ExactCall_eq_formula`, `blackScholesOperator_example1ExactCall_eq_zero`,
    `example1ExactCall_terminal`, `example1ExactCall_spot_zero`,
    `tendsto_example1ExactCall_farField`, `example1_domainMap_strike_alignment`,
    `example1_literal_eq_euroex_counterexample`, `example1_literal_farField_counterexample`.
  - Example 4.2 (Eqs. 27–30, lines 582–611): `example2Source`, `example2Exact`,
    `caputoDeriv_example2Exact`, `fractionalBlackScholesOperator_example2Exact_eq_zero`,
    `example2Exact_zero_spot`, `example2Exact_one_spot`, `example2Exact_initial`,
    `example2_literal_pde_counterexample`, `example2_literal_leftBC_counterexample`,
    `example2_literal_initial_counterexample`.
  - Example 4.3 (Eqs. 31–33, lines 693–812): `example3ExactPut`,
    `example3ExactPut_eq_formula`, `blackScholesOperator_example3ExactPut_eq_zero`,
    `example3ExactPut_terminal`, `example3ExactPut_spot_zero`,
    `tendsto_example3ExactPut_farField`, `example1_example3_putCallParity`,
    `example3_literal_eq_euroex_counterexample`, `example3_literal_spotZero_counterexample`.

## Formalization Notes

- **Eq. (31) (line 699, cited in Example 4.1 at line 474 and Example 4.3 at line
  698)**: writes $L U(S, t) = +\frac{\partial U}{\partial t} - \frac{\sigma^2}{2} S^2
  \frac{\partial^2 U}{\partial S^2} - r S \frac{\partial U}{\partial S} + r U$ with a positive
  sign $+\frac{\partial U}{\partial t}$ instead of $-\frac{\partial U}{\partial t}$ as in
  Eq. (2) (line 129). Refuted on the exact call and put solutions by
  `example1_literal_eq_euroex_counterexample` and `example3_literal_eq_euroex_counterexample`.
- **Example 4.1, Eq. (25) (line 479)**: writes the far-field boundary condition as
  $\lim_{S \to \infty} U(S, t) = S - K \exp(-r t)$ using elapsed time $t$ instead of remaining
  maturity $T - t$ ($S - K \exp(-r(T - t))$). Refuted at $t = 0$ by
  `example1_literal_farField_counterexample`.
- **Example 4.2, Eq. (27) (line 586)**: misprints the spatial derivatives
  $\frac{\partial^2 U}{\partial S^2}$ and $\frac{\partial U}{\partial S}$ as time derivatives
  $\frac{\partial^2 U(s, t)}{\partial t^2}$ and $\frac{\partial U(s, t)}{\partial t}$, and writes
  a chained `= ... = 0` equality. Refuted on `example2Exact` at $(S, t) = (1/2, 1)$ by
  `example2_literal_pde_counterexample`.
- **Example 4.2, Eq. (28) (line 592)**: writes $U(0, t) = t$ instead of $U(0, t) = 0$. Refuted on
  `example2Exact` by `example2_literal_leftBC_counterexample`.
- **Example 4.2, Eq. (28) (line 594)**: writes $U(S, 0) = S^2(S - 1)$ instead of $U(S, 0) =
  S^2(1 - S)$.
  Refuted on `example2Exact` by `example2_literal_initial_counterexample`.
- **Example 4.3, Eq. (32) (line 705)**: writes the zero-spot boundary condition as $V(0, t) = K
  \exp(-r t)$
  using elapsed time $t$ instead of remaining maturity $T - t$ ($K \exp(-r(T - t))$). Refuted at
  $t = 0$ by `example3_literal_spotZero_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.BlackScholes TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2105_11240

/-! ### Standard Normal Integral Bridge -/

section NormalBridge

/-- Cumulative standard normal integral as written in Section 4 (Examples 4.1 and 4.3):
$N(x) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^x \exp\!\left(-\frac{1}{2} y^2\right) \mathrm{d}y$. -/
noncomputable def standardNormalCdfIntegral (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ y in Iic x, Real.exp (-(1 / 2 : ℝ) * y ^ 2)

/-- Definitional unfolding of `standardNormalCdfIntegral`. -/
theorem standardNormalCdfIntegral_def (x : ℝ) :
    standardNormalCdfIntegral x =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ y in Iic x, Real.exp (-(1 / 2 : ℝ) * y ^ 2) := rfl

/-- Exact agreement between `standardNormalCdfIntegral` and `cdf (gaussianReal 0 1)`. -/
theorem standardNormalCdfIntegral_eq_cdf (x : ℝ) :
    standardNormalCdfIntegral x = cdf (gaussianReal 0 1) x := by
  rw [cdf_gaussianReal_eq 0 one_ne_zero x, ← integral_Iic_gaussianPDFReal 0 one_ne_zero x,
    standardNormalCdfIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  ring_nf

end NormalBridge

/-! ### Literal Eq. (699) Operator for Errata Witnesses -/

/-- Literal operator written in Eq. (31) (line 699):
$L_{\mathrm{lit}} U(S, t) = +\frac{\partial U}{\partial t} -
\frac{\sigma^2}{2} S^2 \frac{\partial^2 U}{\partial S^2} -
r S \frac{\partial U}{\partial S} + r U$, which has $+\frac{\partial U}{\partial t}$ instead of
$-\frac{\partial U}{\partial t}$ as in Eq. (2) (line 129). -/
noncomputable def literalEuroExOperator (σ r : ℝ) (U : ℝ → ℝ → ℝ) (S t : ℝ) : ℝ :=
  deriv (fun τ ↦ U S τ) t - (σ ^ 2 / 2) * S ^ 2 * deriv (deriv fun x ↦ U x t) S -
    r * S * deriv (fun x ↦ U x t) S + r * U S t

/-- Relation between `literalEuroExOperator` and `blackScholesOperator`:
$L_{\mathrm{lit}} U(S, t) = L U(S, t) + 2 \frac{\partial U}{\partial t}(S, t)$. -/
theorem literalEuroExOperator_eq_add (σ r : ℝ) (U : ℝ → ℝ → ℝ) (S t : ℝ) :
    literalEuroExOperator σ r U S t =
      blackScholesOperator σ r U S t + 2 * deriv (fun τ ↦ U S τ) t := by
  rw [literalEuroExOperator, blackScholesOperator_def]
  ring

/-! ### Example 4.1: European Call Option -/

section Example1Call

/-- Interest rate $r = 0.05$ for Example 4.1 (line 474). -/
noncomputable def example1Rate : ℝ := 1 / 20
/-- Volatility $\sigma = 0.2$ for Example 4.1 (line 474). -/
noncomputable def example1Vol : ℝ := 1 / 5
/-- Strike price $K = 10$ for Example 4.1 (line 474). -/
def example1Strike : ℝ := 10
/-- Maturity $T = 1$ for Example 4.1 (line 482). -/
def example1Maturity : ℝ := 1
/-- Truncated upper bound $b = 15$ for Example 4.1 (line 496). -/
def example1TruncBound : ℝ := 15

/-- Exact European call solution for Example 4.1 (Eq. 26):
$U_{\mathrm{exact}}(S, t) = \mathrm{callValue}\;S\;0.05\;0.2\;10\;(1 - t)$. -/
noncomputable def example1ExactCall (S t : ℝ) : ℝ :=
  callValue S example1Rate example1Vol example1Strike (example1Maturity - t)

/-- Definitional unfolding of `example1ExactCall`. -/
theorem example1ExactCall_def (S t : ℝ) :
    example1ExactCall S t =
      callValue S example1Rate example1Vol example1Strike (example1Maturity - t) := rfl

/-- Explicit analytical Black–Scholes call formula in Eq. (26) for $S > 0$ and $t < 1$:
$U_{\mathrm{exact}}(S, t) = S N(d_1) - K \mathrm{e}^{-r(T - t)} N(d_2)$. -/
theorem example1ExactCall_eq_formula {S t : ℝ} (hS : 0 < S) (ht : t < example1Maturity) :
    example1ExactCall S t =
      S * standardNormalCdfIntegral
          (dPlus S example1Rate example1Vol example1Strike (example1Maturity - t)) -
        example1Strike * Real.exp (-example1Rate * (example1Maturity - t)) *
          standardNormalCdfIntegral
            (dMinus S example1Rate example1Vol example1Strike (example1Maturity - t)) := by
  rw [example1ExactCall_def, callValue_of_pos hS (sub_pos.mpr ht), callPrice_def,
    standardNormalCdfIntegral_eq_cdf, standardNormalCdfIntegral_eq_cdf]

/-- `example1ExactCall` solves the backward Black–Scholes PDE $L U = 0$ for all $S > 0$ and
$t < 1$. -/
theorem blackScholesOperator_example1ExactCall_eq_zero {S t : ℝ}
    (hS : 0 < S) (ht : t < example1Maturity) :
    blackScholesOperator example1Vol example1Rate example1ExactCall S t = 0 :=
  blackScholesOperator_callValue_eq_zero hS (by norm_num [example1Strike])
    (by norm_num [example1Vol]) ht

/-- Terminal payoff condition for Example 4.1 (line 477):
$U_{\mathrm{exact}}(S, 1) = \max(S - 10, 0)$. -/
@[simp]
theorem example1ExactCall_terminal (S : ℝ) :
    example1ExactCall S example1Maturity = max (S - example1Strike) 0 := by
  simp [example1ExactCall_def, posPart_def]

/-- Lower spatial boundary condition for Example 4.1 (line 478):
$U_{\mathrm{exact}}(0, t) = 0$. -/
@[simp]
theorem example1ExactCall_spot_zero (t : ℝ) :
    example1ExactCall 0 t = 0 := by
  have hK : (0 : ℝ) ≤ example1Strike := by norm_num [example1Strike]
  simp [example1ExactCall_def, callValue_spot_zero hK]

/-- On the truncated computational domain $[0, 15] \times [0, 1]$ (`example1TruncBound = 15`),
`example1ExactCall` satisfies `HasOptionBoundaryConditions`. -/
theorem example1ExactCall_hasOptionBoundaryConditions :
    HasOptionBoundaryConditions example1ExactCall (fun S ↦ (S - example1Strike)⁺)
      (fun _ ↦ 0) (fun t ↦ example1ExactCall example1TruncBound t)
      0 example1TruncBound example1Maturity :=
  callValue_hasOptionBoundaryConditions (by norm_num [example1Strike])

/-- Repaired far-field boundary condition for Example 4.1 (line 479): for every $t < 1$,
$\lim_{S \to \infty} (U_{\mathrm{exact}}(S, t) - (S - K \mathrm{e}^{-r(T - t)})) = 0$. -/
theorem tendsto_example1ExactCall_farField {t : ℝ} (ht : t < example1Maturity) :
    Tendsto (fun S ↦ example1ExactCall S t -
        (S - example1Strike * Real.exp (-example1Rate * (example1Maturity - t))))
      atTop (𝓝 0) := by
  have hτ : 0 < example1Maturity - t := sub_pos.mpr ht
  have htend := tendsto_callPrice_sub_spot_atTop (r := example1Rate)
    (σ := example1Vol) (K := example1Strike)
    (by norm_num [example1Vol]) (by norm_num [example1Strike]) hτ
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  rw [example1ExactCall_def, callValue_of_pos hS hτ]
  ring

/-- Domain mapping configuration for Example 4.1 (lines 331, 535): with target strike image
$l = 0.6$, $L = \mathrm{characteristicLength}\;10\;0.6 > 0$ and the strike $S = 10$ maps to
$x(10) = 0.6$. -/
theorem example1_domainMap_strike_alignment :
    let L := characteristicLength example1Strike (3 / 5)
    0 < L ∧ domainMapForward L example1Strike = 3 / 5 :=
  ⟨characteristicLength_pos (by norm_num [example1Strike]) (by norm_num) (by norm_num),
    domainMapForward_characteristicLength
      (by norm_num [example1Strike]) (by norm_num) (by norm_num)⟩

/-- Compiling counterexample to literal Eq. (31) (line 699, cited at line 474)
on `example1ExactCall`: at $(S, t) = (10, 0)$, the literal operator with $+\partial_t U$ is
strictly negative (and hence nonzero). -/
theorem example1_literal_eq_euroex_counterexample :
    literalEuroExOperator example1Vol example1Rate example1ExactCall 10 0 < 0 := by
  rw [literalEuroExOperator_eq_add,
    blackScholesOperator_example1ExactCall_eq_zero (by norm_num) (by norm_num [example1Maturity]),
    zero_add]
  have hspot : (fun τ ↦ example1ExactCall 10 τ) =ᶠ[𝓝 (0 : ℝ)]
      fun τ ↦ callPrice 10 example1Rate example1Vol example1Strike (example1Maturity - τ) := by
    filter_upwards [Iio_mem_nhds (by norm_num [example1Maturity] : (0 : ℝ) < example1Maturity)]
      with τ hτ
    exact callValue_of_pos (by norm_num) (sub_pos.mpr hτ)
  have hderiv_τ := hasDerivAt_callPrice_maturity (s := 10) (r := example1Rate)
    (σ := example1Vol) (K := example1Strike) (τ := example1Maturity - 0)
    (by norm_num) (by norm_num [example1Strike]) (by norm_num [example1Vol])
    (by norm_num [example1Maturity])
  have htime : deriv (fun τ ↦ example1ExactCall 10 τ) 0 =
      -deriv (callPrice 10 example1Rate example1Vol example1Strike) (example1Maturity - 0) := by
    rw [hspot.deriv_eq]
    exact deriv_comp_const_sub
      (callPrice 10 example1Rate example1Vol example1Strike) example1Maturity 0
  rw [htime, hderiv_τ.deriv]
  have hpdf : 0 < gaussianPDFReal 0 1
      (dPlus 10 example1Rate example1Vol example1Strike (example1Maturity - 0)) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hcdf : 0 < cdf (gaussianReal 0 1)
      (dMinus 10 example1Rate example1Vol example1Strike (example1Maturity - 0)) :=
    cdf_gaussianReal_pos 0 one_ne_zero _
  have hexp : 0 < Real.exp (-example1Rate * (example1Maturity - 0)) := Real.exp_pos _
  have h1 : 0 < 10 * gaussianPDFReal 0 1
      (dPlus 10 example1Rate example1Vol example1Strike (example1Maturity - 0)) *
      example1Vol / (2 * √(example1Maturity - 0)) := by
    have hvol : (0 : ℝ) < example1Vol := by norm_num [example1Vol]
    have hmat : (0 : ℝ) < example1Maturity - 0 := by norm_num [example1Maturity]
    positivity
  have h2 : 0 < example1Rate * example1Strike *
      Real.exp (-example1Rate * (example1Maturity - 0)) *
      cdf (gaussianReal 0 1)
        (dMinus 10 example1Rate example1Vol example1Strike (example1Maturity - 0)) := by
    have hr : (0 : ℝ) < example1Rate := by norm_num [example1Rate]
    have hK : (0 : ℝ) < example1Strike := by norm_num [example1Strike]
    positivity
  linarith

/-- Compiling counterexample to literal Eq. (25) (line 479) on `example1ExactCall`: at $t = 0$,
$U_{\mathrm{exact}}(S, 0) - (S - K \mathrm{e}^{-r \cdot 0})$ converges to
$10 (1 - \mathrm{e}^{-1/20}) > 0$ rather than $0$ as $S \to \infty$. -/
theorem example1_literal_farField_counterexample :
    ¬ Tendsto (fun S ↦ example1ExactCall S 0 -
        (S - example1Strike * Real.exp (-example1Rate * 0)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun S ↦ example1ExactCall S 0 -
      (S - example1Strike * Real.exp (-example1Rate * 0)))
      atTop (𝓝 (example1Strike * (1 - Real.exp (-example1Rate)))) := by
    have hrep := tendsto_example1ExactCall_farField
      (by norm_num [example1Maturity] : (0 : ℝ) < example1Maturity)
    have hcongr : (fun S ↦ example1ExactCall S 0 -
        (S - example1Strike * Real.exp (-example1Rate * 0))) =
        fun S ↦ (example1ExactCall S 0 -
          (S - example1Strike * Real.exp (-example1Rate * (example1Maturity - 0)))) +
          example1Strike * (1 - Real.exp (-example1Rate)) := by
      ext S
      simp only [example1Maturity, sub_zero, mul_one, mul_zero, Real.exp_zero]
      ring
    rw [hcongr]
    simpa using hrep.add tendsto_const_nhds
  intro hzero
  have heq := tendsto_nhds_unique hlim hzero
  have hexp : Real.exp (-example1Rate) < 1 := Real.exp_lt_one_iff.mpr (by norm_num [example1Rate])
  have hpos : 0 < example1Strike * (1 - Real.exp (-example1Rate)) := by
    have hK : (0 : ℝ) < example1Strike := by norm_num [example1Strike]
    nlinarith
  linarith

end Example1Call

/-! ### Example 4.2: Time-Fractional Model -/

section Example2Fractional

/-- Interest rate $r = 0.05$ for Example 4.2 (line 598). -/
noncomputable def example2Rate : ℝ := 1 / 20
/-- Volatility $\sigma = 0.25$ for Example 4.2 (line 598). -/
noncomputable def example2Vol : ℝ := 1 / 4
/-- Diffusion coefficient $a = \frac{1}{2}\sigma^2$ for Example 4.2 (line 598). -/
noncomputable def example2CoeffA : ℝ := (1 / 2 : ℝ) * example2Vol ^ 2
/-- Drift coefficient $b = r - a$ for Example 4.2 (line 598). -/
noncomputable def example2CoeffB : ℝ := example2Rate - example2CoeffA
/-- Discounting coefficient $c = r$ for Example 4.2 (line 598). -/
noncomputable def example2CoeffC : ℝ := example2Rate

/-- Source function $f(S, t)$ in Example 4.2 (Eq. 29):
$f(S, t) = \left(\frac{2 t^{2 - \alpha}}{\Gamma(3 - \alpha)} +
\frac{2 t^{1 - \alpha}}{\Gamma(2 - \alpha)}\right) S^2 (1 - S) -
(t + 1)^2 [a(2 - 6S) + b(2S - 3S^2) - c S^2(1 - S)]$. -/
noncomputable def example2Source (α S t : ℝ) : ℝ :=
  (2 * t ^ (2 - α) / Real.Gamma (3 - α) + 2 * t ^ (1 - α) / Real.Gamma (2 - α)) *
      S ^ 2 * (1 - S) -
    (t + 1) ^ 2 *
      (example2CoeffA * (2 - 6 * S) + example2CoeffB * (2 * S - 3 * S ^ 2) -
        example2CoeffC * S ^ 2 * (1 - S))

/-- Exact solution $U_{\mathrm{exact}}(S, t) = (t + 1)^2 S^2 (1 - S)$ in Example 4.2 (Eq. 30). -/
def example2Exact (S t : ℝ) : ℝ :=
  (t + 1) ^ 2 * S ^ 2 * (1 - S)

/-- Definitional unfolding of `example2Exact`. -/
theorem example2Exact_def (S t : ℝ) :
    example2Exact S t = (t + 1) ^ 2 * S ^ 2 * (1 - S) := rfl

/-- Exact Caputo fractional time derivative of `example2Exact` for any $\alpha < 1$ and $t > 0$:
${}^C D_{0^+}^\alpha U_{\mathrm{exact}}(S, t) =
\left(\frac{2 t^{2 - \alpha}}{\Gamma(3 - \alpha)} +
\frac{2 t^{1 - \alpha}}{\Gamma(2 - \alpha)}\right) S^2 (1 - S)$. -/
theorem caputoDeriv_example2Exact {α : ℝ} (hα1 : α < 1)
    (S : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun τ ↦ example2Exact S τ) t =
      (2 * t ^ (2 - α) / Real.Gamma (3 - α) + 2 * t ^ (1 - α) / Real.Gamma (2 - α)) *
        S ^ 2 * (1 - S) := by
  rw [caputoDeriv_def]
  have hderiv : deriv (fun τ ↦ example2Exact S τ) =
      (2 * S ^ 2 * (1 - S)) • ((fun τ : ℝ ↦ (τ - 0) ^ (1 : ℝ)) + fun _ : ℝ ↦ (1 : ℝ)) := by
    ext τ
    have hd : HasDerivAt (fun τ' ↦ example2Exact S τ') (2 * (τ + 1) * S ^ 2 * (1 - S)) τ := by
      have h1 : HasDerivAt (fun τ' : ℝ ↦ (τ' + 1) ^ 2) (2 * (τ + 1) ^ 1 * 1) τ :=
        ((hasDerivAt_id τ).add_const 1).pow 2
      simpa [example2Exact_def, mul_assoc] using (h1.mul_const (S ^ 2)).mul_const (1 - S)
    rw [hd.deriv]
    simp [smul_eq_mul]
    ring
  have hint1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun τ : ℝ ↦ (τ - 0) ^ (1 : ℝ)) t :=
    ContinuousOn.riemannLiouvilleIntegrable (by linarith) (by fun_prop)
  have hint2 : RiemannLiouvilleIntegrable (1 - α) 0 (fun _ : ℝ ↦ (1 : ℝ)) t :=
    ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const
  rw [hderiv, riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_add hint1 hint2,
    riemannLiouvilleIntegral_sub_rpow (by linarith) (by norm_num) ht,
    riemannLiouvilleIntegral_const (by linarith) ht.le (1 : ℝ)]
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [show (1 + 1 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one]
  rw [show (1 - α) + 1 + 1 = 3 - α by ring, show (1 - α) + 1 = 2 - α by ring, hG2, sub_zero,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `example2Exact` solves the repaired time-fractional Black–Scholes equation
$L_\alpha U_{\mathrm{exact}}(S, t) = 0$ for all $\alpha < 1$, $S \in \mathbb{R}$,
and $t > 0$. -/
theorem fractionalBlackScholesOperator_example2Exact_eq_zero {α : ℝ}
    (hα1 : α < 1) (S : ℝ) {t : ℝ} (ht : 0 < t) :
    fractionalBlackScholesOperator α
      (fun _ _ ↦ example2CoeffA) (fun _ _ ↦ example2CoeffB) (fun _ _ ↦ -example2CoeffC)
      (example2Source α) example2Exact S t = 0 := by
  have hd1 : ∀ x, HasDerivAt (fun y ↦ example2Exact y t)
      ((t + 1) ^ 2 * (2 * x - 3 * x ^ 2)) x := fun x ↦ by
    have hpoly : (fun y ↦ example2Exact y t) = fun y ↦ (t + 1) ^ 2 * (y ^ 2 - y ^ 3) := by
      ext y; simp [example2Exact_def]; ring
    rw [hpoly]
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 - y ^ 3) (2 * x ^ 1 - 3 * x ^ 2) x :=
      (hasDerivAt_pow 2 x).sub (hasDerivAt_pow 3 x)
    convert hp.const_mul ((t + 1) ^ 2) using 1
    ring
  have hd2 : HasDerivAt (deriv fun y ↦ example2Exact y t) ((t + 1) ^ 2 * (2 - 6 * S)) S := by
    have hev : deriv (fun y ↦ example2Exact y t) = fun x ↦ (t + 1) ^ 2 * (2 * x - 3 * x ^ 2) :=
      funext fun x ↦ (hd1 x).deriv
    rw [hev]
    have hp : HasDerivAt (fun x : ℝ ↦ 2 * x - 3 * x ^ 2) (2 * 1 - 3 * (2 * S ^ 1)) S :=
      ((hasDerivAt_id S).const_mul 2).sub ((hasDerivAt_pow 2 S).const_mul 3)
    convert hp.const_mul ((t + 1) ^ 2) using 1
    ring
  rw [fractionalBlackScholesOperator_def, caputoDeriv_example2Exact hα1 S ht,
    (hd1 S).deriv, hd2.deriv, example2Source, example2Exact_def]
  ring

/-- Repaired left spatial boundary condition for Example 4.2: $U_{\mathrm{exact}}(0, t) = 0$. -/
@[simp]
theorem example2Exact_zero_spot (t : ℝ) : example2Exact 0 t = 0 := by
  simp [example2Exact_def]

/-- Right spatial boundary condition for Example 4.2 (line 593): $U_{\mathrm{exact}}(1, t) = 0$. -/
@[simp]
theorem example2Exact_one_spot (t : ℝ) : example2Exact 1 t = 0 := by
  simp [example2Exact_def]

/-- Repaired initial condition for Example 4.2: $U_{\mathrm{exact}}(S, 0) = S^2(1 - S)$. -/
@[simp]
theorem example2Exact_initial (S : ℝ) : example2Exact S 0 = S ^ 2 * (1 - S) := by
  simp [example2Exact_def]

/-- Compiling counterexample to literal Eq. (27) in Example 4.2: at $(S, t) = (1/2, 1)$ with
$\alpha = 1/2$, the misprinted right-hand side with time derivatives
$a \partial_{tt} U + b \partial_t U - c U + f(S, t)$ fails both to vanish and to equal
${}^C D_{0^+}^\alpha U_{\mathrm{exact}}(S, t)$. -/
theorem example2_literal_pde_counterexample :
    let rhs := example2CoeffA * deriv (deriv (example2Exact (1 / 2))) 1 +
      example2CoeffB * deriv (example2Exact (1 / 2)) 1 -
      example2CoeffC * example2Exact (1 / 2) 1 +
      example2Source (1 / 2) (1 / 2) 1
    rhs ≠ 0 ∧ caputoDeriv (1 / 2) 0 (example2Exact (1 / 2)) 1 ≠ rhs := by
  intro rhs
  have h1 : ∀ τ, HasDerivAt (example2Exact (1 / 2)) (2 * (τ + 1) * (1 / 2) ^ 2 * (1 - 1 / 2)) τ :=
    fun τ ↦ by
      have h := (((hasDerivAt_id τ).add_const 1).pow 2).mul_const ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2))
      convert h using 1
      · ext τ'; simp [example2Exact_def]; ring
      · simp; ring
  have h2 : HasDerivAt (deriv (example2Exact (1 / 2))) (1 / 4) 1 := by
    have hev : deriv (example2Exact (1 / 2)) = fun τ ↦ (1 / 4 : ℝ) * (τ + 1) := by
      ext τ; rw [(h1 τ).deriv]; ring
    rw [hev]
    simpa using ((hasDerivAt_id (1 : ℝ)).add_const 1).const_mul (1 / 4 : ℝ)
  have hcap := caputoDeriv_example2Exact (α := 1 / 2) (by norm_num) (1 / 2)
    (t := 1) (by norm_num)
  have hcap_pos : 0 < caputoDeriv (1 / 2) 0 (example2Exact (1 / 2)) 1 := by
    rw [hcap]
    have hG1 : 0 < Real.Gamma (3 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : 0 < Real.Gamma (2 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hrhs_gt : caputoDeriv (1 / 2) 0 (example2Exact (1 / 2)) 1 < rhs := by
    have hdiff : rhs - caputoDeriv (1 / 2) 0 (example2Exact (1 / 2)) 1 = 79 / 640 := by
      dsimp only [rhs]
      rw [h2.deriv, (h1 1).deriv, hcap, example2Source, example2Exact_def,
        example2CoeffB, example2CoeffC, example2CoeffA, example2Rate, example2Vol]
      ring
    linarith
  exact ⟨by linarith, ne_of_lt hrhs_gt⟩

/-- Compiling counterexample to literal Eq. (28) (line 592) in Example 4.2:
$U_{\mathrm{exact}}(0, 1) = 0 \neq 1$. -/
theorem example2_literal_leftBC_counterexample :
    example2Exact 0 1 ≠ (1 : ℝ) := by
  simp

/-- Compiling counterexample to literal Eq. (28) (line 594) in Example 4.2:
$U_{\mathrm{exact}}(1/2, 0) = 1/8 \neq -1/8 = (1/2)^2(1/2 - 1)$. -/
theorem example2_literal_initial_counterexample :
    example2Exact (1 / 2) 0 ≠ (1 / 2 : ℝ) ^ 2 * (1 / 2 - 1) := by
  norm_num [example2Exact_def]

end Example2Fractional

/-! ### Example 4.3: European Put Option -/

section Example3Put

/-- Interest rate $r = 0.05$ for Example 4.3 (line 695). -/
noncomputable def example3Rate : ℝ := 1 / 20
/-- Volatility $\sigma = 0.2$ for Example 4.3 (line 695). -/
noncomputable def example3Vol : ℝ := 1 / 5
/-- Strike price $K = 10$ for Example 4.3 (line 695). -/
def example3Strike : ℝ := 10
/-- Maturity $T = 1$ for Example 4.3 (line 710). -/
def example3Maturity : ℝ := 1
/-- Truncated upper bound $b = 15$ for Example 4.3 (line 742). -/
def example3TruncBound : ℝ := 15

/-- Exact European put solution for Example 4.3 (Eq. 33):
$U_{\mathrm{exact}}(S, t) = \mathrm{putValue}\;S\;0.05\;0.2\;10\;(1 - t)$. -/
noncomputable def example3ExactPut (S t : ℝ) : ℝ :=
  putValue S example3Rate example3Vol example3Strike (example3Maturity - t)

/-- Definitional unfolding of `example3ExactPut`. -/
theorem example3ExactPut_def (S t : ℝ) :
    example3ExactPut S t =
      putValue S example3Rate example3Vol example3Strike (example3Maturity - t) := rfl

/-- Explicit analytical Black–Scholes put formula in Eq. (33) for $S > 0$ and $t < 1$:
$U_{\mathrm{exact}}(S, t) = -S N(-d_1) + K \mathrm{e}^{-r(T - t)} N(-d_2)$. -/
theorem example3ExactPut_eq_formula {S t : ℝ} (hS : 0 < S) (ht : t < example3Maturity) :
    example3ExactPut S t =
      -S * standardNormalCdfIntegral
          (-dPlus S example3Rate example3Vol example3Strike (example3Maturity - t)) +
        example3Strike * Real.exp (-example3Rate * (example3Maturity - t)) *
          standardNormalCdfIntegral
            (-dMinus S example3Rate example3Vol example3Strike (example3Maturity - t)) := by
  rw [example3ExactPut_def, putValue_of_pos hS (sub_pos.mpr ht), putPrice_def,
    standardNormalCdfIntegral_eq_cdf, standardNormalCdfIntegral_eq_cdf]
  ring

/-- `example3ExactPut` solves the backward Black–Scholes PDE $L U = 0$ for all $S > 0$ and
$t < 1$. -/
theorem blackScholesOperator_example3ExactPut_eq_zero {S t : ℝ}
    (hS : 0 < S) (ht : t < example3Maturity) :
    blackScholesOperator example3Vol example3Rate example3ExactPut S t = 0 :=
  blackScholesOperator_putValue_eq_zero hS (by norm_num [example3Strike])
    (by norm_num [example3Vol]) ht

/-- Terminal payoff condition for Example 4.3 (line 704):
$U_{\mathrm{exact}}(S, 1) = \max(10 - S, 0)$. -/
@[simp]
theorem example3ExactPut_terminal (S : ℝ) :
    example3ExactPut S example3Maturity = max (example3Strike - S) 0 := by
  simp [example3ExactPut_def, posPart_def]

/-- Lower spatial boundary condition for Example 4.3 (line 705):
$U_{\mathrm{exact}}(0, t) = 10 \mathrm{e}^{-0.05(1 - t)}$. -/
@[simp]
theorem example3ExactPut_spot_zero (t : ℝ) :
    example3ExactPut 0 t =
      example3Strike * Real.exp (-example3Rate * (example3Maturity - t)) := by
  have hK : (0 : ℝ) ≤ example3Strike := by norm_num [example3Strike]
  simp [example3ExactPut_def, putValue_spot_zero hK]

/-- On the truncated computational domain $[0, 15] \times [0, 1]$ (`example3TruncBound = 15`),
`example3ExactPut` satisfies `HasOptionBoundaryConditions`. -/
theorem example3ExactPut_hasOptionBoundaryConditions :
    HasOptionBoundaryConditions example3ExactPut (fun S ↦ (example3Strike - S)⁺)
      (fun t ↦ example3Strike * Real.exp (-example3Rate * (example3Maturity - t)))
      (fun t ↦ example3ExactPut example3TruncBound t)
      0 example3TruncBound example3Maturity :=
  putValue_hasOptionBoundaryConditions (by norm_num [example3Strike])

/-- Far-field boundary condition for Example 4.3 (line 706):
for every $t < 1$, $\lim_{S \to \infty} U_{\mathrm{exact}}(S, t) = 0$. -/
theorem tendsto_example3ExactPut_farField {t : ℝ} (ht : t < example3Maturity) :
    Tendsto (fun S ↦ example3ExactPut S t) atTop (𝓝 0) := by
  have hτ : 0 < example3Maturity - t := sub_pos.mpr ht
  refine (tendsto_putPrice_spot_atTop (r := example3Rate)
    (σ := example3Vol) (K := example3Strike)
    (by norm_num [example3Vol]) (by norm_num [example3Strike]) hτ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  exact (putValue_of_pos hS hτ).symm

/-- Put–call parity linking Example 4.1 (`example1ExactCall`) and Example 4.3 (`example3ExactPut`):
$C(S, t) - P(S, t) = S - K \mathrm{e}^{-r(T - t)}$ for all $(S, t) \in \mathbb{R}^2$. -/
theorem example1_example3_putCallParity (S t : ℝ) :
    example1ExactCall S t - example3ExactPut S t =
      S - example3Strike * Real.exp (-example3Rate * (example3Maturity - t)) :=
  callValue_sub_putValue S example1Rate example1Vol example1Strike (example1Maturity - t)

/-- Compiling counterexample to literal Eq. (31) (line 699) on `example3ExactPut`:
at $(S, t) = (10, 0)$, the literal operator with $+\partial_t U$ is strictly negative (and hence
nonzero). -/
theorem example3_literal_eq_euroex_counterexample :
    literalEuroExOperator example3Vol example3Rate example3ExactPut 10 0 < 0 := by
  rw [literalEuroExOperator_eq_add,
    blackScholesOperator_example3ExactPut_eq_zero (by norm_num) (by norm_num [example3Maturity]),
    zero_add]
  have hspot : (fun τ ↦ example3ExactPut 10 τ) =ᶠ[𝓝 (0 : ℝ)]
      fun τ ↦ putPrice 10 example3Rate example3Vol example3Strike (example3Maturity - τ) := by
    filter_upwards [Iio_mem_nhds (by norm_num [example3Maturity] : (0 : ℝ) < example3Maturity)]
      with τ hτ
    exact putValue_of_pos (by norm_num) (sub_pos.mpr hτ)
  have hderiv_τ := hasDerivAt_putPrice_maturity (s := 10) (r := example3Rate)
    (σ := example3Vol) (K := example3Strike) (τ := example3Maturity - 0)
    (by norm_num) (by norm_num [example3Strike]) (by norm_num [example3Vol])
    (by norm_num [example3Maturity])
  have htime : deriv (fun τ ↦ example3ExactPut 10 τ) 0 =
      -deriv (putPrice 10 example3Rate example3Vol example3Strike) (example3Maturity - 0) := by
    rw [hspot.deriv_eq]
    exact deriv_comp_const_sub
      (putPrice 10 example3Rate example3Vol example3Strike) example3Maturity 0
  rw [htime, hderiv_τ.deriv]
  have hd1 : dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0) = 7 / 20 := by
    rw [dPlus_def, example3Rate, example3Vol, example3Strike, example3Maturity]
    norm_num
  have hd2 : dMinus 10 example3Rate example3Vol example3Strike (example3Maturity - 0) = 3 / 20 := by
    rw [dMinus_def, hd1, example3Vol, example3Maturity]
    norm_num
  have hpi : √(2 * Real.pi) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hinv : (1 / 3 : ℝ) < (√(2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hpi
  have hexp_ge : (751 / 800 : ℝ) ≤ Real.exp (-(7 / 20 : ℝ) ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (-(7 / 20 : ℝ) ^ 2 / 2)]
  have hpdf_gt : (751 / 2400 : ℝ) <
      gaussianPDFReal 0 1
        (dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) := by
    rw [hd1]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    nlinarith
  have h1 : (751 / 2400 : ℝ) < 10 * gaussianPDFReal 0 1
      (dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) *
      example3Vol / (2 * √(example3Maturity - 0)) := by
    have hcoeff : (10 : ℝ) * example3Vol / (2 * √(example3Maturity - 0)) = 1 := by
      rw [example3Vol, example3Maturity]
      norm_num
    have heq : 10 * gaussianPDFReal 0 1
        (dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) *
        example3Vol / (2 * √(example3Maturity - 0)) =
        gaussianPDFReal 0 1
          (dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) := by
      calc 10 * gaussianPDFReal 0 1
              (dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) *
              example3Vol / (2 * √(example3Maturity - 0))
          = (10 * example3Vol / (2 * √(example3Maturity - 0))) *
              gaussianPDFReal 0 1
                (dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) := by ring
        _ = gaussianPDFReal 0 1
              (dPlus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) := by
            rw [hcoeff, one_mul]
    linarith
  have hcdf_le : cdf (gaussianReal 0 1)
      (-dMinus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) ≤ 1 / 2 := by
    rw [hd2]
    exact ((cdf (gaussianReal 0 1)).mono (by norm_num)).trans
      (cdf_gaussianReal_self 0 one_ne_zero).le
  have hexp_lt : Real.exp (-example3Rate * (example3Maturity - 0)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num [example3Rate, example3Maturity])
  have h2 : example3Rate * example3Strike *
      Real.exp (-example3Rate * (example3Maturity - 0)) *
      cdf (gaussianReal 0 1)
        (-dMinus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) < 1 / 4 := by
    have hrK : example3Rate * example3Strike = 1 / 2 := by
      norm_num [example3Rate, example3Strike]
    have hexp_pos : 0 < Real.exp (-example3Rate * (example3Maturity - 0)) := Real.exp_pos _
    have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1)
        (-dMinus 10 example3Rate example3Vol example3Strike (example3Maturity - 0)) :=
      (cdf_gaussianReal_pos 0 one_ne_zero _).le
    have hprod1 : example3Rate * example3Strike *
        Real.exp (-example3Rate * (example3Maturity - 0)) < 1 / 2 := by
      rw [hrK]
      linarith
    have hprod1_pos : 0 < example3Rate * example3Strike *
        Real.exp (-example3Rate * (example3Maturity - 0)) := by
      rw [hrK]
      positivity
    nlinarith
  linarith

/-- Compiling counterexample to literal Eq. (32) (line 705) in Example 4.3: at $t = 0$,
$U_{\mathrm{exact}}(0, 0) = 10 \mathrm{e}^{-1/20} \neq 10 = K \mathrm{e}^{-r \cdot 0}$. -/
theorem example3_literal_spotZero_counterexample :
    example3ExactPut 0 0 ≠ example3Strike * Real.exp (-example3Rate * 0) := by
  rw [example3ExactPut_spot_zero]
  have hexp : Real.exp (-example3Rate * (example3Maturity - 0)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num [example3Rate, example3Maturity])
  have hK : (0 : ℝ) < example3Strike := by norm_num [example3Strike]
  simp only [mul_zero, Real.exp_zero, mul_one]
  nlinarith

end Example3Put

end Papers.arxiv_2105_11240
