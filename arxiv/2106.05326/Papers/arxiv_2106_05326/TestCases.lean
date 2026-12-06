module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Germano, Carolyn E Phelan, Daniele
   Marazzina, Gianluca Fusai, "Solution of Wiener-Hopf and Fredholm integral equations by fast
   Hilbert and Fourier transforms", arXiv:2106.05326, https://arxiv.org/abs/2106.05326. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05326.FourierHilbert
public import Papers.arxiv_2106_05326.FredholmIterative
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytical Test Cases for Finite-Interval Fredholm Convolution Equations

This module formalizes Section 5 (`sec:8_Test`) of Guido Germano, Carolyn E. Phelan,
Daniele Marazzina, and Gianluca Fusai, *"Solution of Wiener-Hopf and Fredholm integral
equations by fast Hilbert and Fourier transforms"* (`arXiv:2106.05326`), under standard
Lean axioms.

## Main declarations
- `gaussianKernel`, `gaussianForcing`, `gaussianTest_integral`, `gaussianTest_solves_fredholm`,
  `fourierFwd_gaussianKernel`: Gaussian kernel and forcing function, evaluation of the finite-range
  convolution integral via the standard normal cumulative distribution function `Φ`, verification
  of the Fredholm equation with `λ = 1`, and forward Fourier transform.
- `cauchyKernel`, `cauchyForcing`, `cauchyForcingZero`, `cauchy_partial_fraction`,
  `cauchyTest_integral`, `cauchyTest_integral_zero`, `cauchyTest_solves_fredholm`,
  `cauchyTest_solves_fredholm_at_zero`: Cauchy kernel and forcing function, partial-fraction
  decomposition, closed-form integral evaluation via logarithm and arctangent primitives,
  removable-singularity value at `x = 0`, and verification of the Fredholm equation.
- `laplaceKernel`, `laplaceForcing`, `laplaceTest_integral`, `laplaceTest_solves_fredholm`,
  `fourierFwd_laplaceKernel`, `fourierFwd_laplaceKernel_zero`,
  `fourierFwd_laplaceKernel_re_pos`, `fourierFwd_laplaceKernel_re_lt_one`: Laplace (bilateral
  exponential) kernel and forcing function for `0 < a ≤ b`, piecewise-exponential convolution
  integral, Fredholm verification, and rational forward Fourier transform `1 / (1 + ξ²)`.

## Source correspondence
- Section 5.1 (`sec:8_Test_Gauss`): Eqs. `(5.1)`--`(5.3)` (`gaussianKernel`, `gaussianForcing`,
  `gaussianTest_integral`, `gaussianTest_solves_fredholm`, `fourierFwd_gaussianKernel`).
- Section 5.2 (`sec:8_Test_Cauch`): Eqs. `(5.4)`--`(5.8)` (`cauchyKernel`, `cauchyForcing`,
  `cauchyForcingZero`, `cauchy_partial_fraction`, `cauchyTest_integral`,
  `cauchyTest_solves_fredholm`, `cauchyTest_solves_fredholm_at_zero`).
- Section 5.3 (`sec:8_Test_Exp`): Eqs. `(5.9)`--`(5.10)` (`laplaceKernel`, `laplaceForcing`,
  `laplaceTest_integral`, `laplaceTest_solves_fredholm`, `fourierFwd_laplaceKernel`).

## Formalization Notes
No mathematical errata in Section 5. In Eq. `(5.8)` (`cauchyForcing`), the factor `1 / x` exhibits
a removable singularity at `x = 0` whose continuous limit is `cauchyForcingZero`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped FourierTransform Topology NNReal

namespace Papers.arxiv_2106_05326

/-! ### Section 5.1: Gaussian Test Case -/

/-- Normalized Gaussian kernel and solution `f(x) = k(x) = (1 / √π) exp(-x²)`
(`sec:8_Test_Gauss`). -/
noncomputable def gaussianKernel (x : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)

/-- Definitional unfolding lemma for `gaussianKernel`. -/
theorem gaussianKernel_def (x : ℝ) :
    gaussianKernel x = (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := rfl

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply (x : ℝ) :
    gaussianKernel x = (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := rfl

/-- Right-hand side `g(x)` for the Gaussian Fredholm test case (`eq:5.3`), expressed via the
standard normal cumulative distribution function `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
noncomputable def gaussianForcing (a b x : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) -
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
      (cdf (gaussianReal 0 1) (2 * b - x) - cdf (gaussianReal 0 1) (2 * a - x))

/-- Definitional unfolding lemma for `gaussianForcing`. -/
theorem gaussianForcing_def (a b x : ℝ) :
    gaussianForcing a b x =
      (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) -
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
          (cdf (gaussianReal 0 1) (2 * b - x) - cdf (gaussianReal 0 1) (2 * a - x)) := rfl

/-- Pointwise evaluation of `gaussianForcing`. -/
@[simp, grind =]
theorem gaussianForcing_apply (a b x : ℝ) :
    gaussianForcing a b x =
      (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) -
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
          (cdf (gaussianReal 0 1) (2 * b - x) - cdf (gaussianReal 0 1) (2 * a - x)) := rfl

/-- Increment of the standard normal cumulative distribution function `Φ(u) - Φ(v)` as an
interval integral of the standard normal density for `v ≤ u`. -/
private lemma cdf_standardNormal_sub {v u : ℝ} (hvu : v ≤ u) :
    cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v =
      ∫ t in v..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  let μ : Measure ℝ := gaussianReal 0 1
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have h_sub : Iic v ⊆ Iic u := Iic_subset_Iic.mpr hvu
  have h_diff : Iic u \ Iic v = Ioc v u := by
    ext z; simp
  have h_mono : cdf μ v ≤ cdf μ u := by
    rw [← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg μ u), ofReal_cdf μ v, ofReal_cdf μ u]
    exact measure_mono h_sub
  have h_meas : μ (Ioc v u) = μ (Iic u) - μ (Iic v) := by
    rw [← h_diff, measure_sdiff h_sub nullMeasurableSet_Iic (measure_ne_top μ _)]
  have h_ofReal :
      ENNReal.ofReal (cdf μ u - cdf μ v) =
        ENNReal.ofReal (∫ t in Ioc v u, gaussianPDFReal 0 1 t) := by
    rw [ENNReal.ofReal_sub _ (cdf_nonneg μ v), ofReal_cdf μ u, ofReal_cdf μ v, ← h_meas,
      gaussianReal_apply_eq_integral 0 h1 (Ioc v u)]
  have h_nonneg : 0 ≤ ∫ t in Ioc v u, gaussianPDFReal 0 1 t :=
    integral_nonneg fun t ↦ gaussianPDFReal_nonneg 0 1 t
  have h_eq := (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr h_mono) h_nonneg).mp h_ofReal
  rw [h_eq, ← intervalIntegral.integral_of_le hvu]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [gaussianPDFReal_def]

/-- Exact evaluation of the Gaussian convolution integral on `[a, b]` (`sec:8_Test_Gauss`). -/
theorem gaussianTest_integral {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    ∫ y in a..b, gaussianKernel (x - y) * gaussianKernel y =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
        (cdf (gaussianReal 0 1) (2 * b - x) - cdf (gaussianReal 0 1) (2 * a - x)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h_integrand :
      (fun y : ℝ ↦ gaussianKernel (x - y) * gaussianKernel y) =
        fun y : ℝ ↦ ((1 / Real.pi) * Real.exp (-x ^ 2 / 2)) * Real.exp (-(2 * y - x) ^ 2 / 2) := by
    ext y
    simp only [gaussianKernel_apply]
    have hsqrt : (1 / Real.sqrt Real.pi) * (1 / Real.sqrt Real.pi) = 1 / Real.pi := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hpi.le]
    have hexp :
        Real.exp (-(x - y) ^ 2) * Real.exp (-y ^ 2) =
          Real.exp (-x ^ 2 / 2) * Real.exp (-(2 * y - x) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc
      (1 / Real.sqrt Real.pi) * Real.exp (-(x - y) ^ 2) *
          ((1 / Real.sqrt Real.pi) * Real.exp (-y ^ 2))
        = ((1 / Real.sqrt Real.pi) * (1 / Real.sqrt Real.pi)) *
            (Real.exp (-(x - y) ^ 2) * Real.exp (-y ^ 2)) := by ring
      _ = ((1 / Real.pi) * Real.exp (-x ^ 2 / 2)) * Real.exp (-(2 * y - x) ^ 2 / 2) := by
            rw [hsqrt, hexp]; ring
  rw [h_integrand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun t ↦ Real.exp (-t ^ 2 / 2)) two_ne_zero x,
    smul_eq_mul, cdf_standardNormal_sub (by linarith : 2 * a - x ≤ 2 * b - x)]
  symm
  rw [intervalIntegral.integral_const_mul]
  have hconst :
      (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi))⁻¹ =
        (1 / Real.pi) * (2 : ℝ)⁻¹ := by
    rw [one_div, one_div, ← mul_inv, ← mul_inv, Real.mul_self_sqrt h2pi.le, mul_comm Real.pi 2]
  calc
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t in 2 * a - x..2 * b - x, Real.exp (-t ^ 2 / 2))
      = ((1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi))⁻¹) *
          Real.exp (-x ^ 2 / 2) *
          ∫ t in 2 * a - x..2 * b - x, Real.exp (-t ^ 2 / 2) := by ring
    _ = ((1 / Real.pi) * (2 : ℝ)⁻¹) * Real.exp (-x ^ 2 / 2) *
          ∫ t in 2 * a - x..2 * b - x, Real.exp (-t ^ 2 / 2) := by rw [hconst]
    _ = (1 / Real.pi) * Real.exp (-x ^ 2 / 2) *
          ((2 : ℝ)⁻¹ * ∫ t in 2 * a - x..2 * b - x, Real.exp (-t ^ 2 / 2)) := by ring

/-- Verification that `f = gaussianKernel` solves the Fredholm convolution equation on `[a, b]`
with `λ = 1`, kernel `k = gaussianKernel`, and right-hand side `g = gaussianForcing a b`. -/
theorem gaussianTest_solves_fredholm {a b : ℝ} (hab : a ≤ b) :
    IsFredholmConvEq 1 (fun x ↦ (gaussianKernel x : ℂ)) (fun x ↦ (gaussianForcing a b x : ℂ))
      a b (fun x ↦ (gaussianKernel x : ℂ)) := by
  intro x _
  have hcast :
      (∫ y in a..b, (gaussianKernel (x - y) : ℂ) * (gaussianKernel y : ℂ)) =
        ((∫ y in a..b, gaussianKernel (x - y) * gaussianKernel y : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact intervalIntegral.integral_ofReal
  rw [one_mul, hcast, gaussianTest_integral hab x]
  dsimp only
  norm_cast

/-- Forward Fourier transform of the normalized Gaussian kernel:
`𝓕[(1 / √π) exp(-x²)](ξ) = exp(-ξ² / 4)`. -/
theorem fourierFwd_gaussianKernel (ξ : ℝ) :
    fourierFwd (fun x ↦ (gaussianKernel x : ℂ)) ξ = Complex.exp (-(ξ : ℂ) ^ 2 / 4) := by
  rw [fourierFwd_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
  have h_eq :
      (fun x : ℝ ↦ (gaussianKernel x : ℂ) * Complex.exp (Complex.I * ξ * x)) =
        fun x : ℝ ↦
          (1 / (Real.sqrt Real.pi : ℂ)) *
            (Complex.exp (Complex.I * ξ * x) * Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2)) := by
    ext x
    simp only [gaussianKernel_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, neg_one_mul]
    ring
  rw [h_eq, integral_const_mul, fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re) ξ]
  have hcpow : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi_pos.le]
    norm_num
  rw [hcpow, mul_one, ← mul_assoc, one_div_mul_cancel hsqrt_ne, one_mul]

/-! ### Section 5.2: Cauchy Test Case -/

/-- Normalized Cauchy kernel and solution `f(x) = k(x) = 1 / (π (x² + 1))` (`sec:8_Test_Cauch`). -/
noncomputable def cauchyKernel (x : ℝ) : ℝ :=
  1 / (Real.pi * (x ^ 2 + 1))

/-- Definitional unfolding lemma for `cauchyKernel`. -/
theorem cauchyKernel_def (x : ℝ) :
    cauchyKernel x = 1 / (Real.pi * (x ^ 2 + 1)) := rfl

/-- Pointwise evaluation of `cauchyKernel`. -/
@[simp, grind =]
theorem cauchyKernel_apply (x : ℝ) :
    cauchyKernel x = 1 / (Real.pi * (x ^ 2 + 1)) := rfl

/-- Right-hand side `g(x)` for the Cauchy Fredholm test case (`eq:cauchg`), for `x ≠ 0`. -/
noncomputable def cauchyForcing (a b x : ℝ) : ℝ :=
  1 / (Real.pi * (x ^ 2 + 1)) -
    (1 / (Real.pi ^ 2 * x * (x ^ 2 + 4))) *
      (Real.log (((b ^ 2 + 1) * ((a - x) ^ 2 + 1)) / ((a ^ 2 + 1) * ((b - x) ^ 2 + 1))) +
        x * (Real.arctan b - Real.arctan a + Real.arctan (b - x) - Real.arctan (a - x)))

/-- Definitional unfolding lemma for `cauchyForcing`. -/
theorem cauchyForcing_def (a b x : ℝ) :
    cauchyForcing a b x =
      1 / (Real.pi * (x ^ 2 + 1)) -
        (1 / (Real.pi ^ 2 * x * (x ^ 2 + 4))) *
          (Real.log (((b ^ 2 + 1) * ((a - x) ^ 2 + 1)) / ((a ^ 2 + 1) * ((b - x) ^ 2 + 1))) +
            x * (Real.arctan b - Real.arctan a + Real.arctan (b - x) - Real.arctan (a - x))) := rfl

/-- Pointwise evaluation of `cauchyForcing`. -/
@[simp, grind =]
theorem cauchyForcing_apply (a b x : ℝ) :
    cauchyForcing a b x =
      1 / (Real.pi * (x ^ 2 + 1)) -
        (1 / (Real.pi ^ 2 * x * (x ^ 2 + 4))) *
          (Real.log (((b ^ 2 + 1) * ((a - x) ^ 2 + 1)) / ((a ^ 2 + 1) * ((b - x) ^ 2 + 1))) +
            x * (Real.arctan b - Real.arctan a + Real.arctan (b - x) - Real.arctan (a - x))) := rfl

/-- Removable-singularity value of the Cauchy forcing function at `x = 0`, obtained by
evaluating `(1 / π) - (1 / π²) ∫_a^b 1 / (y² + 1)² dy`. -/
noncomputable def cauchyForcingZero (a b : ℝ) : ℝ :=
  1 / Real.pi -
    (1 / (2 * Real.pi ^ 2)) * (b / (b ^ 2 + 1) + Real.arctan b - (a / (a ^ 2 + 1) + Real.arctan a))

/-- Definitional unfolding lemma for `cauchyForcingZero`. -/
theorem cauchyForcingZero_def (a b : ℝ) :
    cauchyForcingZero a b =
      1 / Real.pi -
        (1 / (2 * Real.pi ^ 2)) *
          (b / (b ^ 2 + 1) + Real.arctan b - (a / (a ^ 2 + 1) + Real.arctan a)) := rfl

/-- Pointwise evaluation of `cauchyForcingZero`. -/
@[simp, grind =]
theorem cauchyForcingZero_apply (a b : ℝ) :
    cauchyForcingZero a b =
      1 / Real.pi -
        (1 / (2 * Real.pi ^ 2)) *
          (b / (b ^ 2 + 1) + Real.arctan b - (a / (a ^ 2 + 1) + Real.arctan a)) := rfl

/-- Partial-fraction identity for the Cauchy kernel convolution integrand (`sec:8_Test_Cauch`). -/
theorem cauchy_partial_fraction {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (1 / (y ^ 2 + 1)) * (1 / ((x - y) ^ 2 + 1)) =
      (1 / (x * (x ^ 2 + 4))) *
        (2 * y / (y ^ 2 + 1) + x / (y ^ 2 + 1) -
          2 * (y - x) / ((y - x) ^ 2 + 1) + x / ((y - x) ^ 2 + 1)) := by
  have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
  have hyx : (x - y) ^ 2 + 1 = (y - x) ^ 2 + 1 := by ring
  have hyx2 : (y - x) ^ 2 + 1 ≠ 0 := by positivity
  have hx4 : x ^ 2 + 4 ≠ 0 := by positivity
  rw [hyx]
  field_simp [hx, hx4, hy1, hyx2]
  ring

/-- Derivative of the Cauchy test antiderivative `F(y) = log(y² + 1) + x arctan(y) -
log((y - x)² + 1) + x arctan(y - x)`. -/
private lemma hasDerivAt_cauchyAntideriv (x y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log (t ^ 2 + 1) + x * Real.arctan t -
        Real.log ((t - x) ^ 2 + 1) + x * Real.arctan (t - x))
      (2 * y / (y ^ 2 + 1) + x / (y ^ 2 + 1) -
        2 * (y - x) / ((y - x) ^ 2 + 1) + x / ((y - x) ^ 2 + 1)) y := by
  have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
  have hyx1 : (y - x) ^ 2 + 1 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const (1 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 + 1)) (2 * y / (y ^ 2 + 1)) y := by
    simpa [div_eq_mul_inv, mul_comm] using hd1.log hy1
  have hd3 : HasDerivAt (fun t : ℝ ↦ x * Real.arctan t) (x / (y ^ 2 + 1)) y := by
    convert (Real.hasDerivAt_arctan y).const_mul x using 1
    ring
  have hsub : HasDerivAt (fun t : ℝ ↦ t - x) 1 y := by
    simpa using (hasDerivAt_id y).sub_const x
  have hd4_in : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2 + 1) (2 * (y - x)) y := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (y - x)) (y - x) := by
      simpa using hasDerivAt_pow 2 (y - x)
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2) (2 * (y - x)) y := by
      convert HasDerivAt.comp (h₂ := fun u : ℝ ↦ u ^ 2) y hsq hsub using 1
      · ext t; simp
      · ring
    simpa using hpow.add_const (1 : ℝ)
  have hd4 :
      HasDerivAt (fun t : ℝ ↦ Real.log ((t - x) ^ 2 + 1)) (2 * (y - x) / ((y - x) ^ 2 + 1)) y := by
    simpa [div_eq_mul_inv, mul_comm] using hd4_in.log hyx1
  have hd5 :
      HasDerivAt (fun t : ℝ ↦ x * Real.arctan (t - x)) (x / ((y - x) ^ 2 + 1)) y := by
    have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t - x)) (1 / (1 + (y - x) ^ 2) * 1) y :=
      HasDerivAt.comp (h₂ := Real.arctan) y (Real.hasDerivAt_arctan (y - x)) hsub
    convert harc.const_mul x using 1
    ring
  exact ((hd2.add hd3).sub hd4).add hd5

/-- Closed-form evaluation of the Cauchy convolution integral on `[a, b]` for `x ≠ 0`
(`eq:fred`--`eq:cauchg`). -/
theorem cauchyTest_integral (a b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ∫ y in a..b, cauchyKernel (x - y) * cauchyKernel y =
      (1 / (Real.pi ^ 2 * x * (x ^ 2 + 4))) *
        (Real.log (((b ^ 2 + 1) * ((a - x) ^ 2 + 1)) / ((a ^ 2 + 1) * ((b - x) ^ 2 + 1))) +
          x * (Real.arctan b - Real.arctan a + Real.arctan (b - x) - Real.arctan (a - x))) := by
  have h_integrand :
      (fun y : ℝ ↦ cauchyKernel (x - y) * cauchyKernel y) =
        fun y : ℝ ↦
          (1 / (Real.pi ^ 2 * x * (x ^ 2 + 4))) *
            (2 * y / (y ^ 2 + 1) + x / (y ^ 2 + 1) -
              2 * (y - x) / ((y - x) ^ 2 + 1) + x / ((y - x) ^ 2 + 1)) := by
    ext y
    simp only [cauchyKernel_apply]
    have h1 :
        (1 / (Real.pi * ((x - y) ^ 2 + 1))) * (1 / (Real.pi * (y ^ 2 + 1))) =
          (1 / Real.pi ^ 2) * ((1 / (y ^ 2 + 1)) * (1 / ((x - y) ^ 2 + 1))) := by
      rw [one_div_mul_one_div, one_div_mul_one_div, one_div_mul_one_div]
      ring
    rw [h1, cauchy_partial_fraction hx y, ← mul_assoc, one_div_mul_one_div]
    ring
  have hcont :
      Continuous
        (fun y : ℝ ↦ 2 * y / (y ^ 2 + 1) + x / (y ^ 2 + 1) -
          2 * (y - x) / ((y - x) ^ 2 + 1) + x / ((y - x) ^ 2 + 1)) := by
    have hc1 : Continuous fun y : ℝ ↦ y ^ 2 + 1 := (continuous_pow 2).add continuous_const
    have hc2 : Continuous fun y : ℝ ↦ (y - x) ^ 2 + 1 :=
      ((continuous_id.sub continuous_const).pow 2).add continuous_const
    refine (((continuous_const.mul continuous_id).div hc1 fun y ↦ by positivity).add
      (continuous_const.div hc1 fun y ↦ by positivity)).sub ?_ |>.add
        (continuous_const.div hc2 fun y ↦ by positivity)
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div hc2 fun y ↦ by positivity
  rw [h_integrand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_cauchyAntideriv x y)
      (hcont.intervalIntegrable a b)]
  congr 1
  have hA : (0 : ℝ) < b ^ 2 + 1 := by positivity
  have hB : (0 : ℝ) < (a - x) ^ 2 + 1 := by positivity
  have hC : (0 : ℝ) < a ^ 2 + 1 := by positivity
  have hD : (0 : ℝ) < (b - x) ^ 2 + 1 := by positivity
  rw [Real.log_div (mul_pos hA hB).ne' (mul_pos hC hD).ne',
    Real.log_mul hA.ne' hB.ne', Real.log_mul hC.ne' hD.ne']
  ring

/-- Closed-form evaluation of the Cauchy convolution integral on `[a, b]` at `x = 0`. -/
theorem cauchyTest_integral_zero (a b : ℝ) :
    ∫ y in a..b, cauchyKernel (0 - y) * cauchyKernel y =
      (1 / (2 * Real.pi ^ 2)) *
        (b / (b ^ 2 + 1) + Real.arctan b - (a / (a ^ 2 + 1) + Real.arctan a)) := by
  have h_integrand :
      (fun y : ℝ ↦ cauchyKernel (0 - y) * cauchyKernel y) =
        fun y : ℝ ↦ (1 / (2 * Real.pi ^ 2)) * (2 / (y ^ 2 + 1) ^ 2) := by
    ext y
    simp only [cauchyKernel_apply, zero_sub, neg_sq]
    have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hy1]
  have hderiv :
      ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + 1) + Real.arctan t)
        (2 / (y ^ 2 + 1) ^ 2) y := by
    intro y
    have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (1 : ℝ)
    have hq :
        HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + 1))
          ((1 * (y ^ 2 + 1) - y * (2 * y)) / (y ^ 2 + 1) ^ 2) y :=
      (hasDerivAt_id y).div hden hy1
    convert hq.add (Real.hasDerivAt_arctan y) using 1
    field_simp [hy1]; ring
  have hcont : Continuous (fun y : ℝ ↦ 2 / (y ^ 2 + 1) ^ 2) :=
    continuous_const.div (((continuous_pow 2).add continuous_const).pow 2) fun y ↦ by positivity
  rw [h_integrand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
      (hcont.intervalIntegrable a b)]

/-- Verification that `f = cauchyKernel` solves the Fredholm convolution equation on `[a, b]`
with `λ = 1`, kernel `k = cauchyKernel`, and right-hand side `g = cauchyForcing a b` whenever
`0 ∉ Set.Icc a b`. -/
theorem cauchyTest_solves_fredholm {a b : ℝ} (h0 : (0 : ℝ) ∉ Set.Icc a b) :
    IsFredholmConvEq 1 (fun x ↦ (cauchyKernel x : ℂ)) (fun x ↦ (cauchyForcing a b x : ℂ))
      a b (fun x ↦ (cauchyKernel x : ℂ)) := by
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hcast :
      (∫ y in a..b, (cauchyKernel (x - y) : ℂ) * (cauchyKernel y : ℂ)) =
        ((∫ y in a..b, cauchyKernel (x - y) * cauchyKernel y : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact intervalIntegral.integral_ofReal
  rw [one_mul, hcast, cauchyTest_integral a b hx0]
  dsimp only
  norm_cast

/-- Verification of the Cauchy Fredholm convolution equation at `x = 0` using the removable-limit
forcing value `cauchyForcingZero a b`. -/
theorem cauchyTest_solves_fredholm_at_zero (a b : ℝ) :
    (1 : ℂ) * (cauchyKernel 0 : ℂ) -
        ∫ y in a..b, (cauchyKernel (0 - y) : ℂ) * (cauchyKernel y : ℂ) =
      (cauchyForcingZero a b : ℂ) := by
  have hcast :
      (∫ y in a..b, (cauchyKernel (0 - y) : ℂ) * (cauchyKernel y : ℂ)) =
        ((∫ y in a..b, cauchyKernel (0 - y) * cauchyKernel y : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact intervalIntegral.integral_ofReal
  rw [one_mul, hcast, cauchyTest_integral_zero a b]
  norm_cast
  rw [cauchyForcingZero_apply]
  have hk0 : cauchyKernel 0 = 1 / Real.pi := by simp [cauchyKernel_apply]
  rw [hk0]

/-! ### Section 5.3: Laplace (Bilateral Exponential) Test Case -/

/-- Laplace (bilateral exponential) kernel and solution `f(x) = k(x) = (1 / 2) exp(-|x|)`
(`sec:8_Test_Exp`). -/
noncomputable def laplaceKernel (x : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-|x|)

/-- Definitional unfolding lemma for `laplaceKernel`. -/
theorem laplaceKernel_def (x : ℝ) :
    laplaceKernel x = (1 / 2) * Real.exp (-|x|) := rfl

/-- Pointwise evaluation of `laplaceKernel`. -/
@[simp, grind =]
theorem laplaceKernel_apply (x : ℝ) :
    laplaceKernel x = (1 / 2) * Real.exp (-|x|) := rfl

/-- Right-hand side `g(x)` for the Laplace Fredholm test case (`eq:5.10`), valid on `[a, b]`
when `0 < a ≤ b`. -/
noncomputable def laplaceForcing (a b x : ℝ) : ℝ :=
  Real.exp (-x) * (3 / 8 + (1 / 8) * Real.exp (-2 * (b - x)) + (1 / 4) * (a - x))

/-- Definitional unfolding lemma for `laplaceForcing`. -/
theorem laplaceForcing_def (a b x : ℝ) :
    laplaceForcing a b x =
      Real.exp (-x) * (3 / 8 + (1 / 8) * Real.exp (-2 * (b - x)) + (1 / 4) * (a - x)) := rfl

/-- Pointwise evaluation of `laplaceForcing`. -/
@[simp, grind =]
theorem laplaceForcing_apply (a b x : ℝ) :
    laplaceForcing a b x =
      Real.exp (-x) * (3 / 8 + (1 / 8) * Real.exp (-2 * (b - x)) + (1 / 4) * (a - x)) := rfl

/-- Exact evaluation of the Laplace convolution integral on `[a, b]` for `0 < a ≤ x ≤ b`
(`eq:5.9`--`eq:5.10`). -/
theorem laplaceTest_integral {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ y in a..b, laplaceKernel (x - y) * laplaceKernel y =
      (1 / 4) * ((1 / 2) * Real.exp (-x) - (1 / 2) * Real.exp (x - 2 * b) +
        (x - a) * Real.exp (-x)) := by
  have hcont : Continuous (fun y : ℝ ↦ laplaceKernel (x - y) * laplaceKernel y) := by
    simp only [laplaceKernel_def]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a x) (hcont.intervalIntegrable x b)]
  have h_left :
      ∫ y in a..x, laplaceKernel (x - y) * laplaceKernel y =
        (1 / 4) * ((x - a) * Real.exp (-x)) := by
    have hcongr :
        EqOn (fun y : ℝ ↦ laplaceKernel (x - y) * laplaceKernel y)
          (fun _ : ℝ ↦ (1 / 4) * Real.exp (-x)) (uIcc a x) := by
      intro y hy
      rw [uIcc_of_le hax] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
      have hxy_nonneg : 0 ≤ x - y := sub_nonneg.mpr hy.2
      simp only [laplaceKernel_apply, abs_of_pos hy_pos, abs_of_nonneg hxy_nonneg]
      calc
        (1 / 2) * Real.exp (-(x - y)) * ((1 / 2) * Real.exp (-y))
          = (1 / 4) * (Real.exp (-(x - y)) * Real.exp (-y)) := by ring
        _ = (1 / 4) * Real.exp (-x) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h_right :
      ∫ y in x..b, laplaceKernel (x - y) * laplaceKernel y =
        (1 / 4) * ((1 / 2) * Real.exp (-x) - (1 / 2) * Real.exp (x - 2 * b)) := by
    have hcongr :
        EqOn (fun y : ℝ ↦ laplaceKernel (x - y) * laplaceKernel y)
          (fun y : ℝ ↦ ((1 / 4) * Real.exp x) * Real.exp (-2 * y)) (uIcc x b) := by
      intro y hy
      rw [uIcc_of_le hxb] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le (lt_of_lt_of_le ha hax) hy.1
      have hxy_nonpos : x - y ≤ 0 := sub_nonpos.mpr hy.1
      simp only [laplaceKernel_apply, abs_of_pos hy_pos, abs_of_nonpos hxy_nonpos, neg_sub]
      calc
        (1 / 2) * Real.exp (x - y) * ((1 / 2) * Real.exp (-y))
          = (1 / 4) * (Real.exp (x - y) * Real.exp (-y)) := by ring
        _ = ((1 / 4) * Real.exp x) * Real.exp (-2 * y) := by
            rw [← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
    have hderiv :
        ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ -(1 / 2) * Real.exp (-2 * t)) (Real.exp (-2 * y)) y := by
      intro y
      have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) y := by
        simpa using (hasDerivAt_id y).const_mul (-2 : ℝ)
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (Real.exp (-2 * y) * (-2)) y :=
        HasDerivAt.comp (h₂ := Real.exp) y (Real.hasDerivAt_exp (-2 * y)) hlin
      convert hexp.const_mul (-(1 / 2 : ℝ)) using 1
      ring
    have hcont_exp : Continuous fun y : ℝ ↦ Real.exp (-2 * y) := by fun_prop
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
        (hcont_exp.intervalIntegrable x b)]
    have hexp_b : Real.exp x * Real.exp (-2 * b) = Real.exp (x - 2 * b) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_x : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (1 / 4) * Real.exp x * (-(1 / 2) * Real.exp (-2 * b) - -(1 / 2) * Real.exp (-2 * x))
        = (1 / 4) * ((1 / 2) * (Real.exp x * Real.exp (-2 * x)) -
            (1 / 2) * (Real.exp x * Real.exp (-2 * b))) := by ring
      _ = (1 / 4) * ((1 / 2) * Real.exp (-x) - (1 / 2) * Real.exp (x - 2 * b)) := by
            rw [hexp_x, hexp_b]
  rw [h_left, h_right]
  ring

/-- Verification that `f = laplaceKernel` solves the Fredholm convolution equation on `[a, b]`
with `λ = 1`, kernel `k = laplaceKernel`, and right-hand side `g = laplaceForcing a b` when
`0 < a` and `a ≤ b`. -/
theorem laplaceTest_solves_fredholm {a b : ℝ} (ha : 0 < a) :
    IsFredholmConvEq 1 (fun x ↦ (laplaceKernel x : ℂ)) (fun x ↦ (laplaceForcing a b x : ℂ))
      a b (fun x ↦ (laplaceKernel x : ℂ)) := by
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hcast :
      (∫ y in a..b, (laplaceKernel (x - y) : ℂ) * (laplaceKernel y : ℂ)) =
        ((∫ y in a..b, laplaceKernel (x - y) * laplaceKernel y : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact intervalIntegral.integral_ofReal
  rw [one_mul, hcast, laplaceTest_integral ha hx.1 hx.2]
  dsimp only
  norm_cast
  rw [laplaceForcing_apply, laplaceKernel_apply, abs_of_pos hx_pos]
  have hexp : Real.exp (x - 2 * b) = Real.exp (-x) * Real.exp (-2 * (b - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Integrability of the bilateral exponential `x ↦ exp(-|x|)` on `ℝ`. -/
private lemma integrable_exp_neg_abs_real : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
  have h_right_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        HasDerivAt.comp (h₂ := Real.exp) x (Real.hasDerivAt_exp (-x)) hlin
      convert hexp.neg using 1
      ring
    have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ (Real.exp_pos (-x)).le) htend
  have h_right : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ici 0) := by
    have hins : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext x; simp [le_iff_eq_or_lt]
    rw [hins]
    refine (integrableOn_singleton (f := fun x : ℝ ↦ Real.exp (-|x|)) (x := (0 : ℝ))
      (hx := isCompact_singleton.measure_lt_top)).union ?_
    refine h_right_exp.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp [abs_of_pos hx]
  have h_left : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Iio 0) := by
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0) (f := fun x : ℝ ↦ Real.exp (-x))
    rw [hpre] at hmp
    have hcomp : IntegrableOn ((fun x : ℝ ↦ Real.exp (-x)) ∘ Neg.neg) (Iio 0) :=
      hmp.mpr h_right_exp
    refine hcomp.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    simp [abs_of_neg hx]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact h_left.union h_right

/-- Forward Fourier transform of the Laplace (bilateral exponential) kernel:
`𝓕[(1 / 2) exp(-|x|)](ξ) = 1 / (1 + ξ²)`. -/
theorem fourierFwd_laplaceKernel (ξ : ℝ) :
    fourierFwd (fun x ↦ (laplaceKernel x : ℂ)) ξ = 1 / (1 + (ξ : ℂ) ^ 2) := by
  rw [fourierFwd_def]
  let g : ℝ → ℂ := fun x ↦ (laplaceKernel x : ℂ) * Complex.exp (Complex.I * ξ * x)
  have hg_int : Integrable g := by
    have hnorm : ∀ x : ℝ, ‖g x‖ ≤ (1 / 2) * Real.exp (-|x|) := by
      intro x
      simp only [g, laplaceKernel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp1 : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [hexp1, mul_one, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _)]
    have hdom : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-|x|)) :=
      integrable_exp_neg_abs_real.const_mul (1 / 2)
    refine hdom.mono' ?_ (ae_of_all _ hnorm)
    have hcont : Continuous g := by
      dsimp only [g, laplaceKernel]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hcompl : (Iic (0 : ℝ))ᶜ = Ioi 0 := Set.compl_Iic
  rw [← integral_add_compl measurableSet_Iic hg_int, hcompl]
  have h1_ne : (1 : ℂ) + Complex.I * ξ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h2_ne : (-1 : ℂ) + Complex.I * ξ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h_left :
      ∫ x in Iic (0 : ℝ), g x = ((1 / 2 : ℂ) / (1 + Complex.I * ξ)) := by
    let F : ℝ → ℂ := fun x ↦ ((1 / 2 : ℂ) / (1 + Complex.I * ξ)) *
      Complex.exp ((1 + Complex.I * ξ) * x)
    have hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt F (g x) x := by
      intro x hx
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 + Complex.I * ξ) * (t : ℂ))
          ((1 + Complex.I * ξ) * 1) x :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (1 + Complex.I * ξ)
      have hexp := (HasDerivAt.comp (h₂ := Complex.exp) x
        (Complex.hasDerivAt_exp ((1 + Complex.I * ξ) * x)) hlin).const_mul
        ((1 / 2 : ℂ) / (1 + Complex.I * ξ))
      refine hexp.congr_deriv ?_
      change _ = (laplaceKernel x : ℂ) * Complex.exp (Complex.I * ξ * x)
      rw [laplaceKernel_apply, abs_of_nonpos hx, neg_neg]
      push_cast
      have hmul : ((1 / 2 : ℂ) / (1 + Complex.I * ξ)) * (1 + Complex.I * ξ) = 1 / 2 :=
        div_mul_cancel₀ _ h1_ne
      calc
        ((1 / 2 : ℂ) / (1 + Complex.I * ξ)) *
            (Complex.exp ((1 + Complex.I * ξ) * x) * ((1 + Complex.I * ξ) * 1))
          = (1 / 2 : ℂ) * Complex.exp ((1 + Complex.I * ξ) * x) := by
            rw [mul_one, ← mul_assoc, mul_right_comm, hmul]
        _ = (1 / 2 : ℂ) * (Complex.exp (x : ℂ) * Complex.exp (Complex.I * ξ * x)) := by
            rw [← Complex.exp_add]; congr 2; ring
        _ = ((1 / 2 : ℂ) * Complex.exp (x : ℂ)) * Complex.exp (Complex.I * ξ * x) := by ring
    have htend : Tendsto F atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnormF :
          (fun x : ℝ ↦ ‖F x‖) =
            fun x : ℝ ↦ ‖(1 / 2 : ℂ) / (1 + Complex.I * ξ)‖ * Real.exp x := by
        ext x
        simp only [F, norm_mul, Complex.norm_exp]
        congr 2; simp
      rw [hnormF]
      simpa using (Real.tendsto_exp_atBot).const_mul ‖(1 / 2 : ℂ) / (1 + Complex.I * ξ)‖
    rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hg_int.integrableOn htend, sub_zero]
    simp [F]
  have h_right :
      ∫ x in Ioi (0 : ℝ), g x = ((1 / 2 : ℂ) / (1 - Complex.I * ξ)) := by
    let F : ℝ → ℂ := fun x ↦ ((1 / 2 : ℂ) / (-1 + Complex.I * ξ)) *
      Complex.exp ((-1 + Complex.I * ξ) * x)
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (g x) x := by
      intro x hx
      have hlin : HasDerivAt (fun t : ℝ ↦ (-1 + Complex.I * ξ) * (t : ℂ))
          ((-1 + Complex.I * ξ) * 1) x :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (-1 + Complex.I * ξ)
      have hexp := (HasDerivAt.comp (h₂ := Complex.exp) x
        (Complex.hasDerivAt_exp ((-1 + Complex.I * ξ) * x)) hlin).const_mul
        ((1 / 2 : ℂ) / (-1 + Complex.I * ξ))
      refine hexp.congr_deriv ?_
      change _ = (laplaceKernel x : ℂ) * Complex.exp (Complex.I * ξ * x)
      rw [laplaceKernel_apply, abs_of_nonneg hx]
      push_cast
      have hmul : ((1 / 2 : ℂ) / (-1 + Complex.I * ξ)) * (-1 + Complex.I * ξ) = 1 / 2 :=
        div_mul_cancel₀ _ h2_ne
      calc
        ((1 / 2 : ℂ) / (-1 + Complex.I * ξ)) *
            (Complex.exp ((-1 + Complex.I * ξ) * x) * ((-1 + Complex.I * ξ) * 1))
          = (1 / 2 : ℂ) * Complex.exp ((-1 + Complex.I * ξ) * x) := by
            rw [mul_one, ← mul_assoc, mul_right_comm, hmul]
        _ = (1 / 2 : ℂ) * (Complex.exp (-(x : ℂ)) * Complex.exp (Complex.I * ξ * x)) := by
            rw [← Complex.exp_add]; congr 2; ring
        _ = ((1 / 2 : ℂ) * Complex.exp (-(x : ℂ))) * Complex.exp (Complex.I * ξ * x) := by ring
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnormF :
          (fun x : ℝ ↦ ‖F x‖) =
            fun x : ℝ ↦ ‖(1 / 2 : ℂ) / (-1 + Complex.I * ξ)‖ * Real.exp (-x) := by
        ext x
        simp only [F, norm_mul, Complex.norm_exp]
        congr 2; simp
      rw [hnormF]
      have hexp_bot : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hexp_bot.const_mul ‖(1 / 2 : ℂ) / (-1 + Complex.I * ξ)‖
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int.integrableOn htend, zero_sub]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsub_ne : (1 : ℂ) - Complex.I * ξ ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    field_simp [h2_ne, hsub_ne]
    ring
  rw [h_left, h_right]
  have hsub_ne : (1 : ℂ) - Complex.I * ξ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h12 : (1 + Complex.I * ξ) * (1 - Complex.I * ξ) = 1 + (ξ : ℂ) ^ 2 := by
    linear_combination -(ξ : ℂ) ^ 2 * Complex.I_sq
  rw [div_add_div _ _ h1_ne hsub_ne, h12]
  ring

/-- At zero frequency `ξ = 0`, the Laplace kernel has unit total mass (`fourierFwd = 1`). -/
theorem fourierFwd_laplaceKernel_zero :
    fourierFwd (fun x ↦ (laplaceKernel x : ℂ)) 0 = 1 := by
  rw [fourierFwd_laplaceKernel]
  norm_num

/-- For every frequency `ξ`, the real part of `fourierFwd laplaceKernel ξ` is strictly positive. -/
theorem fourierFwd_laplaceKernel_re_pos (ξ : ℝ) :
    0 < (fourierFwd (fun x ↦ (laplaceKernel x : ℂ)) ξ).re := by
  rw [fourierFwd_laplaceKernel]
  have hcast : (1 : ℂ) + (ξ : ℂ) ^ 2 = ((1 + ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  positivity

/-- For every nonzero frequency `ξ ≠ 0`, `(fourierFwd laplaceKernel ξ).re < 1`, ensuring
non-degeneracy of the symbol `1 - 𝓕[k](ξ) > 0` for `λ = 1`. -/
theorem fourierFwd_laplaceKernel_re_lt_one {ξ : ℝ} (hξ : ξ ≠ 0) :
    (fourierFwd (fun x ↦ (laplaceKernel x : ℂ)) ξ).re < 1 := by
  rw [fourierFwd_laplaceKernel]
  have hcast : (1 : ℂ) + (ξ : ℂ) ^ 2 = ((1 + ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re,
    div_lt_one (by positivity)]
  have hsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  linarith

end Papers.arxiv_2106_05326
