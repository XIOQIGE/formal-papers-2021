module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Confidence disc and square for Cauchy distributions", arXiv:2104.06124,
   https://arxiv.org/abs/2104.06124, DOI: https://doi.org/10.37863/umzh.v75i3.6797. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2104_06124.BranchLog
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Shared Statistical Carriers and Definitions for `arXiv:2104.06124`

Shared statistical parameters, estimators, proper complex random variables, standard complex
normal law equivalence, confidence square, and sample order-statistic median for Yuichi Akaoka,
Kazuki Okamura, and Yoshiki Otobe, *"Confidence disc and square for Cauchy distributions"*,
`arXiv:2104.06124` (`3-confidence_disc-revised.tex`).

## Main declarations

* `cauchyComplexParam`, `cauchyLogVar`: complex Cauchy parameter `γ = μ + iσ` and log-variance
  `2 * arg γ * (π - arg γ)`.
* `cauchyGeometricMean`, `cauchySampleLogVar`, `cauchySampleLogVarCorrected`: sample geometric
  mean `∏ X_j ^ (1 / N)`, paper sample log-variance `V_N`, and unbiased corrected sample
  log-variance `V_N^*`.
* `complexVar`, `complexPseudoVar`, `IsProperComplexRV`: complex variance, pseudo-variance, and
  properness for complex random variables.
* `IsStdComplexNormal`, `map_mul_stdComplexGaussianMeasure`,
  `isStdComplexNormal_iff_hasLaw_stdComplexGaussianMeasure`: standard complex normal law
  equivalence and rotation invariance for `ProbabilityTheory.stdComplexGaussianMeasure`.
* `confidenceSquare`, `orderStatMedian`: closed confidence square in `ℂ` and `(⌊N / 2⌋ + 1)`-th
  sample order statistic built on `TauCeti.orderStatistic`.

## Source correspondence

From `3-confidence_disc-revised.tex` (`arXiv:2104.06124`):
* Section 2 (`lines 240–253`): `complexVar`, `complexPseudoVar`, `IsProperComplexRV`,
  `cauchyComplexParam`.
* Section 3 (`lines 443–466`, `515–520`): `IsStdComplexNormal`, `cauchyLogVar`,
  `cauchyGeometricMean`, `cauchySampleLogVar`, `cauchySampleLogVarCorrected`.
* Section 3 Corollary 3.6 (`lines 634–638`): `confidenceSquare`.
* Section 4.6 (`lines 1133–1143`): `orderStatMedian`.

## Formalization Notes

None in this definitions module; see `README.md ## Formalization Notes` for paper notes.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2104_06124

/-! ### 1. Complex Cauchy Parameter and Estimators -/

/-- Complex parameter `γ := μ + iσ` for a Cauchy distribution `C(μ, σ)`. -/
@[nolint defsWithUnderscore]
def cauchyComplexParam (μ σ : ℝ) : ℂ :=
  (μ : ℂ) + (σ : ℂ) * Complex.I

theorem cauchyComplexParam_def (μ σ : ℝ) :
    cauchyComplexParam μ σ = (μ : ℂ) + (σ : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem cauchyComplexParam_re (μ σ : ℝ) : (cauchyComplexParam μ σ).re = μ := by
  rw [cauchyComplexParam_def]; simp

@[simp, grind =]
theorem cauchyComplexParam_im (μ σ : ℝ) : (cauchyComplexParam μ σ).im = σ := by
  rw [cauchyComplexParam_def]; simp

theorem cauchyComplexParam_ne_zero {μ σ : ℝ} (hσ : 0 < σ) :
    cauchyComplexParam μ σ ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [hσ.ne'] at this

/-- Log-variance `v := 2 * arg γ * (π - arg γ)` of `log X` for `X ~ C(μ, σ)`. -/
@[nolint defsWithUnderscore]
def cauchyLogVar (μ σ : ℝ) : ℝ :=
  2 * Complex.arg (cauchyComplexParam μ σ) * (Real.pi - Complex.arg (cauchyComplexParam μ σ))

theorem cauchyLogVar_def (μ σ : ℝ) :
    cauchyLogVar μ σ =
      2 * Complex.arg (cauchyComplexParam μ σ) *
        (Real.pi - Complex.arg (cauchyComplexParam μ σ)) := by rfl

/-- When `0 < σ`, `0 < cauchyLogVar μ σ`. -/
theorem cauchyLogVar_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : 0 < cauchyLogVar μ σ := by
  rw [cauchyLogVar_def]
  have him : 0 < (cauchyComplexParam μ σ).im := by simp [hσ]
  have h1 : 0 < Complex.arg (cauchyComplexParam μ σ) := by
    rw [← cauchyBranchArg_eq_arg_of_im_nonneg him.le]
    exact cauchyBranchArg_pos_of_im_pos him
  have h2 : Complex.arg (cauchyComplexParam μ σ) < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  nlinarith

/-- Geometric mean estimator `P_N := ∏ j ∈ range N, X_j ^ (1 / N)` on branch `k`. -/
@[nolint defsWithUnderscore]
def cauchyGeometricMean {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℂ :=
  ∏ j ∈ Finset.range N, cauchyBranchPow k (X j ω : ℂ) ((N : ℝ)⁻¹)

theorem cauchyGeometricMean_def {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) :
    cauchyGeometricMean k N X = fun ω ↦
      ∏ j ∈ Finset.range N, cauchyBranchPow k (X j ω : ℂ) ((N : ℝ)⁻¹) := by rfl

@[simp, grind =]
theorem cauchyGeometricMean_apply {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    cauchyGeometricMean k N X ω =
      ∏ j ∈ Finset.range N, cauchyBranchPow k (X j ω : ℂ) ((N : ℝ)⁻¹) := by rfl

/-- When `X j ω ≠ 0` for all `j < N`, `cauchyGeometricMean` equals the exponential of the
sample mean of `cauchyBranchLog`. -/
theorem cauchyGeometricMean_eq_exp_mean_log {Ω : Type*} (k : ℤ) (N : ℕ)
    (X : ℕ → Ω → ℝ) {ω : Ω} (hX : ∀ j ∈ Finset.range N, X j ω ≠ 0) :
    cauchyGeometricMean k N X ω =
      Complex.exp (((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)) := by
  rw [cauchyGeometricMean_apply, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [cauchyBranchPow_of_ne_zero k (Complex.ofReal_ne_zero.mpr (hX j hj)) ((N : ℝ)⁻¹),
    Complex.ofReal_inv, Complex.ofReal_natCast]

@[fun_prop]
theorem measurable_cauchyGeometricMean {Ω : Type*} [MeasurableSpace Ω] (k : ℤ) (N : ℕ)
    {X : ℕ → Ω → ℝ} (hX : ∀ j < N, Measurable (X j)) :
    Measurable (cauchyGeometricMean k N X) := by
  rw [cauchyGeometricMean_def]
  exact Finset.measurable_prod (Finset.range N) fun j hj ↦
    (measurable_cauchyBranchPow k ((N : ℝ)⁻¹)).comp
      (Complex.continuous_ofReal.measurable.comp (hX j (Finset.mem_range.mp hj)))

/-- Sample log-variance `V_N` as defined in Eq. (3) (`3-confidence_disc-revised.tex:518`):
`((N - 1)⁻¹) * ∑ |log X_j|² - |(N⁻¹) * ∑ log X_j|²`. -/
@[nolint defsWithUnderscore]
def cauchySampleLogVar {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range N, ‖cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 -
    ‖((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)‖ ^ 2

theorem cauchySampleLogVar_def {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) :
    cauchySampleLogVar k N X = fun ω ↦
      ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range N, ‖cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 -
        ‖((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 := by rfl

@[simp, grind =]
theorem cauchySampleLogVar_apply {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    cauchySampleLogVar k N X ω =
      ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range N, ‖cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 -
        ‖((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)‖ ^ 2 := by rfl

@[fun_prop]
theorem measurable_cauchySampleLogVar {Ω : Type*} [MeasurableSpace Ω] (k : ℤ) (N : ℕ)
    {X : ℕ → Ω → ℝ} (hX : ∀ j < N, Measurable (X j)) :
    Measurable (cauchySampleLogVar k N X) := by
  rw [cauchySampleLogVar_def]
  have hlog (j : ℕ) (hj : j ∈ Finset.range N) :
      Measurable (fun ω ↦ cauchyBranchLog k (X j ω : ℂ)) :=
    (measurable_cauchyBranchLog k).comp
      (Complex.continuous_ofReal.measurable.comp (hX j (Finset.mem_range.mp hj)))
  have hsum1 : Measurable (fun ω ↦ ∑ j ∈ Finset.range N, ‖cauchyBranchLog k (X j ω : ℂ)‖ ^ 2) :=
    Finset.measurable_sum (Finset.range N) fun j hj ↦
      ((continuous_norm.measurable.comp (hlog j hj)).pow_const 2)
  have hsum2 : Measurable (fun ω ↦ ∑ j ∈ Finset.range N, cauchyBranchLog k (X j ω : ℂ)) :=
    Finset.measurable_sum (Finset.range N) hlog
  exact (hsum1.const_mul (((N : ℝ) - 1)⁻¹)).sub
    ((continuous_norm.measurable.comp (hsum2.const_mul ((N : ℂ)⁻¹))).pow_const 2)

/-- Unbiased corrected sample log-variance:
`V_N^* := (N - 1)⁻¹ * ∑ ‖log X_j - mean(log X)‖²`. -/
@[nolint defsWithUnderscore]
def cauchySampleLogVarCorrected {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range N,
    ‖cauchyBranchLog k (X j ω : ℂ) -
      ((N : ℂ)⁻¹) * ∑ l ∈ Finset.range N, cauchyBranchLog k (X l ω : ℂ)‖ ^ 2

theorem cauchySampleLogVarCorrected_def {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) :
    cauchySampleLogVarCorrected k N X = fun ω ↦
      ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range N,
        ‖cauchyBranchLog k (X j ω : ℂ) -
          ((N : ℂ)⁻¹) * ∑ l ∈ Finset.range N, cauchyBranchLog k (X l ω : ℂ)‖ ^ 2 := by rfl

@[simp, grind =]
theorem cauchySampleLogVarCorrected_apply {Ω : Type*} (k : ℤ) (N : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    cauchySampleLogVarCorrected k N X ω =
      ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range N,
        ‖cauchyBranchLog k (X j ω : ℂ) -
          ((N : ℂ)⁻¹) * ∑ l ∈ Finset.range N, cauchyBranchLog k (X l ω : ℂ)‖ ^ 2 := by rfl

/-! ### 2. Complex Variance, Pseudo-Variance, and Properness -/

/-- Complex variance `Var(Z) := E[|Z - E[Z]|²]`. -/
@[nolint defsWithUnderscore]
def complexVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) : ℝ :=
  ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P

theorem complexVar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) :
    complexVar P Z = ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P := by rfl

/-- Complex pseudo-variance `PV(Z) := E[(Z - E[Z])²]`. -/
@[nolint defsWithUnderscore]
def complexPseudoVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) : ℂ :=
  ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P

theorem complexPseudoVar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) :
    complexPseudoVar P Z = ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P := by rfl

/-- A complex random variable `Z` is proper if `Z ∈ L²(P)`, `E[Z] = 0`, and `E[Z²] = 0`. -/
@[nolint defsWithUnderscore]
def IsProperComplexRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) : Prop :=
  MemLp Z 2 P ∧ ∫ ω, Z ω ∂P = 0 ∧ ∫ ω, Z ω ^ 2 ∂P = 0

theorem isProperComplexRV_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) :
    IsProperComplexRV P Z = (MemLp Z 2 P ∧ ∫ ω, Z ω ∂P = 0 ∧ ∫ ω, Z ω ^ 2 ∂P = 0) := by rfl

@[simp, grind =]
theorem isProperComplexRV_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) :
    IsProperComplexRV P Z ↔ MemLp Z 2 P ∧ ∫ ω, Z ω ∂P = 0 ∧ ∫ ω, Z ω ^ 2 ∂P = 0 := by rfl

/-- A proper complex random variable has vanishing pseudo-variance. -/
theorem IsProperComplexRV.complexPseudoVar_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : IsProperComplexRV P Z) :
    complexPseudoVar P Z = 0 := by
  rw [complexPseudoVar_def, hZ.2.1]
  simpa using hZ.2.2

private lemma memLp_re_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ}
    {p : ℝ≥0∞} (hZ : MemLp Z p P) : MemLp (fun ω ↦ (Z ω).re) p P :=
  Complex.reCLM.comp_memLp' hZ

private lemma memLp_im_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ}
    {p : ℝ≥0∞} (hZ : MemLp Z p P) : MemLp (fun ω ↦ (Z ω).im) p P :=
  Complex.imCLM.comp_memLp' hZ

/-- On a probability space, `complexVar P Z = E[‖Z‖²] - ‖E[Z]‖²` for `Z ∈ L²(P)`. -/
theorem complexVar_eq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : MemLp Z 2 P) :
    complexVar P Z = (∫ ω, ‖Z ω‖ ^ 2 ∂P) - ‖∫ ω, Z ω ∂P‖ ^ 2 := by
  have hre := memLp_re_of_memLp hZ
  have him := memLp_im_of_memLp hZ
  have hre2 : Integrable (fun ω ↦ (Z ω).re ^ 2) P := hre.integrable_sq
  have him2 : Integrable (fun ω ↦ (Z ω).im ^ 2) P := him.integrable_sq
  have hintZ : Integrable Z P := hZ.integrable one_le_two
  have hmean_re : (∫ ω, Z ω ∂P).re = ∫ ω, (Z ω).re ∂P := (integral_re hintZ).symm
  have hmean_im : (∫ ω, Z ω ∂P).im = ∫ ω, (Z ω).im ∂P := (integral_im hintZ).symm
  have hcv : complexVar P Z = Var[fun ω ↦ (Z ω).re; P] + Var[fun ω ↦ (Z ω).im; P] := by
    rw [complexVar_def, variance_eq_integral hre.aemeasurable,
      variance_eq_integral him.aemeasurable]
    have h1 : Integrable (fun ω ↦ ((Z ω).re - ∫ ω', (Z ω').re ∂P) ^ 2) P :=
      (hre.sub (memLp_const _)).integrable_sq
    have h2 : Integrable (fun ω ↦ ((Z ω).im - ∫ ω', (Z ω').im ∂P) ^ 2) P :=
      (him.sub (memLp_const _)).integrable_sq
    rw [← integral_add h1 h2]
    congr 1; ext ω
    simp [Complex.sq_norm, Complex.normSq_apply, hmean_re, hmean_im, ← pow_two]
  have hnorm_sq : (∫ ω, ‖Z ω‖ ^ 2 ∂P) = (∫ ω, (Z ω).re ^ 2 ∂P) + ∫ ω, (Z ω).im ^ 2 ∂P := by
    rw [← integral_add hre2 him2]
    congr 1; ext ω
    simp [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
  have hmean_sq : ‖∫ ω, Z ω ∂P‖ ^ 2 = (∫ ω, (Z ω).re ∂P) ^ 2 + (∫ ω, (Z ω).im ∂P) ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, hmean_re, hmean_im, ← pow_two]
  rw [hcv, variance_eq_sub hre, variance_eq_sub him, hnorm_sq, hmean_sq]
  simp only [Pi.pow_apply]
  ring

/-- A proper complex random variable on a probability space has equal real and imaginary
variances. -/
theorem IsProperComplexRV.variance_re_eq_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : IsProperComplexRV P Z) :
    Var[fun ω ↦ (Z ω).re; P] = Var[fun ω ↦ (Z ω).im; P] := by
  have hre := memLp_re_of_memLp hZ.1
  have him := memLp_im_of_memLp hZ.1
  have hintZ : Integrable Z P := hZ.1.integrable one_le_two
  have hre0 : ∫ ω, (Z ω).re ∂P = 0 := by
    simpa [hZ.2.1] using (integral_re hintZ)
  have him0 : ∫ ω, (Z ω).im ∂P = 0 := by
    simpa [hZ.2.1] using (integral_im hintZ)
  have hsq : Integrable (fun ω ↦ Z ω ^ 2) P := by
    have hmul := hZ.1.integrable_mul hZ.1
    exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ (pow_two (Z ω)).symm)
  have hre2 : Integrable (fun ω ↦ (Z ω).re ^ 2) P := hre.integrable_sq
  have him2 : Integrable (fun ω ↦ (Z ω).im ^ 2) P := him.integrable_sq
  have hdiff : ∫ ω, ((Z ω).re ^ 2 - (Z ω).im ^ 2) ∂P = 0 := by
    have hpt : (fun ω ↦ (Z ω).re ^ 2 - (Z ω).im ^ 2) = fun ω ↦ RCLike.re (Z ω ^ 2) := by
      ext ω; simp [pow_two]
    rw [hpt, integral_re hsq, hZ.2.2, map_zero]
  rw [integral_sub hre2 him2, sub_eq_zero] at hdiff
  rw [variance_eq_sub hre, variance_eq_sub him, hre0, him0]
  simpa using hdiff

/-- A proper complex random variable on a probability space has zero covariance between its real
and imaginary parts. -/
theorem IsProperComplexRV.cov_re_im_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : IsProperComplexRV P Z) :
    cov[fun ω ↦ (Z ω).re, fun ω ↦ (Z ω).im; P] = 0 := by
  have hre := memLp_re_of_memLp hZ.1
  have him := memLp_im_of_memLp hZ.1
  have hintZ : Integrable Z P := hZ.1.integrable one_le_two
  have hre0 : ∫ ω, (Z ω).re ∂P = 0 := by
    simpa [hZ.2.1] using (integral_re hintZ)
  have him0 : ∫ ω, (Z ω).im ∂P = 0 := by
    simpa [hZ.2.1] using (integral_im hintZ)
  have hsq : Integrable (fun ω ↦ Z ω ^ 2) P := by
    have hmul := hZ.1.integrable_mul hZ.1
    exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ (pow_two (Z ω)).symm)
  have h0 : ∫ ω, 2 * ((Z ω).re * (Z ω).im) ∂P = 0 := by
    have hpt : (fun ω ↦ 2 * ((Z ω).re * (Z ω).im)) = fun ω ↦ RCLike.im (Z ω ^ 2) := by
      ext ω; simp [pow_two]; ring
    rw [hpt, integral_im hsq, hZ.2.2, map_zero]
  rw [integral_const_mul, mul_eq_zero] at h0
  rcases h0 with h2 | hI
  · norm_num at h2
  · rw [covariance_eq_sub hre him, hre0, him0, mul_zero, sub_zero]
    exact hI

/-- For a proper complex random variable, `Var[Re Z] = complexVar P Z / 2`. -/
theorem IsProperComplexRV.variance_re_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : IsProperComplexRV P Z) :
    Var[fun ω ↦ (Z ω).re; P] = complexVar P Z / 2 := by
  have hre := memLp_re_of_memLp hZ.1
  have him := memLp_im_of_memLp hZ.1
  have hintZ : Integrable Z P := hZ.1.integrable one_le_two
  have hre2 : Integrable (fun ω ↦ (Z ω).re ^ 2) P := hre.integrable_sq
  have him2 : Integrable (fun ω ↦ (Z ω).im ^ 2) P := him.integrable_sq
  have hcv : complexVar P Z = ∫ ω, ((Z ω).re ^ 2 + (Z ω).im ^ 2) ∂P := by
    rw [complexVar_def, hZ.2.1]
    congr 1; ext ω; simp [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
  rw [hcv, integral_add hre2 him2]
  have hre0 : ∫ ω, (Z ω).re ∂P = 0 := by
    simpa [hZ.2.1] using (integral_re hintZ)
  have him0 : ∫ ω, (Z ω).im ∂P = 0 := by
    simpa [hZ.2.1] using (integral_im hintZ)
  have hv_re : Var[fun ω ↦ (Z ω).re; P] = ∫ ω, (Z ω).re ^ 2 ∂P := by
    rw [variance_eq_sub hre, hre0]; simp
  have hv_im : Var[fun ω ↦ (Z ω).im; P] = ∫ ω, (Z ω).im ^ 2 ∂P := by
    rw [variance_eq_sub him, him0]; simp
  linarith [hZ.variance_re_eq_im]

/-! ### 3. Standard Complex Normal Law and Confidence Regions -/

/-- Rotation invariance of `stdComplexGaussianMeasure` under unit-modulus multiplication. -/
theorem map_mul_stdComplexGaussianMeasure {u : ℂ} (hu : ‖u‖ = 1) :
    stdComplexGaussianMeasure.map (fun z : ℂ ↦ u * z) = stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def,
    Measure.map_map (by fun_prop : Measurable (fun z : ℂ ↦ u * z))
      (continuous_apply 0).measurable]
  have hrot := TauCeti.Probability.properComplexGaussianMeasure_centered_rotation
    (1 : Matrix (Fin 1) (Fin 1) ℂ) hu
  have hcomm : ((fun z : ℂ ↦ u * z) ∘ fun z : Fin 1 → ℂ ↦ z 0) =
      (fun z : Fin 1 → ℂ ↦ z 0) ∘ (fun z : Fin 1 → ℂ ↦ u • z) := rfl
  rw [hcomm, ← Measure.map_map (continuous_apply 0).measurable
    (by fun_prop : Measurable (fun z : Fin 1 → ℂ ↦ u • z)), hrot]

/-- A complex random variable `Z` is standard complex normal if `Re Z` and `Im Z` are
independent and both obey `N(0, 1 / 2)`. -/
@[nolint defsWithUnderscore]
def IsStdComplexNormal {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) : Prop :=
  IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) P ∧
    HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 (1 / 2)) P ∧
      HasLaw (fun ω ↦ (Z ω).im) (gaussianReal 0 (1 / 2)) P

theorem isStdComplexNormal_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    IsStdComplexNormal Z P =
      (IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) P ∧
        HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 (1 / 2)) P ∧
          HasLaw (fun ω ↦ (Z ω).im) (gaussianReal 0 (1 / 2)) P) := by rfl

@[simp, grind =]
theorem isStdComplexNormal_iff {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    IsStdComplexNormal Z P ↔
      IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) P ∧
        HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 (1 / 2)) P ∧
          HasLaw (fun ω ↦ (Z ω).im) (gaussianReal 0 (1 / 2)) P := by rfl

/-- Equivalence between `IsStdComplexNormal Z P` and
`HasLaw Z stdComplexGaussianMeasure P`. -/
theorem isStdComplexNormal_iff_hasLaw_stdComplexGaussianMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] :
    IsStdComplexNormal Z P ↔ HasLaw Z stdComplexGaussianMeasure P := by
  have hmep : (⇑Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) = fun z : ℂ ↦ (z.re, z.im) :=
    funext Complex.measurableEquivRealProd_apply
  have h2 : (2⁻¹ : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; norm_num
  constructor
  · rintro ⟨hind, hre, him⟩
    have hprod : HasLaw (fun ω ↦ ((Z ω).re, (Z ω).im))
        ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P :=
      hind.hasLaw_prod hre him
    have hZ_meas : AEMeasurable Z P := by
      have heq : Z = fun ω ↦ Complex.measurableEquivRealProd.symm ((Z ω).re, (Z ω).im) := by
        ext ω; simp [Complex.measurableEquivRealProd_symm_apply]
      rw [heq]
      exact Complex.measurableEquivRealProd.symm.measurable.comp_aemeasurable hprod.aemeasurable
    refine ⟨hZ_meas, ?_⟩
    apply MeasurableEquiv.map_measurableEquiv_injective Complex.measurableEquivRealProd
    rw [AEMeasurable.map_map_of_aemeasurable
      Complex.measurableEquivRealProd.measurable.aemeasurable hZ_meas,
      hmep, map_re_im_stdComplexGaussianMeasure, h2]
    exact hprod.map_eq
  · intro hZ
    have hpair : HasLaw (fun ω ↦ ((Z ω).re, (Z ω).im))
        ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P := by
      refine ⟨(Complex.continuous_re.prodMk Complex.continuous_im).measurable.comp_aemeasurable
        hZ.aemeasurable, ?_⟩
      have hcomp : (fun ω ↦ ((Z ω).re, (Z ω).im)) = (fun z : ℂ ↦ (z.re, z.im)) ∘ Z := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        (Complex.continuous_re.prodMk Complex.continuous_im).measurable.aemeasurable
        hZ.aemeasurable, hZ.map_eq, map_re_im_stdComplexGaussianMeasure, h2]
    have hre : HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 (1 / 2)) P := by
      refine ⟨Complex.continuous_re.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
      have hcomp : (fun ω ↦ (Z ω).re) = Prod.fst ∘ fun ω ↦ ((Z ω).re, (Z ω).im) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        hpair.aemeasurable, hpair.map_eq, Measure.map_fst_prod]
      simp
    have him : HasLaw (fun ω ↦ (Z ω).im) (gaussianReal 0 (1 / 2)) P := by
      refine ⟨Complex.continuous_im.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
      have hcomp : (fun ω ↦ (Z ω).im) = Prod.snd ∘ fun ω ↦ ((Z ω).re, (Z ω).im) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        hpair.aemeasurable, hpair.map_eq, Measure.map_snd_prod]
      simp
    have hind : IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hre.aemeasurable him.aemeasurable]
      rw [hpair.map_eq, hre.map_eq, him.map_eq]
    exact ⟨hind, hre, him⟩

/-- The identity on `ℂ` is standard complex normal under `stdComplexGaussianMeasure`. -/
theorem isStdComplexNormal_id : IsStdComplexNormal (id : ℂ → ℂ) stdComplexGaussianMeasure :=
  isStdComplexNormal_iff_hasLaw_stdComplexGaussianMeasure.mpr HasLaw.id

/-- Closed confidence square `Q(p, r) = [Re p - r, Re p + r] + i [Im p - r, Im p + r]` in `ℂ`. -/
@[nolint defsWithUnderscore]
def confidenceSquare (p : ℂ) (r : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc (p.re - r) (p.re + r) ∧ z.im ∈ Set.Icc (p.im - r) (p.im + r)}

theorem confidenceSquare_def (p : ℂ) (r : ℝ) :
    confidenceSquare p r =
      {z : ℂ | z.re ∈ Set.Icc (p.re - r) (p.re + r) ∧ z.im ∈ Set.Icc (p.im - r) (p.im + r)} :=
  by rfl

@[simp, grind =]
theorem mem_confidenceSquare_iff {p z : ℂ} {r : ℝ} :
    z ∈ confidenceSquare p r ↔
      z.re ∈ Set.Icc (p.re - r) (p.re + r) ∧ z.im ∈ Set.Icc (p.im - r) (p.im + r) := by rfl

/-! ### 4. Sample Order-Statistic Median -/

/-- The `(⌊N / 2⌋ + 1)`-th order statistic `X^{(⌊N / 2⌋ + 1)}` (built on `TauCeti.orderStatistic`),
totalized to `0` at `N = 0`. -/
@[nolint defsWithUnderscore]
def orderStatMedian (N : ℕ) (X : ℕ → ℝ) : ℝ :=
  if hN : 0 < N then TauCeti.orderStatistic ⟨N / 2, Nat.div_lt_self hN one_lt_two⟩
    (fun j : Fin N ↦ X j)
  else 0

theorem orderStatMedian_def (N : ℕ) (X : ℕ → ℝ) :
    orderStatMedian N X =
      if hN : 0 < N then TauCeti.orderStatistic ⟨N / 2, Nat.div_lt_self hN one_lt_two⟩
        (fun j : Fin N ↦ X j)
      else 0 := by rfl

theorem orderStatMedian_of_pos {N : ℕ} (hN : 0 < N) (X : ℕ → ℝ) :
    orderStatMedian N X =
      TauCeti.orderStatistic ⟨N / 2, Nat.div_lt_self hN one_lt_two⟩ (fun j : Fin N ↦ X j) := by
  simp [orderStatMedian_def, hN]

/-- When `0 < N`, `orderStatMedian N X` equals one of the sample values `X j` (`j < N`). -/
theorem orderStatMedian_mem_range {N : ℕ} (hN : 0 < N) (X : ℕ → ℝ) :
    ∃ j : Fin N, X j = orderStatMedian N X := by
  rw [orderStatMedian_of_pos hN]
  let idx : Fin N := Tuple.sort (fun j : Fin N ↦ X j) ⟨N / 2, Nat.div_lt_self hN one_lt_two⟩
  refine ⟨idx, ?_⟩
  exact (TauCeti.orderStatistic_def ⟨N / 2, Nat.div_lt_self hN one_lt_two⟩
    (fun j : Fin N ↦ X j)).symm

@[fun_prop]
theorem measurable_orderStatMedian {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {X : ℕ → Ω → ℝ} (hX : ∀ j < N, Measurable (X j)) :
    Measurable (fun ω ↦ orderStatMedian N (fun j ↦ X j ω)) := by
  by_cases hN : 0 < N
  · simp_rw [orderStatMedian_of_pos hN]
    exact (TauCeti.measurable_orderStatistic _).comp
      (Measurable.of_eval fun j : Fin N ↦ hX j j.isLt)
  · simp [orderStatMedian_def, hN, measurable_const]

end Papers.arxiv_2104_06124

end
