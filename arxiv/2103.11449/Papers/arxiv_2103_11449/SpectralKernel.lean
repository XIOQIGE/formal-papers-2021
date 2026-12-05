module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.StokesOseenExterior.DyadicMultiplier
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Spectral Covariance Kernel and Angular-Frequency Multiplier `S_m`

Analytic foundations for the stochastic process constructions in Daniel Alpay, Paula Cerejeiras,
and Uwe Kähler, *Generalized Grassmann algebras and applications to stochastic processes*,
`arXiv:2103.11449`.

This module develops the spectral covariance kernel $K_\sigma(t, s)$, the angular-frequency
$L^2$ Fourier transform $\widehat{f}(u) = \int_{\mathbb{R}} e^{-i u x} f(x)\,dx$ rescaled from
Mathlib's unitary Fourier transform `𝓕`, and the unbounded spectral multiplier operator $S_m$ on
`Lp ℂ 2 (volume : Measure ℝ)`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11449.fourierDiffQuot`: the continuous Fourier factor
  $(e^{-i u t} - 1)/(-i u) = \int_0^t e^{-i u x}\,dx$, with uniform and decay bounds.
- `Papers.arxiv_2103_11449.covarianceKernel`: the spectral covariance kernel $K_\sigma(t, s)$
  (``), with integrability, Hermitian symmetry, and positive semidefiniteness under
  ``.
- `Papers.arxiv_2103_11449.angularFourierLp` and
  `Papers.arxiv_2103_11449.angularFourierInvLp`: the angular-frequency Fourier transform and
  its inverse on `Lp ℂ 2 volume`, with Plancherel identities and $L^1 \cap L^2$ integral formulas.
- `Papers.arxiv_2103_11449.inDomSm` and `Papers.arxiv_2103_11449.spectralMultiplier`: the
  unbounded spectral multiplier operator $S_m$ (``) on `Lp ℂ 2 volume`, with its
  Plancherel inner-product formula and symmetry on `inDomSm`.
-/

public section

namespace Papers.arxiv_2103_11449

open MeasureTheory Complex Real Set Filter
open scoped FourierTransform InnerProductSpace ENNReal Topology ComplexConjugate

/-! ## Section 1: Spectral Covariance Kernel `K_σ(t, s)` -/

/-- The angular-frequency Fourier factor `φ_t(u) = (e^{-i u t} - 1) / (-i u)` for `u ≠ 0` and `t`
at `u = 0`, which equals `∫ x in 0..t, exp (-I * u * x)` for every `t, u : ℝ`. -/
noncomputable def fourierDiffQuot (t u : ℝ) : ℂ :=
  if u = 0 then (t : ℂ) else (Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ)) - 1) / (-Complex.I * u)

/-- Unapplied definitional equation for `fourierDiffQuot`. -/
theorem fourierDiffQuot_def :
    fourierDiffQuot = fun t u : ℝ ↦
      if u = 0 then (t : ℂ)
      else (Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ)) - 1) / (-Complex.I * u) := by
  ext t u; rfl

/-- Evaluation of `fourierDiffQuot` at `u = 0`. -/
@[simp]
theorem fourierDiffQuot_zero (t : ℝ) : fourierDiffQuot t 0 = (t : ℂ) := by
  simp [fourierDiffQuot]

/-- Evaluation of `fourierDiffQuot` at `u ≠ 0`. -/
@[simp]
theorem fourierDiffQuot_of_ne_zero (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    fourierDiffQuot t u =
      (Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ)) - 1) / (-Complex.I * u) := by
  simp [fourierDiffQuot, hu]

/-- Evaluation of `fourierDiffQuot` at `t = 0`. -/
@[simp]
theorem fourierDiffQuot_zero_left (u : ℝ) : fourierDiffQuot 0 u = 0 := by
  by_cases hu : u = 0 <;> simp [fourierDiffQuot, hu]

/-- Product of conjugate and direct `fourierDiffQuot` for `u ≠ 0` equals the kernel integrand
`(e^{i u t} - 1) (e^{-i u s} - 1) / u^2`. -/
theorem conj_fourierDiffQuot_mul (t s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    conj (fourierDiffQuot t u) * fourierDiffQuot s u =
      (Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) - 1) *
        (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1) / (u : ℂ) ^ 2 := by
  rw [fourierDiffQuot_of_ne_zero t hu, fourierDiffQuot_of_ne_zero s hu]
  have hconj_exp :
      conj (Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_assoc]
  rw [map_div₀, map_sub, hconj_exp, map_one, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal]
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu
  field_simp [hu', Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact integral formula: `fourierDiffQuot t u = ∫ x in 0..t, exp (-I * u * x)`. -/
theorem fourierDiffQuot_eq_intervalIntegral (t u : ℝ) :
    fourierDiffQuot t u = ∫ x in (0 : ℝ)..t, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) := by
  by_cases hu : u = 0
  · subst hu
    simp [fourierDiffQuot]
  · rw [fourierDiffQuot_of_ne_zero t hu]
    have hcoeff : (-Complex.I * (u : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hu)
    let F : ℝ → ℂ := fun x ↦
      Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) / (-Complex.I * (u : ℂ))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt F (Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ (-Complex.I * (u : ℂ)) * (y : ℂ))
          (-Complex.I * (u : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (u : ℂ))
      have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (y : ℂ)))
          (Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * (-Complex.I * (u : ℂ))) x :=
        hlin.cexp
      have hdiv := hexp.div_const (-Complex.I * (u : ℂ))
      have hsimp :
          Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * (-Complex.I * (u : ℂ)) /
              (-Complex.I * (u : ℂ)) =
            Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) :=
        mul_div_cancel_right₀ _ hcoeff
      rwa [hsimp] at hdiv
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F, sub_div]

/-- Continuity of `u ↦ fourierDiffQuot t u` on `ℝ`. -/
theorem continuous_fourierDiffQuot (t : ℝ) : Continuous (fourierDiffQuot t) := by
  have hcont_joint : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) := by fun_prop
  have heq : fourierDiffQuot t =
      fun u : ℝ ↦ ∫ x in (0 : ℝ)..t, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) :=
    funext (fourierDiffQuot_eq_intervalIntegral t)
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_joint 0 t

/-- Elementary bound `‖exp (I * θ) - 1‖ ≤ |θ|` for real `θ`. -/
private theorem norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ∫ x in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (x : ℂ)) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) θ,
        HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
      simpa [mul_comm] using hlin.cexp
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.I * Complex.exp (Complex.I * (x : ℂ))) volume 0 θ :=
      Continuous.intervalIntegrable (by fun_prop) 0 θ
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  rw [h1]
  have hnorm : ∀ x ∈ Set.uIoc (0 : ℝ) θ,
      ‖Complex.I * Complex.exp (Complex.I * (x : ℂ))‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) hnorm

/-- Uniform pointwise bound `‖fourierDiffQuot t u‖ ≤ |t|`. -/
theorem norm_fourierDiffQuot_le_abs (t u : ℝ) : ‖fourierDiffQuot t u‖ ≤ |t| := by
  by_cases hu : u = 0
  · subst hu; simp [fourierDiffQuot]
  · rw [fourierDiffQuot_of_ne_zero t hu, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ)) - 1‖ ≤ |-(u * t)| := by
      have heq : -Complex.I * (u : ℂ) * (t : ℂ) = Complex.I * ((-(u * t) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq]
      exact norm_exp_I_mul_sub_one_le (-(u * t))
    rw [abs_neg, abs_mul] at hnum
    exact (div_le_iff₀ (abs_pos.2 hu)).2 (by linarith [hnum])

/-- Decay bound `‖fourierDiffQuot t u‖ ≤ 2 / |u|` for `u ≠ 0`. -/
theorem norm_fourierDiffQuot_le_two_div (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ‖fourierDiffQuot t u‖ ≤ 2 / |u| := by
  rw [fourierDiffQuot_of_ne_zero t hu, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  gcongr
  calc ‖Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ)) - 1‖
      ≤ ‖Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        have heq : -Complex.I * (u : ℂ) * (t : ℂ) = ((-(u * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

/-- Combined `(u^2 + 1)⁻¹` domination bound for `‖fourierDiffQuot t u‖ ^ 2`. -/
theorem norm_fourierDiffQuot_sq_le (t u : ℝ) :
    ‖fourierDiffQuot t u‖ ^ 2 ≤ (2 * t ^ 2 + 8) * (u ^ 2 + 1)⁻¹ := by
  have hpos : 0 < u ^ 2 + 1 := by positivity
  rw [le_mul_inv_iff₀ hpos]
  by_cases hu : |u| ≤ 1
  · have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.1 hu]
    have h1 : ‖fourierDiffQuot t u‖ ^ 2 ≤ t ^ 2 := by
      calc ‖fourierDiffQuot t u‖ ^ 2 ≤ |t| ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_fourierDiffQuot_le_abs t u) 2
        _ = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg t]
  · push Not at hu
    have hne : u ≠ 0 := by intro h; subst h; norm_num at hu
    have hu2 : 1 < u ^ 2 := by
      have h : (1 : ℝ) ^ 2 < |u| ^ 2 := sq_lt_sq' (by linarith) hu
      simpa [sq_abs] using h
    have h2 : ‖fourierDiffQuot t u‖ ^ 2 ≤ 4 / u ^ 2 := by
      calc ‖fourierDiffQuot t u‖ ^ 2 ≤ (2 / |u|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_fourierDiffQuot_le_two_div t hne) 2
        _ = 4 / u ^ 2 := by rw [div_pow, sq_abs]; norm_num
    have hmul : ‖fourierDiffQuot t u‖ ^ 2 * u ^ 2 ≤ 4 := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hne)] at this
    have hmul1 : ‖fourierDiffQuot t u‖ ^ 2 ≤ 4 :=
      h2.trans (div_le_self (by norm_num) hu2.le)
    nlinarith [sq_nonneg t]

/-- Combined `(u^2 + 1)⁻¹` domination bound for the product `conj (φ_t u) * φ_s u`. -/
theorem norm_conj_fourierDiffQuot_mul_le (t s u : ℝ) :
    ‖conj (fourierDiffQuot t u) * fourierDiffQuot s u‖ ≤
      (t ^ 2 + s ^ 2 + 8) * (u ^ 2 + 1)⁻¹ := by
  rw [norm_mul, Complex.norm_conj]
  have hcs : ‖fourierDiffQuot t u‖ * ‖fourierDiffQuot s u‖ ≤
      (‖fourierDiffQuot t u‖ ^ 2 + ‖fourierDiffQuot s u‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖fourierDiffQuot t u‖ - ‖fourierDiffQuot s u‖)]
  linarith [norm_fourierDiffQuot_sq_le t u, norm_fourierDiffQuot_sq_le s u]

/-- The spectral covariance kernel `K_μ(t, s) = ∫ conj (φ_t u) * φ_s u ∂μ` (``).
For `u ≠ 0`, the integrand is `(e^{i u t} - 1)(e^{-i u s} - 1) / u^2`, extended continuously at
`u = 0` by `t * s`. -/
noncomputable def covarianceKernel (μ : Measure ℝ) (t s : ℝ) : ℂ :=
  ∫ u : ℝ, conj (fourierDiffQuot t u) * fourierDiffQuot s u ∂μ

/-- Unapplied definitional equation for `covarianceKernel`. -/
theorem covarianceKernel_def :
    covarianceKernel = fun (μ : Measure ℝ) (t s : ℝ) ↦
      ∫ u : ℝ, conj (fourierDiffQuot t u) * fourierDiffQuot s u ∂μ := by
  ext μ t s; rfl

/-- Pointwise evaluation of `covarianceKernel`. -/
@[simp]
theorem covarianceKernel_apply (μ : Measure ℝ) (t s : ℝ) :
    covarianceKernel μ t s = ∫ u : ℝ, conj (fourierDiffQuot t u) * fourierDiffQuot s u ∂μ := by
  rfl

/-- Integrability of the covariance kernel integrand under ``:
`∫ (u^2 + 1)⁻¹ dμ(u) < ∞`. -/
theorem integrable_covarianceKernel_integrand {μ : Measure ℝ}
    (hμ : Integrable (fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) μ) (t s : ℝ) :
    Integrable (fun u : ℝ ↦ conj (fourierDiffQuot t u) * fourierDiffQuot s u) μ := by
  refine (hμ.const_mul (t ^ 2 + s ^ 2 + 8)).mono' ?_ ?_
  · exact ((Complex.continuous_conj.comp (continuous_fourierDiffQuot t)).mul
      (continuous_fourierDiffQuot s)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_conj_fourierDiffQuot_mul_le t s)

/-- Integrability of the literal `(e^{i u t} - 1)(e^{-i u s} - 1) / u^2` integrand under
``. -/
theorem integrable_covarianceKernel_raw_integrand {μ : Measure ℝ}
    (hμ : Integrable (fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) μ) (t s : ℝ) :
    Integrable (fun u : ℝ ↦
      (Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) - 1) *
        (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1) / (u : ℂ) ^ 2) μ := by
  refine (hμ.const_mul (t ^ 2 + s ^ 2 + 8)).mono' ?_ ?_
  · exact (Continuous.measurable (by fun_prop) |>.div
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    by_cases hu : u = 0
    · subst hu
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, norm_zero]
      positivity
    · rw [← conj_fourierDiffQuot_mul t s hu]
      exact norm_conj_fourierDiffQuot_mul_le t s u

/-- When `μ {0} = 0`, `covarianceKernel μ t s` equals the literal integral
`∫ (e^{i u t} - 1)(e^{-i u s} - 1) / u^2 ∂μ`. -/
theorem covarianceKernel_eq_integral_div_sq {μ : Measure ℝ} (h0 : μ {0} = 0) (t s : ℝ) :
    covarianceKernel μ t s =
      ∫ u : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) - 1) *
        (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1) / (u : ℂ) ^ 2 ∂μ := by
  rw [covarianceKernel_apply]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ u ∂μ, u ≠ 0 := by rw [ae_iff]; simpa using h0
  filter_upwards [hne] with u hu
  exact conj_fourierDiffQuot_mul t s hu

/-- Hermitian symmetry of the spectral covariance kernel: `conj (K_μ(t, s)) = K_μ(s, t)`. -/
theorem covarianceKernel_conj_symm (μ : Measure ℝ) (t s : ℝ) :
    conj (covarianceKernel μ t s) = covarianceKernel μ s t := by
  rw [covarianceKernel_apply, covarianceKernel_apply, ← integral_conj]
  congr 1 with u
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Positive semidefiniteness of `covarianceKernel μ` on any finite collection of time points
under ``: `∑ i, ∑ j, conj (c i) * c j * K_μ(t i, t j)` is real and nonnegative. -/
theorem covarianceKernel_quadForm_nonneg {μ : Measure ℝ}
    (hμ : Integrable (fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) μ) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (t : ι → ℝ) :
    0 ≤ (∑ i : ι, ∑ j : ι, conj (c i) * c j * covarianceKernel μ (t i) (t j)).re ∧
    (∑ i : ι, ∑ j : ι, conj (c i) * c j * covarianceKernel μ (t i) (t j)).im = 0 := by
  have hint : ∀ i j : ι, Integrable
      (fun u : ℝ ↦ conj (c i) * c j * (conj (fourierDiffQuot (t i) u) *
        fourierDiffQuot (t j) u)) μ := fun i j ↦
    (integrable_covarianceKernel_integrand hμ (t i) (t j)).const_mul _
  have hsum_eq :
      ∑ i : ι, ∑ j : ι, conj (c i) * c j * covarianceKernel μ (t i) (t j) =
        ∫ u : ℝ, ((‖∑ i : ι, c i * fourierDiffQuot (t i) u‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    have h1 : ∀ i j : ι,
        conj (c i) * c j * covarianceKernel μ (t i) (t j) =
          ∫ u : ℝ, conj (c i) * c j *
            (conj (fourierDiffQuot (t i) u) * fourierDiffQuot (t j) u) ∂μ := fun i j ↦ by
      rw [covarianceKernel_apply, ← integral_const_mul]
    simp_rw [h1]
    have hinner : ∀ i : ι,
        (∑ j : ι, ∫ u : ℝ, conj (c i) * c j *
            (conj (fourierDiffQuot (t i) u) * fourierDiffQuot (t j) u) ∂μ) =
          ∫ u : ℝ, ∑ j : ι, conj (c i) * c j *
            (conj (fourierDiffQuot (t i) u) * fourierDiffQuot (t j) u) ∂μ := fun i ↦
      (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    simp_rw [hinner]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    congr 1 with u
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
    simp only [map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq, integral_complex_ofReal]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact integral_nonneg fun u ↦ sq_nonneg _

open scoped ComplexOrder in
/-- Positive semidefiniteness of the Gram matrix `(K_μ(t i, t j))_{i, j}` for any index type. -/
theorem covarianceKernel_posSemidef {μ : Measure ℝ}
    (hμ : Integrable (fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) μ) {ι : Type*}
    (t : ι → ℝ) :
    Matrix.PosSemidef (Matrix.of fun i j : ι ↦ covarianceKernel μ (t i) (t j)) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_def]
    exact covarianceKernel_conj_symm μ (t j) (t i)
  · have hq :=
      covarianceKernel_quadForm_nonneg hμ (fun i : x.support ↦ x i) (fun i : x.support ↦ t i)
    have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * (Matrix.of fun i j : ι ↦ covarianceKernel μ (t i) (t j)) i j * xj) =
          ∑ i : x.support, ∑ j : x.support,
            conj (x i) * x j * covarianceKernel μ (t i) (t j) := by
      simp only [Finsupp.sum, Matrix.of_apply, star_def]
      rw [← Finset.sum_attach x.support, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_attach x.support, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, Complex.nonneg_iff]
    exact ⟨hq.1, hq.2.symm⟩

/-! ## Section 2: Angular Fourier Transform and Unbounded Spectral Multiplier `S_m` -/

/-- Positive constant `2π` used in rescaling Mathlib's unitary `𝓕` to angular frequency. -/
private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- The angular Fourier transform on `Lp ℂ 2 volume`, corresponding to
`f̂(u) = ∫ x, exp (-I * u * x) * f x` on `L¹ ∩ L²`. Defined via rescaling Mathlib's unitary
Plancherel transform `𝓕` by `1 / (2π)`: `angularFourierLp f u = (𝓕 f) (u / (2π))` a.e. -/
noncomputable def angularFourierLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) two_pi_pos (𝓕 f)

/-- Almost-everywhere pointwise formula relating `angularFourierLp f` to Mathlib's `𝓕 f`:
`angularFourierLp f u = (𝓕 f) (u / (2π))` for a.e. `u : ℝ`. -/
theorem coeFn_angularFourierLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (angularFourierLp f : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (u / (2 * Real.pi)) := by
  unfold angularFourierLp
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
      (Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) two_pi_pos (𝓕 f)),
    Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) (p := 2) two_pi_pos (𝓕 f)] with u h1 h2
  rw [h1, Pi.smul_apply, h2]
  have hpow : (2 * Real.pi) ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, Real.rpow_neg two_pi_pos.le,
      Real.sqrt_eq_rpow]
  rw [hpow, Complex.real_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 two_pi_pos), Complex.ofReal_one, one_mul,
    div_eq_inv_mul]

/-- Plancherel inner-product identity for `angularFourierLp`:
`⟪angularFourierLp f, angularFourierLp g⟫_ℂ = (2π) * ⟪f, g⟫_ℂ`. -/
theorem inner_angularFourierLp (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪angularFourierLp f, angularFourierLp g⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ) * ⟪f, g⟫_ℂ := by
  have hinner_dil :
      ⟪Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) two_pi_pos (𝓕 f),
        Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) two_pi_pos (𝓕 g)⟫_ℂ =
        ⟪𝓕 f, 𝓕 g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hcongr :
        (fun u : ℝ ↦
            ⟪(Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) two_pi_pos (𝓕 f) : ℝ → ℂ) u,
              (Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) two_pi_pos (𝓕 g) : ℝ → ℂ)
                u⟫_ℂ) =ᵐ[volume]
          fun u : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ⟪((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u),
              ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u)⟫_ℂ := by
      filter_upwards [Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) (p := 2) two_pi_pos (𝓕 f),
        Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) (p := 2) two_pi_pos (𝓕 g)] with u hf hg
      rw [hf, hg]
      have hpow : (2 * Real.pi) ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) =
          (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, Real.rpow_neg two_pi_pos.le,
          Real.sqrt_eq_rpow]
      rw [hpow, smul_eq_mul, Complex.real_smul, Complex.real_smul, RCLike.inner_apply,
        RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hinv : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt two_pi_pos.le, Complex.ofReal_inv]
      calc (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
              ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u) *
            ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
              conj (((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u)))
          = ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)) *
            (((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u) *
              conj (((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u))) := by
              ring
        _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u) *
              conj (((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * u))) := by
              rw [hinv]
    rw [integral_congr_ae hcongr, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun y : ℝ ↦ ⟪((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) y,
          ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) y⟫_ℂ)
        (2 * Real.pi)⁻¹]
    rw [inv_inv, abs_of_pos two_pi_pos, Complex.real_smul, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 two_pi_pos.ne'), one_mul]
  unfold angularFourierLp
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hinner_dil, Lp.inner_fourier_eq,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pi_pos.le]

/-- Plancherel identity in the paper's normalization:
`⟪f, g⟫_ℂ = (2π)⁻¹ * ⟪angularFourierLp f, angularFourierLp g⟫_ℂ`. -/
theorem inner_eq_inv_two_pi_mul_inner_angularFourierLp (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪f, g⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ⟪angularFourierLp f, angularFourierLp g⟫_ℂ := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_pos.ne'
  rw [inner_angularFourierLp, inv_mul_cancel_left₀ hpi]

/-- On `L¹ ∩ L²`, `angularFourierLp` agrees a.e. with the classical integral
`u ↦ ∫ x, exp (-I * u * x) * f x`. -/
theorem coeFn_angularFourierLp_toLp {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (angularFourierLp (hf₂.toLp f) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * f x := by
  have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ u / (2 * Real.pi)) volume volume := by
    simpa [div_eq_inv_mul, smul_eq_mul] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero two_pi_pos.ne')
  have h1 := coeFn_angularFourierLp (hf₂.toLp f)
  have h2 := hqmp.ae_eq_comp (hf.coeFn_fourier_toLp hf₂)
  filter_upwards [h1, h2] with u hu1 hu2
  simp only [Function.comp_apply] at hu2
  rw [hu1, hu2, Real.fourier_real_eq_integral_exp_smul]
  congr 1 with x
  have hexp : (((-2 * Real.pi * x * (u / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * (u : ℂ) * (x : ℂ) := by
    have hmul : -2 * Real.pi * x * (u / (2 * Real.pi)) = -(u * x) := by
      field_simp [two_pi_pos.ne']
    rw [hmul]; push_cast; ring
  rw [hexp, smul_eq_mul]

/-- The inverse angular Fourier transform on `Lp ℂ 2 volume`: maps `g` to `f` satisfying
`angularFourierLp f = g`. -/
noncomputable def angularFourierInvLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) •
    𝓕⁻ (Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi)⁻¹ (inv_pos.2 two_pi_pos) g)

/-- Real scalar multiplication commutes with `Measure.dilateLp` on `Lp ℂ 2`. -/
private lemma dilateLp_ofReal_smul (r : ℝ) (hr : 0 < r) (c : ℝ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Measure.dilateLp (volume : Measure ℝ) 2 r hr ((c : ℂ) • g) =
      (c : ℂ) • Measure.dilateLp (volume : Measure ℝ) 2 r hr g := by
  have h1 : (c : ℂ) • g = c • g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (c : ℂ) g, Lp.coeFn_smul c g] with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have h2 : (c : ℂ) • Measure.dilateLp (volume : Measure ℝ) 2 r hr g =
      c • Measure.dilateLp (volume : Measure ℝ) 2 r hr g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (c : ℂ) (Measure.dilateLp (volume : Measure ℝ) 2 r hr g),
      Lp.coeFn_smul c (Measure.dilateLp (volume : Measure ℝ) 2 r hr g)] with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [h1, h2, map_smul]

/-- Left inverse identity: `angularFourierLp (angularFourierInvLp g) = g`. -/
@[simp]
theorem angularFourierLp_angularFourierInvLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierLp (angularFourierInvLp g) = g := by
  unfold angularFourierLp angularFourierInvLp
  rw [FourierTransform.fourier_smul, FourierInvPair.fourier_fourierInv_eq,
    dilateLp_ofReal_smul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 two_pi_pos), Complex.ofReal_one, one_smul]
  have hsymm := Measure.dilateLp_symm (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2) two_pi_pos
  rw [← hsymm]
  exact (Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) two_pi_pos).apply_symm_apply g

/-- Right inverse identity: `angularFourierInvLp (angularFourierLp f) = f`. -/
@[simp]
theorem angularFourierInvLp_angularFourierLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierInvLp (angularFourierLp f) = f := by
  unfold angularFourierLp angularFourierInvLp
  rw [dilateLp_ofReal_smul]
  have hsymm := Measure.dilateLp_symm (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2) two_pi_pos
  rw [← hsymm, LinearIsometryEquiv.symm_apply_apply, FourierInvSMul.fourierInv_smul,
    FourierPair.fourierInv_fourier_eq, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 two_pi_pos), Complex.ofReal_one, one_smul]

/-- On `L¹ ∩ L²`, `angularFourierInvLp` agrees a.e. with the classical inverse Fourier integral
`x ↦ (2π)⁻¹ * ∫ u, exp (I * u * x) * g u`. -/
theorem coeFn_angularFourierInvLp_toLp {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    (angularFourierInvLp (hg₂.toLp g) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * g u := by
  let c : ℝ := Real.sqrt (2 * Real.pi)
  have hc : 0 < c := Real.sqrt_pos.2 two_pi_pos
  have hqmp : QuasiMeasurePreserving (fun w : ℝ ↦ (2 * Real.pi) * w) volume volume := by
    simpa [smul_eq_mul] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_pi_pos.ne'
  let hfun : ℝ → ℂ := fun w ↦ (c : ℂ) * g (2 * Real.pi * w)
  have hh_int : Integrable hfun := by
    simpa [hfun] using (hg.comp_mul_left' two_pi_pos.ne').const_mul (c : ℂ)
  have hh_memLp : MemLp hfun 2 := by
    have hcomp : MemLp (fun w : ℝ ↦ g (2 * Real.pi * w)) 2 := by
      have heq := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure ℝ)) g
        (inv_ne_zero two_pi_pos.ne') 2
      rw [inv_inv] at heq
      have hlt : eLpNorm (fun w : ℝ ↦ g (2 * Real.pi * w)) 2 volume < ∞ := by
        have hlt' : eLpNorm (fun w : ℝ ↦ g ((2 * Real.pi) • w)) 2 volume < ∞ := by
          rw [heq]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg₂.eLpNorm_lt_top
        simpa [smul_eq_mul] using hlt'
      exact hlt
    exact hcomp.const_mul (c : ℂ)
  have hdil_eq :
      Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi)⁻¹ (inv_pos.2 two_pi_pos) (hg₂.toLp g) =
        hh_memLp.toLp hfun := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) (p := 2)
        (inv_pos.2 two_pi_pos) (hg₂.toLp g),
      hqmp.ae_eq_comp hg₂.coeFn_toLp, hh_memLp.coeFn_toLp] with w hw1 hw2 hw3
    rw [hw1, hw3]
    have hpow : (2 * Real.pi)⁻¹ ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) = c := by
      rw [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat,
        Real.rpow_neg (inv_pos.2 two_pi_pos).le, Real.inv_rpow two_pi_pos.le, inv_inv,
        ← Real.sqrt_eq_rpow]
    rw [hpow, inv_inv, smul_eq_mul, Complex.real_smul]
    simpa [hfun, Function.comp_apply] using congrArg (fun z : ℂ ↦ (c : ℂ) * z) hw2
  unfold angularFourierInvLp
  rw [hdil_eq]
  filter_upwards [Lp.coeFn_smul (((c⁻¹ : ℝ) : ℂ)) (𝓕⁻ (hh_memLp.toLp hfun)),
    TauCeti.PDE.coeFn_fourierInv_toLp hh_int hh_memLp] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, Real.fourierInv_eq']
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * g u) (2 * Real.pi)
  have hrew :
      (∫ v : ℝ, Complex.exp (((2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • hfun v) =
        (c : ℂ) * ∫ v : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) *
          g (2 * Real.pi * v) := by
    rw [← integral_const_mul]
    congr 1 with v
    simp only [hfun, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hexp : (((2 * Real.pi * (x * v) : ℝ) : ℂ) * Complex.I) =
        Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ) := by
      push_cast; ring
    rw [hexp]; ring
  rw [hrew, hcomp, abs_of_pos (inv_pos.2 two_pi_pos), Complex.real_smul, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul, Complex.ofReal_inv]

/-- Domain of the unbounded spectral multiplier `S_m` (``):
`f ∈ dom(S_m)` iff `u ↦ m u * ‖angularFourierLp f u‖ ^ 2` is integrable on `ℝ`. -/
def inDomSm (m : ℝ → ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  Integrable (fun u : ℝ ↦ m u * ‖(angularFourierLp f : ℝ → ℂ) u‖ ^ 2) volume

/-- Unapplied definitional equation for `inDomSm`. -/
theorem inDomSm_def :
    inDomSm = fun (m : ℝ → ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) ↦
      Integrable (fun u : ℝ ↦ m u * ‖(angularFourierLp f : ℝ → ℂ) u‖ ^ 2) volume := by
  ext m f; rfl

/-- Characterization of `inDomSm`. -/
@[simp]
theorem inDomSm_iff (m : ℝ → ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    inDomSm m f ↔
      Integrable (fun u : ℝ ↦ m u * ‖(angularFourierLp f : ℝ → ℂ) u‖ ^ 2) volume := Iff.rfl

/-- If `m ≥ 0` is measurable and `f ∈ inDomSm m`, then `u ↦ √(m u) * angularFourierLp f u`
belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_sqrt_mul_angularFourierLp {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : inDomSm m f) :
    MemLp (fun u : ℝ ↦ ((Real.sqrt (m u) : ℝ) : ℂ) * (angularFourierLp f : ℝ → ℂ) u) 2
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((Real.sqrt (m u) : ℝ) : ℂ) * (angularFourierLp f : ℝ → ℂ) u) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp hm_meas)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (angularFourierLp f))
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine hf.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hm_nonneg u)]

/-- The unbounded spectral multiplier operator `S_m` (``), defined on `inDomSm m`
by `angularFourierLp (spectralMultiplier m ... f hf) u = √(m u) * angularFourierLp f u` a.e. -/
noncomputable def spectralMultiplier (m : ℝ → ℝ) (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u) (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : inDomSm m f) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  angularFourierInvLp ((memLp_sqrt_mul_angularFourierLp hm_meas hm_nonneg hf).toLp _)

/-- Definitional formula for `spectralMultiplier` via `angularFourierInvLp`. -/
theorem spectralMultiplier_eq {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : inDomSm m f) :
    spectralMultiplier m hm_meas hm_nonneg f hf =
      angularFourierInvLp ((memLp_sqrt_mul_angularFourierLp hm_meas hm_nonneg hf).toLp _) := by
  rfl

/-- Defining Fourier-side identity for `spectralMultiplier`:
`(angularFourierLp (S_m f)) u = √(m u) * (angularFourierLp f) u` for a.e. `u : ℝ`. -/
theorem coeFn_angularFourierLp_spectralMultiplier {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : inDomSm m f) :
    (angularFourierLp (spectralMultiplier m hm_meas hm_nonneg f hf) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ((Real.sqrt (m u) : ℝ) : ℂ) * (angularFourierLp f : ℝ → ℂ) u := by
  rw [spectralMultiplier_eq, angularFourierLp_angularFourierInvLp]
  exact (memLp_sqrt_mul_angularFourierLp hm_meas hm_nonneg hf).coeFn_toLp

/-- Plancherel inner product of two images of `S_m`:
`⟪S_m f, S_m g⟫_ℂ = (2π)⁻¹ * ∫ m(u) * conj (f̂ u) * ĝ u du`. -/
theorem inner_spectralMultiplier_spectralMultiplier {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u) {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : inDomSm m f) (hg : inDomSm m g) :
    ⟪spectralMultiplier m hm_meas hm_nonneg f hf,
      spectralMultiplier m hm_meas hm_nonneg g hg⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, ((m u : ℝ) : ℂ) *
          (conj ((angularFourierLp f : ℝ → ℂ) u) * (angularFourierLp g : ℝ → ℂ) u) := by
  rw [inner_eq_inv_two_pi_mul_inner_angularFourierLp, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_angularFourierLp_spectralMultiplier hm_meas hm_nonneg hf,
    coeFn_angularFourierLp_spectralMultiplier hm_meas hm_nonneg hg] with u hfu hgu
  rw [hfu, hgu, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (m u) : ℝ) : ℂ) * ((Real.sqrt (m u) : ℝ) : ℂ) = (m u : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hm_nonneg u)]
  calc ((Real.sqrt (m u) : ℝ) : ℂ) * (angularFourierLp g : ℝ → ℂ) u *
        (((Real.sqrt (m u) : ℝ) : ℂ) * conj ((angularFourierLp f : ℝ → ℂ) u))
      = (((Real.sqrt (m u) : ℝ) : ℂ) * ((Real.sqrt (m u) : ℝ) : ℂ)) *
          (conj ((angularFourierLp f : ℝ → ℂ) u) * (angularFourierLp g : ℝ → ℂ) u) := by ring
    _ = ((m u : ℝ) : ℂ) *
          (conj ((angularFourierLp f : ℝ → ℂ) u) * (angularFourierLp g : ℝ → ℂ) u) := by rw [hsq]

/-- Symmetry of the unbounded spectral multiplier `S_m` on `inDomSm m`:
`⟪f, S_m g⟫_ℂ = ⟪S_m f, g⟫_ℂ`. -/
theorem inner_spectralMultiplier_symm {m : ℝ → ℝ} (hm_meas : Measurable m)
    (hm_nonneg : ∀ u, 0 ≤ m u) {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : inDomSm m f) (hg : inDomSm m g) :
    ⟪f, spectralMultiplier m hm_meas hm_nonneg g hg⟫_ℂ =
      ⟪spectralMultiplier m hm_meas hm_nonneg f hf, g⟫_ℂ := by
  rw [inner_eq_inv_two_pi_mul_inner_angularFourierLp f,
    inner_eq_inv_two_pi_mul_inner_angularFourierLp _ g, L2.inner_def, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_angularFourierLp_spectralMultiplier hm_meas hm_nonneg hf,
    coeFn_angularFourierLp_spectralMultiplier hm_meas hm_nonneg hg] with u hfu hgu
  rw [hfu, hgu, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end Papers.arxiv_2103_11449
