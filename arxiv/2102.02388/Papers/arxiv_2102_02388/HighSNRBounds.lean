module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Michèle Wigger, "First- and
   Second-Moment Constrained Gaussian Channels", arXiv:2102.02388 (v1),
   https://arxiv.org/abs/2102.02388. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import Papers.arxiv_2102_02388.ChannelModel

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-SNR Capacity Lower and Upper Bounds and KKT Asymptotics

This module formalizes the non-asymptotic high-SNR lower and upper bounds and the KKT asymptotic
limit theorems for first- and second-moment constrained additive white Gaussian noise channels
(`arXiv:2102.02388v1`).

## Main declarations

* `Papers.arxiv_2102_02388.highSNRLowerDensity`,
  `Papers.arxiv_2102_02388.highSNRLowerMeasure`,
  `Papers.arxiv_2102_02388.toReal_diffEntropy_highSNRLowerMeasure`,
  `Papers.arxiv_2102_02388.toReal_diffEntropy_highSNRLowerMeasure_le_conv`,
  `Papers.arxiv_2102_02388.highSNR_lower_bound`,
  `Papers.arxiv_2102_02388.highSNR_lower_bound_sub`: truncated exponential-quadratic input
  density on $[0, A]$, moment evaluations, entropy-power inequality via Jensen's inequality on
  Gaussian convolution, and non-asymptotic capacity lower bounds.
* `Papers.arxiv_2102_02388.highSNRTailDensity`,
  `Papers.arxiv_2102_02388.highSNROutputUpperDensity`,
  `Papers.arxiv_2102_02388.integral_Iic_zero_gaussianPDFReal_mul_sq`,
  `Papers.arxiv_2102_02388.integral_compl_Icc_smoothedPDF_mul_neg_log_tailDensity`,
  `Papers.arxiv_2102_02388.integral_Icc_smoothedPDF_mul_id_le`,
  `Papers.arxiv_2102_02388.integral_Icc_smoothedPDF_mul_sq_le`: mixture output test density
  combining the truncated exponential-quadratic interior density with Gaussian tail densities,
  Gaussian tail cross-entropy bounds, and truncated output first- and second-moment bounds.
* `Papers.arxiv_2102_02388.highSNR_upper_bound`,
  `Papers.arxiv_2102_02388.limsup_channelCapacity_sub_log_le`,
  `Papers.arxiv_2102_02388.tendsto_channelCapacity_sub_log_of_kkt`,
  `Papers.arxiv_2102_02388.limsup_channelCapacity_sub_log_of_kkt`: non-asymptotic capacity
  upper bound, `limsup` upper bound, and exact `Tendsto` and `limsup` high-SNR limits under KKT
  primal feasibility and complementary slackness.

## Source correspondence

* Section V.A (`\label{eq:fX_star}`–`\label{eq:m2}` in `long_draft_v9_michele.tex`):
  `highSNRLowerDensity`, `highSNRLowerMeasure`, `toReal_diffEntropy_highSNRLowerMeasure`,
  `toReal_diffEntropy_highSNRLowerMeasure_le_conv`, `highSNR_lower_bound`,
  `highSNR_lower_bound_sub`.
* Section V.B (`\label{eq:fy}`–`\label{eq:u}`, including Lemma 2 `\label{eq:e207}` and Lemma 3
  `\label{eq:proof1}`–`\label{eq:proof2}` in `long_draft_v9_michele.tex`):
  `highSNRTailDensity`, `highSNROutputUpperDensity`,
  `integral_Iic_zero_gaussianPDFReal_mul_sq`, `integral_Iio_zero_gaussianPDFReal_mul_sq_var`,
  `integral_Ioi_gaussianPDFReal_mul_sq_var`,
  `integral_compl_Icc_smoothedPDF_mul_neg_log_tailDensity`,
  `integral_Icc_smoothedPDF_mul_id_le`, `integral_Icc_smoothedPDF_mul_sq_le`,
  `highSNR_upper_bound`, `limsup_channelCapacity_sub_log_le`,
  `tendsto_channelCapacity_sub_log_of_kkt`, `limsup_channelCapacity_sub_log_of_kkt`.

## Formalization Notes

* In `\label{eq:f1}` (`long_draft_v9_michele.tex`), the quadratic exponent is printed as
  $-\frac{\lambda_2}{A} y^2$, whereas the normalization $\zeta_0(\lambda_1, \lambda_2)$ and
  `\label{eq:first_step}` require $-\frac{\lambda_2}{A^2} y^2$; `highSNROutputUpperDensity` uses
  the repaired $-\frac{\lambda_2}{A^2} y^2$ exponent.
* In `\label{eq:proof1}`, the second displayed line omits the factor $1 / \sqrt{2\pi}$ on the
  constant term and omits the noise scale $\sigma$ (which is restored in
  `integral_Icc_smoothedPDF_mul_id_le`); in the intermediate upper bound,
  $\log(1 + A\zeta_0(\lambda_1, \lambda_2) / (2\pi e \sigma^2))$ omits the square root on
  $2\pi e \sigma^2$ (which cancels in `\label{eq:u}`).
* In `limsup_channelCapacity_sub_log_le`, strict positivity $0 < \alpha_1, \alpha_2$ (as in the
  main high-SNR theorem) ensures the normalized capacity is bounded below as $A \to \infty$ so
  the real-valued `limsup` avoids the degenerate `sInf Set.univ = 0` default at
  $\alpha_1 = 0$ or $\alpha_2 = 0$.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_02388

private lemma abs_add_nonneg_le {a b : ℝ} (hb : 0 ≤ b) : |a + b| ≤ |a| + b :=
  (abs_add_le a b).trans_eq (by rw [abs_of_nonneg hb])

private lemma integrable_sq_mul_gaussianPDFReal (x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y : ℝ ↦ y ^ 2 * gaussianPDFReal x v y) volume :=
  ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
    (memLp_id_gaussianReal (μ := x) (v := v) 2).integrable_sq).congr
    (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm]; rfl)

private lemma integrable_id_mul_gaussianPDFReal (x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y : ℝ ↦ y * gaussianPDFReal x v y) volume :=
  ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
    ((memLp_id_gaussianReal (μ := x) (v := v) 1).integrable le_rfl)).congr
    (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm]; rfl)

/-! ### High-SNR lower bound (Section V.A) -/

section LowerBound

/-- Truncated exponential-quadratic input probability density on `[0, A]`:
$f_X^*(x) = (A \zeta_0(\lambda_1, \lambda_2))^{-1}
\exp(-\frac{\lambda_1}{A} x - \frac{\lambda_2}{A^2} x^2) \mathbf{1}_{[0, A]}(x)$. -/
noncomputable def highSNRLowerDensity (l₁ l₂ A x : ℝ) : ℝ :=
  Set.indicator (Set.Icc 0 A)
    (fun t ↦ (A * zeta 0 l₁ l₂)⁻¹ * Real.exp (-(l₁ / A) * t - (l₂ / A ^ 2) * t ^ 2)) x

/-- Definitional unfolding of `highSNRLowerDensity`. -/
theorem highSNRLowerDensity_def (l₁ l₂ A x : ℝ) :
    highSNRLowerDensity l₁ l₂ A x = Set.indicator (Set.Icc 0 A)
      (fun t ↦ (A * zeta 0 l₁ l₂)⁻¹ * Real.exp (-(l₁ / A) * t - (l₂ / A ^ 2) * t ^ 2)) x := rfl

/-- `highSNRLowerDensity` is everywhere nonnegative. -/
theorem highSNRLowerDensity_nonneg (l₁ l₂ A x : ℝ) : 0 ≤ highSNRLowerDensity l₁ l₂ A x :=
  Set.indicator_nonneg (s := Set.Icc 0 A) (fun _ ht ↦
    mul_nonneg (inv_nonneg.mpr (mul_nonneg (ht.1.trans ht.2) (zeta_pos 0 l₁ l₂).le))
      (Real.exp_pos _).le) x

/-- Evaluation of `highSNRLowerDensity` inside `[0, A]`. -/
theorem highSNRLowerDensity_of_mem_Icc {l₁ l₂ A x : ℝ} (hx : x ∈ Set.Icc 0 A) :
    highSNRLowerDensity l₁ l₂ A x =
      (A * zeta 0 l₁ l₂)⁻¹ * Real.exp (-(l₁ / A) * x - (l₂ / A ^ 2) * x ^ 2) :=
  Set.indicator_of_mem hx _

/-- Evaluation of `highSNRLowerDensity` outside `[0, A]`. -/
theorem highSNRLowerDensity_of_notMem_Icc {l₁ l₂ A x : ℝ} (hx : x ∉ Set.Icc 0 A) :
    highSNRLowerDensity l₁ l₂ A x = 0 := Set.indicator_of_notMem hx _

private lemma measurable_highSNRLowerDensity (l₁ l₂ A : ℝ) :
    Measurable (highSNRLowerDensity l₁ l₂ A) :=
  (by fun_prop : Measurable fun t : ℝ ↦ (A * zeta 0 l₁ l₂)⁻¹ *
    Real.exp (-(l₁ / A) * t - (l₂ / A ^ 2) * t ^ 2)).indicator measurableSet_Icc

private lemma integrable_pow_mul_highSNRLowerDensity (k : ℕ) (l₁ l₂ A : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ k * highSNRLowerDensity l₁ l₂ A x) volume := by
  have hfun : (fun x : ℝ ↦ x ^ k * highSNRLowerDensity l₁ l₂ A x) =
      Set.indicator (Set.Icc 0 A) (fun x ↦ x ^ k *
        ((A * zeta 0 l₁ l₂)⁻¹ * Real.exp (-(l₁ / A) * x - (l₂ / A ^ 2) * x ^ 2))) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 A
    · rw [Set.indicator_of_mem hx, highSNRLowerDensity_of_mem_Icc hx]
    · rw [Set.indicator_of_notMem hx, highSNRLowerDensity_of_notMem_Icc hx, mul_zero]
  rw [hfun, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * ((A * zeta 0 l₁ l₂)⁻¹ *
    Real.exp (-(l₁ / A) * x - (l₂ / A ^ 2) * x ^ 2))).continuousOn.integrableOn_Icc

private lemma integral_pow_mul_highSNRLowerDensity (k : ℕ) {l₁ l₂ A : ℝ} (hA : 0 < A) :
    ∫ x : ℝ, x ^ k * highSNRLowerDensity l₁ l₂ A x = A ^ k * (zeta k l₁ l₂ / zeta 0 l₁ l₂) := by
  have hfun : (fun x : ℝ ↦ x ^ k * highSNRLowerDensity l₁ l₂ A x) =
      Set.indicator (Set.Icc 0 A) (fun x ↦
        (A * zeta 0 l₁ l₂)⁻¹ * (x ^ k * Real.exp (-(l₁ / A) * x - (l₂ / A ^ 2) * x ^ 2))) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 A
    · rw [Set.indicator_of_mem hx, highSNRLowerDensity_of_mem_Icc hx]; ring
    · rw [Set.indicator_of_notMem hx, highSNRLowerDensity_of_notMem_Icc hx, mul_zero]
  rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_deriv_smul_comp (a := (0 : ℝ)) (b := 1)
    (f := fun y : ℝ ↦ A * y) (f' := fun _ : ℝ ↦ A)
    (g := fun x : ℝ ↦ x ^ k * Real.exp (-(l₁ / A) * x - (l₂ / A ^ 2) * x ^ 2))
    (fun y _ ↦ by simpa using (hasDerivAt_id y).const_mul A) continuousOn_const (by fun_prop)
  have hsub' : ∫ y in (0 : ℝ)..1, A * ((A * y) ^ k *
      Real.exp (-(l₁ / A) * (A * y) - (l₂ / A ^ 2) * (A * y) ^ 2)) =
      ∫ x in (0 : ℝ)..A, x ^ k * Real.exp (-(l₁ / A) * x - (l₂ / A ^ 2) * x ^ 2) := by
    simpa [smul_eq_mul] using hsub
  have hint_y : ∫ x in (0 : ℝ)..A, x ^ k * Real.exp (-(l₁ / A) * x - (l₂ / A ^ 2) * x ^ 2) =
      A ^ (k + 1) * zeta k l₁ l₂ := by
    rw [← hsub']
    have hintegrand : (fun y : ℝ ↦ A * ((A * y) ^ k *
        Real.exp (-(l₁ / A) * (A * y) - (l₂ / A ^ 2) * (A * y) ^ 2))) =
        fun y : ℝ ↦ A ^ (k + 1) * (y ^ k * Real.exp (-l₁ * y - l₂ * y ^ 2)) := by
      ext y
      have hexp : -(l₁ / A) * (A * y) - (l₂ / A ^ 2) * (A * y) ^ 2 = -l₁ * y - l₂ * y ^ 2 := by
        field_simp [hA.ne']
      rw [hexp, mul_pow]; ring
    rw [hintegrand, intervalIntegral.integral_const_mul, ← zeta_def]
  rw [hint_y]; have hz0 : zeta 0 l₁ l₂ ≠ 0 := (zeta_pos 0 l₁ l₂).ne'; field_simp [hA.ne', hz0]; ring

/-- The truncated exponential-quadratic density `highSNRLowerDensity l₁ l₂ A` integrates to `1`
whenever `0 < A`. -/
theorem integral_highSNRLowerDensity_eq_one {l₁ l₂ A : ℝ} (hA : 0 < A) :
    ∫ x : ℝ, highSNRLowerDensity l₁ l₂ A x = 1 := by
  have h := integral_pow_mul_highSNRLowerDensity 0 (l₁ := l₁) (l₂ := l₂) hA
  simp only [pow_zero, one_mul, div_self (zeta_pos 0 l₁ l₂).ne', mul_one] at h; exact h

/-- Borel measure on `ℝ` with Lebesgue density `highSNRLowerDensity l₁ l₂ A`. -/
noncomputable def highSNRLowerMeasure (l₁ l₂ A : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (highSNRLowerDensity l₁ l₂ A x))

/-- Definitional unfolding of `highSNRLowerMeasure`. -/
theorem highSNRLowerMeasure_def (l₁ l₂ A : ℝ) :
    highSNRLowerMeasure l₁ l₂ A =
      volume.withDensity (fun x ↦ ENNReal.ofReal (highSNRLowerDensity l₁ l₂ A x)) := rfl

/-- `highSNRLowerMeasure l₁ l₂ A` is a probability measure whenever `0 < A`. -/
theorem isProbabilityMeasure_highSNRLowerMeasure {l₁ l₂ A : ℝ} (hA : 0 < A) :
    IsProbabilityMeasure (highSNRLowerMeasure l₁ l₂ A) := by
  refine ⟨?_⟩
  rw [highSNRLowerMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (by simpa using integrable_pow_mul_highSNRLowerDensity 0 l₁ l₂ A)
      (ae_of_all _ (highSNRLowerDensity_nonneg l₁ l₂ A)),
    integral_highSNRLowerDensity_eq_one hA, ENNReal.ofReal_one]

private lemma integral_highSNRLowerMeasure (l₁ l₂ A : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂highSNRLowerMeasure l₁ l₂ A = ∫ x, highSNRLowerDensity l₁ l₂ A x * g x := by
  rw [highSNRLowerMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_highSNRLowerDensity l₁ l₂ A).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (highSNRLowerDensity_nonneg l₁ l₂ A x), smul_eq_mul]

/-- First moment of `highSNRLowerMeasure l₁ l₂ A` for `0 < A`. -/
theorem integral_id_highSNRLowerMeasure {l₁ l₂ A : ℝ} (hA : 0 < A) :
    ∫ x, x ∂highSNRLowerMeasure l₁ l₂ A = A * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) := by
  rw [integral_highSNRLowerMeasure]
  simpa [mul_comm] using integral_pow_mul_highSNRLowerDensity 1 (l₁ := l₁) (l₂ := l₂) hA

/-- Second moment of `highSNRLowerMeasure l₁ l₂ A` for `0 < A`. -/
theorem integral_sq_highSNRLowerMeasure {l₁ l₂ A : ℝ} (hA : 0 < A) :
    ∫ x, x ^ 2 ∂highSNRLowerMeasure l₁ l₂ A = A ^ 2 * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂) := by
  rw [integral_highSNRLowerMeasure]
  simpa [mul_comm] using integral_pow_mul_highSNRLowerDensity 2 (l₁ := l₁) (l₂ := l₂) hA

/-- Admissibility of `highSNRLowerMeasure l₁ l₂ A` under the peak, first-moment, and
second-moment constraints when `0 < A` and the normalized `zeta` ratios are bounded by
`α₁` and `α₂`. -/
theorem isMomentConstrainedInput_highSNRLowerMeasure {l₁ l₂ A α₁ α₂ : ℝ} (hA : 0 < A)
    (h1 : zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁) (h2 : zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂) :
    IsMomentConstrainedInput (highSNRLowerMeasure l₁ l₂ A) α₁ α₂ A := by
  refine ⟨isProbabilityMeasure_highSNRLowerMeasure hA, ?_, ?_, ?_⟩
  · rw [ae_iff, highSNRLowerMeasure_def]
    change (volume.withDensity fun x ↦ ENNReal.ofReal (highSNRLowerDensity l₁ l₂ A x))
      (Set.Icc 0 A)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl]
    calc ∫⁻ x in (Set.Icc 0 A)ᶜ, ENNReal.ofReal (highSNRLowerDensity l₁ l₂ A x) ∂volume
        = ∫⁻ _ in (Set.Icc 0 A)ᶜ, (0 : ℝ≥0∞) ∂volume :=
            setLIntegral_congr_fun measurableSet_Icc.compl fun x hx ↦ by
              rw [highSNRLowerDensity_of_notMem_Icc hx, ENNReal.ofReal_zero]
      _ = 0 := lintegral_zero
  · rw [integral_id_highSNRLowerMeasure hA, mul_comm α₁ A]
    exact mul_le_mul_of_nonneg_left h1 hA.le
  · rw [integral_sq_highSNRLowerMeasure hA, mul_comm α₂ (A ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg A)

private lemma highSNRLowerDensity_mul_log_eq {l₁ l₂ A : ℝ} (hA : 0 < A) (x : ℝ) :
    highSNRLowerDensity l₁ l₂ A x * Real.log (highSNRLowerDensity l₁ l₂ A x) =
      (-Real.log (A * zeta 0 l₁ l₂)) * highSNRLowerDensity l₁ l₂ A x -
        (l₁ / A) * (x * highSNRLowerDensity l₁ l₂ A x) -
        (l₂ / A ^ 2) * (x ^ 2 * highSNRLowerDensity l₁ l₂ A x) := by
  by_cases hx : x ∈ Set.Icc 0 A
  · rw [highSNRLowerDensity_of_mem_Icc hx,
      Real.log_mul (inv_pos.mpr (mul_pos hA (zeta_pos 0 l₁ l₂))).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]; ring
  · rw [highSNRLowerDensity_of_notMem_Icc hx]; ring

private lemma integral_highSNRLowerDensity_mul_log {l₁ l₂ A : ℝ} (hA : 0 < A) :
    Integrable (fun x : ℝ ↦
      highSNRLowerDensity l₁ l₂ A x * Real.log (highSNRLowerDensity l₁ l₂ A x)) volume ∧
      ∫ x : ℝ, highSNRLowerDensity l₁ l₂ A x * Real.log (highSNRLowerDensity l₁ l₂ A x) =
        -(Real.log (A * zeta 0 l₁ l₂) + l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) +
          l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂)) := by
  set f := highSNRLowerDensity l₁ l₂ A
  have hpt : (fun x : ℝ ↦ f x * Real.log (f x)) = fun x : ℝ ↦
      (-Real.log (A * zeta 0 l₁ l₂)) * f x - (l₁ / A) * (x * f x) - (l₂ / A ^ 2) * (x ^ 2 * f x) :=
    funext (highSNRLowerDensity_mul_log_eq hA)
  have hi0 : Integrable f volume := by simpa using integrable_pow_mul_highSNRLowerDensity 0 l₁ l₂ A
  have hi1 : Integrable (fun x : ℝ ↦ x * f x) volume := by
    simpa using integrable_pow_mul_highSNRLowerDensity 1 l₁ l₂ A
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2 * f x) volume :=
    integrable_pow_mul_highSNRLowerDensity 2 l₁ l₂ A
  refine ⟨by rw [hpt]; exact ((hi0.const_mul _).sub (hi1.const_mul _)).sub (hi2.const_mul _), ?_⟩
  rw [hpt,
    integral_sub (f := fun x : ℝ ↦ (-Real.log (A * zeta 0 l₁ l₂)) * f x - (l₁ / A) * (x * f x))
      (g := fun x : ℝ ↦ (l₂ / A ^ 2) * (x ^ 2 * f x))
      ((hi0.const_mul _).sub (hi1.const_mul _)) (hi2.const_mul _),
    integral_sub (f := fun x : ℝ ↦ (-Real.log (A * zeta 0 l₁ l₂)) * f x)
      (g := fun x : ℝ ↦ (l₁ / A) * (x * f x)) (hi0.const_mul _) (hi1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_highSNRLowerDensity_eq_one hA,
    show ∫ x : ℝ, x * f x = A * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) by
      simpa using integral_pow_mul_highSNRLowerDensity 1 (l₁ := l₁) (l₂ := l₂) hA,
    integral_pow_mul_highSNRLowerDensity 2 (l₁ := l₁) (l₂ := l₂) hA]
  field_simp [hA.ne']; ring

/-- Exact differential entropy of `highSNRLowerMeasure l₁ l₂ A` for `0 < A`. -/
theorem toReal_diffEntropy_highSNRLowerMeasure {l₁ l₂ A : ℝ} (hA : 0 < A) :
    (diffEntropy (highSNRLowerMeasure l₁ l₂ A)).toReal =
      Real.log (A * zeta 0 l₁ l₂) + l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) +
        l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂) := by
  set μ := highSNRLowerMeasure l₁ l₂ A; set f := highSNRLowerDensity l₁ l₂ A
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity volume (measurable_highSNRLowerDensity l₁ l₂ A).ennreal_ofReal
  obtain ⟨hiflog, hint_val⟩ := integral_highSNRLowerDensity_mul_log (l₁ := l₁) (l₂ := l₂) hA
  have hae : (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal)
      =ᵐ[volume] fun x : ℝ ↦ f x * Real.log (f x) :=
    hrn.mono fun x hx ↦ by
      dsimp only; rw [hx, ENNReal.toReal_ofReal (highSNRLowerDensity_nonneg l₁ l₂ A x)]
  rw [diffEntropy_def, relDiffEntropy_of_integrable hac (hiflog.congr hae.symm), EReal.toReal_coe,
    integral_congr_ae hae, hint_val, neg_neg]

private lemma gaussianSmoothedPDF_highSNRLowerMeasure (l₁ l₂ A : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianSmoothedPDF (highSNRLowerMeasure l₁ l₂ A) (σ ^ 2) y =
      ∫ z : ℝ, highSNRLowerDensity l₁ l₂ A (y - z) ∂gaussianReal 0 (gaussianVar σ) := by
  have hv : gaussianVar σ ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  rw [gaussianSmoothedPDF_def, integral_highSNRLowerMeasure]
  have hsub := integral_sub_left_eq_self
    (fun u : ℝ ↦ highSNRLowerDensity l₁ l₂ A u * gaussianPDFReal 0 (gaussianVar σ) (y - u)) volume y
  have h1 : (∫ x : ℝ, highSNRLowerDensity l₁ l₂ A x * gaussianPDFReal x (σ ^ 2).toNNReal y) =
      ∫ x : ℝ, highSNRLowerDensity l₁ l₂ A x * gaussianPDFReal 0 (gaussianVar σ) (y - x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [gaussianPDFReal_def, coe_gaussianVar, Real.coe_toNNReal _ (sq_nonneg σ), sub_zero])
  have h2 : (∫ z : ℝ, highSNRLowerDensity l₁ l₂ A (y - z) *
      gaussianPDFReal 0 (gaussianVar σ) (y - (y - z))) =
      ∫ z : ℝ, highSNRLowerDensity l₁ l₂ A (y - z) * gaussianPDFReal 0 (gaussianVar σ) z :=
    integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [sub_sub_cancel])
  rw [h1, ← hsub, h2, integral_gaussianReal_eq_integral_smul hv]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma exists_bound_highSNRLowerDensity (l₁ l₂ A : ℝ) :
    ∃ C : ℝ, ∀ u : ℝ, highSNRLowerDensity l₁ l₂ A u ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun u : ℝ ↦
      (A * zeta 0 l₁ l₂)⁻¹ * Real.exp (-(l₁ / A) * u - (l₂ / A ^ 2) * u ^ 2)).continuousOn
  refine ⟨max M 0, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.Icc 0 A
  · rw [highSNRLowerDensity_of_mem_Icc hu]
    exact (le_abs_self _).trans ((hM u hu).trans (le_max_left _ _))
  · rw [highSNRLowerDensity_of_notMem_Icc hu]; exact le_max_right _ _

/-- Convolution with independent Gaussian noise does not decrease differential entropy for
`highSNRLowerMeasure l₁ l₂ A`: $h(X) \le h(X + Z)$ when `0 < A` and `0 < σ`. -/
theorem toReal_diffEntropy_highSNRLowerMeasure_le_conv {l₁ l₂ A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    (diffEntropy (highSNRLowerMeasure l₁ l₂ A)).toReal ≤
      (diffEntropy (highSNRLowerMeasure l₁ l₂ A ∗ gaussianReal 0 (gaussianVar σ))).toReal := by
  set μ := highSNRLowerMeasure l₁ l₂ A; set f := highSNRLowerDensity l₁ l₂ A
  set γ : Measure ℝ := gaussianReal 0 (gaussianVar σ)
  set g : ℝ → ℝ := fun u ↦ f u * Real.log (f u)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_highSNRLowerMeasure hA
  have hmem2 : MemLp id 2 μ :=
    (isMomentConstrainedInput_highSNRLowerMeasure hA le_rfl le_rfl).memLp_two hA.le
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hvar_eq : gaussianVar σ = (σ ^ 2).toNNReal := by ext; simp [Real.coe_toNNReal _ hσ2.le]
  have hg_meas : Measurable g :=
    (measurable_highSNRLowerDensity l₁ l₂ A).mul
      (Real.measurable_log.comp (measurable_highSNRLowerDensity l₁ l₂ A))
  obtain ⟨hg_int, hg_val⟩ := integral_highSNRLowerDensity_mul_log (l₁ := l₁) (l₂ := l₂) hA
  have hg_bdd : ∃ C : ℝ, ∀ u : ℝ, |g u| ≤ C := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (by fun_prop : Continuous fun u : ℝ ↦
        ((A * zeta 0 l₁ l₂)⁻¹ * Real.exp (-(l₁ / A) * u - (l₂ / A ^ 2) * u ^ 2)) *
          (-Real.log (A * zeta 0 l₁ l₂) + (-(l₁ / A) * u - (l₂ / A ^ 2) * u ^ 2))).continuousOn
    refine ⟨max M 0, fun u ↦ ?_⟩
    by_cases hu : u ∈ Set.Icc 0 A
    · have hgu : g u = ((A * zeta 0 l₁ l₂)⁻¹ * Real.exp (-(l₁ / A) * u - (l₂ / A ^ 2) * u ^ 2)) *
          (-Real.log (A * zeta 0 l₁ l₂) + (-(l₁ / A) * u - (l₂ / A ^ 2) * u ^ 2)) := by
        dsimp only [g, f]; rw [highSNRLowerDensity_of_mem_Icc hu,
          Real.log_mul (inv_pos.mpr (mul_pos hA (zeta_pos 0 l₁ l₂))).ne' (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]
      rw [hgu, ← Real.norm_eq_abs]; exact (hM u hu).trans (le_max_left _ _)
    · dsimp only [g, f]; rw [highSNRLowerDensity_of_notMem_Icc hu, zero_mul, abs_zero]
      exact le_max_right _ _
  obtain ⟨Cf, hCf⟩ := exists_bound_highSNRLowerDensity l₁ l₂ A
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hjensen : ∀ y : ℝ,
      gaussianSmoothedPDF μ (σ ^ 2) y * Real.log (gaussianSmoothedPDF μ (σ ^ 2) y) ≤
        ∫ z : ℝ, g (y - z) ∂γ := by
    intro y; rw [gaussianSmoothedPDF_highSNRLowerMeasure l₁ l₂ A hσ y]
    have hy_int : Integrable (fun z : ℝ ↦ f (y - z)) γ :=
      Integrable.mono' (integrable_const Cf)
        ((measurable_highSNRLowerDensity l₁ l₂ A).comp
          (measurable_const_sub y)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (highSNRLowerDensity_nonneg l₁ l₂ A (y - z))]; exact hCf (y - z))
    have hcomp_int : Integrable (fun z : ℝ ↦ g (y - z)) γ :=
      Integrable.mono' (integrable_const Cg)
        (hg_meas.comp (measurable_const_sub y)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hCg (y - z))
    exact Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn isClosed_Ici
      (ae_of_all _ fun z ↦ Set.mem_Ici.mpr (highSNRLowerDensity_nonneg l₁ l₂ A (y - z)))
      hy_int hcomp_int
  have hprod : Integrable (Function.uncurry fun y z : ℝ ↦ g (y - z)) (volume.prod γ) := by
    refine (integrable_prod_iff'
      (hg_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z ↦
        (measurePreserving_sub_right volume z).integrable_comp hg_int.aestronglyMeasurable |>.mpr
          hg_int,
      (integrable_const (∫ x : ℝ, ‖g x‖ ∂volume)).congr (ae_of_all _ fun z ↦ by
        dsimp only; exact (integral_sub_right_eq_self (fun y : ℝ ↦ ‖g y‖) z).symm)⟩
  have hint_mono : gaussianSmoothedNegentropy μ (σ ^ 2) ≤
      ∫ y : ℝ, (∫ z : ℝ, g (y - z) ∂γ) ∂volume := by
    rw [gaussianSmoothedNegentropy_def]
    exact integral_mono (@integrable_gaussianSmoothedNegentropy μ hprob hmem2 (σ ^ 2) hσ2)
      hprod.integral_prod_left hjensen
  have hfubini : (∫ y : ℝ, (∫ z : ℝ, g (y - z) ∂γ) ∂volume) = ∫ u : ℝ, g u ∂volume := by
    have hswap := integral_integral_swap hprod
    have hconst2 : (fun z : ℝ ↦ ∫ y : ℝ, g (y - z) ∂volume) =
        fun _ : ℝ ↦ ∫ u : ℝ, g u ∂volume := funext fun z ↦ integral_sub_right_eq_self g z
    dsimp only [γ] at hswap ⊢
    rw [hswap, hconst2, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul]
  have hconv_ent : (diffEntropy (μ ∗ γ)).toReal = -gaussianSmoothedNegentropy μ (σ ^ 2) := by
    dsimp only [γ]
    rw [hvar_eq, @diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy μ hprob hmem2 (σ ^ 2) hσ2,
      EReal.toReal_coe]
  rw [toReal_diffEntropy_highSNRLowerMeasure hA, hconv_ent]; linarith

/-- Non-asymptotic capacity lower bound achieved by `highSNRLowerMeasure l₁ l₂ A` whenever
`0 < A`, `0 < σ`, `zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁`, and
`zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂`. -/
theorem highSNR_lower_bound {l₁ l₂ A σ α₁ α₂ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (h1 : zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁) (h2 : zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂) :
    Real.log (A * zeta 0 l₁ l₂ / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) +
      l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) + l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂) ≤
      channelCapacity σ α₁ α₂ A := by
  set μ := highSNRLowerMeasure l₁ l₂ A
  have hadm : IsMomentConstrainedInput μ α₁ α₂ A :=
    isMomentConstrainedInput_highSNRLowerMeasure hA h1 h2
  let _ := hadm.isProbabilityMeasure
  have hcap := toReal_channelMutualInfo_le_channelCapacity hA.le hσ hadm
  obtain ⟨_, _, _, hmi⟩ :=
    toReal_channelMutualInfo_gaussianChannelKernel_eq_diffEntropy μ (hadm.memLp_two hA.le) hσ
  have hconv := toReal_diffEntropy_highSNRLowerMeasure_le_conv (l₁ := l₁) (l₂ := l₂) hA hσ
  have hent := toReal_diffEntropy_highSNRLowerMeasure (l₁ := l₁) (l₂ := l₂) hA
  have hlog_eq : Real.log (A * zeta 0 l₁ l₂ / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) =
      Real.log (A * zeta 0 l₁ l₂) - 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
    rw [Real.log_div (mul_pos hA (zeta_pos 0 l₁ l₂)).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity)]; ring
  linarith

/-- Normalized high-SNR capacity lower bound:
`log (zeta 0 l₁ l₂) + l₁ * (zeta 1 / zeta 0) + l₂ * (zeta 2 / zeta 0) ≤`
`C(α₁, α₂, A) - log (A / √(2πeσ²))` for all `0 < A` and `0 < σ`. -/
theorem highSNR_lower_bound_sub {l₁ l₂ A σ α₁ α₂ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (h1 : zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁) (h2 : zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂) :
    Real.log (zeta 0 l₁ l₂) + l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) +
      l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂) ≤
      channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) := by
  have hlb := highSNR_lower_bound hA hσ h1 h2
  set s : ℝ := Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hlog_split : Real.log (A * zeta 0 l₁ l₂ / s) =
      Real.log (A / s) + Real.log (zeta 0 l₁ l₂) := by
    rw [show A * zeta 0 l₁ l₂ / s = (A / s) * zeta 0 l₁ l₂ by ring,
      Real.log_mul (div_pos hA hs).ne' (zeta_pos 0 l₁ l₂).ne']
  linarith

end LowerBound

/-! ### High-SNR upper bound and KKT limit theorems (Section V.B) -/

section UpperBound

/-- Tail Gaussian density $f_Y^{(2)}(y)$ supported outside $[0, A]$: $\mathcal{N}(0, \sigma^2)$ on
$(-\infty, 0)$ and $\mathcal{N}(A, \sigma^2)$ on $(A, \infty)$. -/
noncomputable def highSNRTailDensity (σ A y : ℝ) : ℝ :=
  Set.indicator (Set.Iio 0) (gaussianPDFReal 0 (gaussianVar σ)) y +
    Set.indicator (Set.Ioi A) (gaussianPDFReal A (gaussianVar σ)) y

/-- Definitional unfolding of `highSNRTailDensity`. -/
theorem highSNRTailDensity_def (σ A y : ℝ) :
    highSNRTailDensity σ A y =
      Set.indicator (Set.Iio 0) (gaussianPDFReal 0 (gaussianVar σ)) y +
        Set.indicator (Set.Ioi A) (gaussianPDFReal A (gaussianVar σ)) y :=
  rfl

/-- `highSNRTailDensity` is everywhere nonnegative. -/
theorem highSNRTailDensity_nonneg (σ A y : ℝ) : 0 ≤ highSNRTailDensity σ A y :=
  add_nonneg (Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) _)
    (Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) _)

private lemma highSNRTailDensity_of_lt_zero {σ A y : ℝ} (hA : 0 ≤ A) (hy : y < 0) :
    highSNRTailDensity σ A y = gaussianPDFReal 0 (gaussianVar σ) y := by
  rw [highSNRTailDensity_def, Set.indicator_of_mem hy,
    Set.indicator_of_notMem (by simp; linarith), add_zero]

private lemma highSNRTailDensity_of_gt {σ A y : ℝ} (hA : 0 ≤ A) (hy : A < y) :
    highSNRTailDensity σ A y = gaussianPDFReal A (gaussianVar σ) y := by
  rw [highSNRTailDensity_def, Set.indicator_of_notMem (by simp; linarith),
    Set.indicator_of_mem hy, zero_add]

private lemma highSNRTailDensity_pos_of_notMem_Icc {σ A y : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (hy : y ∉ Set.Icc 0 A) : 0 < highSNRTailDensity σ A y := by
  have hv : gaussianVar σ ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  rcases not_and_or.mp hy with hy0 | hyA
  · rw [highSNRTailDensity_of_lt_zero hA (lt_of_not_ge hy0)]
    exact gaussianPDFReal_pos 0 (gaussianVar σ) y hv
  · rw [highSNRTailDensity_of_gt hA (lt_of_not_ge hyA)]
    exact gaussianPDFReal_pos A (gaussianVar σ) y hv

private lemma neg_log_highSNRTailDensity_of_lt_zero {σ A y : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (hy : y < 0) :
    -Real.log (highSNRTailDensity σ A y) =
      Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + y ^ 2 / (2 * σ ^ 2) := by
  rw [highSNRTailDensity_of_lt_zero hA hy, gaussianPDFReal_def, coe_gaussianVar]
  simp only [sub_zero]
  rw [Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp]; ring

private lemma neg_log_highSNRTailDensity_of_gt {σ A y : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (hy : A < y) :
    -Real.log (highSNRTailDensity σ A y) =
      Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + (y - A) ^ 2 / (2 * σ ^ 2) := by
  rw [highSNRTailDensity_of_gt hA hy, gaussianPDFReal_def, coe_gaussianVar,
    Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp]; ring

private lemma abs_add_sq_div_le (C₀ s u y : ℝ) (hs : 0 < s) (hu : u ^ 2 ≤ 2 * (1 + y ^ 2)) :
    |C₀ + u ^ 2 / s| ≤ (|C₀| + 2 / s) * (1 + y ^ 2) := by
  have h1 := abs_add_nonneg_le (a := C₀) (show 0 ≤ u ^ 2 / s by positivity)
  have h2 : |C₀| ≤ |C₀| * (1 + y ^ 2) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg y])
  have h3 : u ^ 2 / s ≤ (2 / s) * (1 + y ^ 2) := by
    rw [div_le_iff₀ hs]; calc u ^ 2 ≤ 2 * (1 + y ^ 2) := hu
      _ = (2 / s) * (1 + y ^ 2) * s := by field_simp [hs.ne']
  linarith

private lemma abs_neg_log_highSNRTailDensity_le {σ A y : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (hy : y ∉ Set.Icc 0 A) :
    |-Real.log (highSNRTailDensity σ A y)| ≤
      (|Real.log (Real.sqrt (2 * Real.pi * σ ^ 2))| +
        (1 + A ^ 2) / σ ^ 2 + 1 / σ ^ 2) * (1 + y ^ 2) := by
  set C₀ : ℝ := Real.log (Real.sqrt (2 * Real.pi * σ ^ 2))
  rcases not_and_or.mp hy with hy0 | hyA
  · rw [neg_log_highSNRTailDensity_of_lt_zero hA hσ (lt_of_not_ge hy0)]
    have hle := abs_add_sq_div_le C₀ (2 * σ ^ 2) y y (by positivity) (by linarith [sq_nonneg y])
    rw [show (2 : ℝ) / (2 * σ ^ 2) = 1 / σ ^ 2 by field_simp [hσ.ne']] at hle
    have h4 : 0 ≤ ((1 + A ^ 2) / σ ^ 2) * (1 + y ^ 2) := by positivity
    linarith
  · rw [neg_log_highSNRTailDensity_of_gt hA hσ (lt_of_not_ge hyA)]
    have h1 := abs_add_nonneg_le (a := C₀) (show 0 ≤ (y - A) ^ 2 / (2 * σ ^ 2) by positivity)
    have h2 : |C₀| ≤ |C₀| * (1 + y ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg y])
    have h3 : (y - A) ^ 2 / (2 * σ ^ 2) ≤ ((1 + A ^ 2) / σ ^ 2) * (1 + y ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      calc (y - A) ^ 2 ≤ 2 * (1 + A ^ 2) * (1 + y ^ 2) := by
            nlinarith [sq_nonneg (y + A), sq_nonneg (A * y - 1)]
        _ = ((1 + A ^ 2) / σ ^ 2) * (1 + y ^ 2) * (2 * σ ^ 2) := by field_simp [hσ.ne']
    have h4 : 0 ≤ (1 / σ ^ 2) * (1 + y ^ 2) := by positivity
    linarith

private lemma measurable_highSNRTailDensity (σ A : ℝ) : Measurable (highSNRTailDensity σ A) :=
  (measurable_gaussianPDFReal 0 (gaussianVar σ)).indicator measurableSet_Iio |>.add
    ((measurable_gaussianPDFReal A (gaussianVar σ)).indicator measurableSet_Ioi)

private lemma integrable_highSNRTailDensity (σ A : ℝ) :
    Integrable (highSNRTailDensity σ A) volume :=
  ((integrable_gaussianPDFReal 0 (gaussianVar σ)).indicator measurableSet_Iio).add
    ((integrable_gaussianPDFReal A (gaussianVar σ)).indicator measurableSet_Ioi)

/-- `highSNRTailDensity σ A` integrates to `1` for `0 ≤ A` and `0 < σ`. -/
theorem integral_highSNRTailDensity_eq_one {σ A : ℝ} (_hA : 0 ≤ A) (hσ : 0 < σ) :
    ∫ y : ℝ, highSNRTailDensity σ A y = 1 := by
  have hv : gaussianVar σ ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  rw [show highSNRTailDensity σ A = fun y : ℝ ↦
      Set.indicator (Set.Iio 0) (gaussianPDFReal 0 (gaussianVar σ)) y +
        Set.indicator (Set.Ioi A) (gaussianPDFReal A (gaussianVar σ)) y from rfl,
    integral_add ((integrable_gaussianPDFReal 0 (gaussianVar σ)).indicator measurableSet_Iio)
      ((integrable_gaussianPDFReal A (gaussianVar σ)).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi]
  have huniv : (∫ y in Set.Iio 0, gaussianPDFReal 0 (gaussianVar σ) y) +
      (∫ y in Set.Ioi 0, gaussianPDFReal 0 (gaussianVar σ) y) = 1 := by
    rw [← integral_Iic_eq_integral_Iio, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi (integrable_gaussianPDFReal 0 (gaussianVar σ)).integrableOn
        (integrable_gaussianPDFReal 0 (gaussianVar σ)).integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ, integral_gaussianPDFReal_eq_one 0 hv]
  have hleft : ∫ y in Set.Iio 0, gaussianPDFReal 0 (gaussianVar σ) y = 1 / 2 := by
    have hsymm : ∫ y in Set.Iio 0, gaussianPDFReal 0 (gaussianVar σ) y =
        ∫ y in Set.Ioi 0, gaussianPDFReal 0 (gaussianVar σ) y := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hneg := integral_neg_eq_self
        (fun y : ℝ ↦ Set.indicator (Set.Ioi 0) (gaussianPDFReal 0 (gaussianVar σ)) y) volume
      refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hneg
      by_cases hy : y < 0
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show -y ∈ Set.Ioi 0 from neg_pos.mpr hy)]
        simp only [gaussianPDFReal_def]; congr 2; simp
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (show -y ∉ Set.Ioi 0 from by simp; linarith)]
    linarith
  have hright : ∫ y in Set.Ioi A, gaussianPDFReal A (gaussianVar σ) y = 1 / 2 := by
    have htrans : ∫ y in Set.Ioi A, gaussianPDFReal A (gaussianVar σ) y =
        ∫ z in Set.Ioi 0, gaussianPDFReal 0 (gaussianVar σ) z := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hadd := integral_add_right_eq_self (μ := volume)
        (fun z : ℝ ↦ Set.indicator (Set.Ioi A) (gaussianPDFReal A (gaussianVar σ)) z) A
      refine hadd.symm.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
      dsimp only; by_cases hz : 0 < z
      · rw [Set.indicator_of_mem (show z + A ∈ Set.Ioi A by simp [hz]), Set.indicator_of_mem hz]
        simp only [gaussianPDFReal_def]; congr 2; simp
      · rw [Set.indicator_of_notMem (show z + A ∉ Set.Ioi A by simp [hz]),
          Set.indicator_of_notMem hz]
    linarith
  linarith

/-- Mixture output test density $f_Y(y) = \tau f_Y^{(1)}(y) + (1 - \tau) f_Y^{(2)}(y)$ used in the
duality upper bound (`\label{eq:fy}`, with the repaired $-\frac{\lambda_2}{A^2} y^2$ exponent). -/
noncomputable def highSNROutputUpperDensity (τ l₁ l₂ σ A y : ℝ) : ℝ :=
  τ * highSNRLowerDensity l₁ l₂ A y + (1 - τ) * highSNRTailDensity σ A y

/-- Definitional unfolding of `highSNROutputUpperDensity`. -/
theorem highSNROutputUpperDensity_def (τ l₁ l₂ σ A y : ℝ) :
    highSNROutputUpperDensity τ l₁ l₂ σ A y =
      τ * highSNRLowerDensity l₁ l₂ A y + (1 - τ) * highSNRTailDensity σ A y := rfl

/-- `highSNROutputUpperDensity` is strictly positive everywhere on `ℝ` for `0 < τ < 1`,
`0 < A`, and `0 < σ`. -/
theorem highSNROutputUpperDensity_pos {τ l₁ l₂ σ A : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hA : 0 < A) (hσ : 0 < σ) (y : ℝ) : 0 < highSNROutputUpperDensity τ l₁ l₂ σ A y := by
  rw [highSNROutputUpperDensity_def]; by_cases hy : y ∈ Set.Icc 0 A
  · have h1 : 0 < τ * highSNRLowerDensity l₁ l₂ A y := by
      rw [highSNRLowerDensity_of_mem_Icc hy]
      exact mul_pos hτ0 (mul_pos (inv_pos.mpr (mul_pos hA (zeta_pos 0 l₁ l₂))) (Real.exp_pos _))
    exact add_pos_of_pos_of_nonneg h1
      (mul_nonneg (sub_pos.mpr hτ1).le (highSNRTailDensity_nonneg σ A y))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hτ0.le (highSNRLowerDensity_nonneg l₁ l₂ A y))
      (mul_pos (sub_pos.mpr hτ1) (highSNRTailDensity_pos_of_notMem_Icc hA.le hσ hy))

private lemma integrable_highSNRLowerDensity (l₁ l₂ A : ℝ) :
    Integrable (highSNRLowerDensity l₁ l₂ A) volume := by
  simpa using integrable_pow_mul_highSNRLowerDensity 0 l₁ l₂ A

private lemma integrable_highSNROutputUpperDensity (τ l₁ l₂ σ A : ℝ) :
    Integrable (highSNROutputUpperDensity τ l₁ l₂ σ A) volume :=
  ((integrable_highSNRLowerDensity l₁ l₂ A).const_mul τ).add
    ((integrable_highSNRTailDensity σ A).const_mul (1 - τ))

/-- `highSNROutputUpperDensity τ l₁ l₂ σ A` integrates to `1` whenever `0 < A` and `0 < σ`. -/
theorem integral_highSNROutputUpperDensity_eq_one {τ l₁ l₂ σ A : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    ∫ y : ℝ, highSNROutputUpperDensity τ l₁ l₂ σ A y = 1 := by
  rw [show highSNROutputUpperDensity τ l₁ l₂ σ A = fun y : ℝ ↦
      τ * highSNRLowerDensity l₁ l₂ A y + (1 - τ) * highSNRTailDensity σ A y from rfl,
    integral_add ((integrable_highSNRLowerDensity l₁ l₂ A).const_mul τ)
      ((integrable_highSNRTailDensity σ A).const_mul (1 - τ)),
    integral_const_mul, integral_const_mul,
    integral_highSNRLowerDensity_eq_one hA, integral_highSNRTailDensity_eq_one hA.le hσ]; ring

private lemma tendsto_neg_id_mul_gaussianPDFReal_atTop :
    Tendsto (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t) atTop (nhds 0) := by
  have hmaj : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 4))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ -t ^ 2 / 4) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
        (by norm_num : (0 : ℝ) < 4))).congr (fun t ↦ by simp only [Function.comp_apply]; ring)
    simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hle_exp : t ≤ Real.exp (t ^ 2 / 4) :=
    (by nlinarith [sq_nonneg (t - 2)] : t ≤ t ^ 2 / 4 + 1).trans (Real.add_one_le_exp _)
  have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [gaussianPDFReal_zero_one, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht,
    abs_of_nonneg (mul_nonneg hsp (Real.exp_pos _).le)]
  calc t * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t ^ 2 / 2))) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 2))) := by gcongr
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 4) := by
        rw [← Real.exp_add, show t ^ 2 / 4 + -(t ^ 2 / 2) = -t ^ 2 / 4 by ring]

/-- Standard-normal left-tail Gaussian quadratic cross-entropy bound: for `0 ≤ x`,
$\int_{-\infty}^0 \phi(y - x) (\log\sqrt{2\pi} + y^2 / 2)\,dy \le
(\log\sqrt{2\pi} + 1 / 2) Q(x)$. -/
theorem integral_Iic_zero_gaussianPDFReal_mul_sq {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Set.Iic 0,
      gaussianPDFReal x 1 y * (Real.log (Real.sqrt (2 * Real.pi)) + y ^ 2 / 2) ≤
      (Real.log (Real.sqrt (2 * Real.pi)) + 1 / 2) * gaussianQ x := by
  set c : ℝ := Real.log (Real.sqrt (2 * Real.pi))
  have hsubst : ∫ y in Set.Iic 0, gaussianPDFReal x 1 y * (c + y ^ 2 / 2) =
      ∫ u in Set.Ioi x, gaussianPDFReal 0 1 u * (c + (x - u) ^ 2 / 2) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_Ici_eq_integral_Ioi,
      ← integral_indicator measurableSet_Ici]
    have hsub := integral_sub_left_eq_self (fun u : ℝ ↦ Set.indicator (Set.Ici x)
      (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (c + (x - t) ^ 2 / 2)) u) volume x
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hsub
    by_cases hy : y ≤ 0
    · rw [Set.indicator_of_mem hy,
        Set.indicator_of_mem (show x - y ∈ Set.Ici x from by simp [hy]), sub_sub_cancel]
      simp only [gaussianPDFReal_def]; ring_nf
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (show x - y ∉ Set.Ici x from by simp [hy])]
  have hi0_all : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hi1_all : Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) volume :=
    integrable_id_mul_gaussianPDFReal 0 one_ne_zero
  have hi2_all : Integrable (fun u : ℝ ↦ (u ^ 2 - 1) * gaussianPDFReal 0 1 u) volume :=
    ((integrable_sq_mul_gaussianPDFReal 0 one_ne_zero).sub hi0_all).congr
      (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)
  have hI0 : ∫ u in Set.Ioi x, gaussianPDFReal 0 1 u = gaussianQ x :=
    (gaussianQ_eq_integral_gaussianPDFReal x).symm
  have hI1 : ∫ u in Set.Ioi x, u * gaussianPDFReal 0 1 u = gaussianPDFReal 0 1 x := by
    have hd : ∀ u ∈ Set.Ici x, HasDerivAt (fun t : ℝ ↦ -gaussianPDFReal 0 1 t)
        (u * gaussianPDFReal 0 1 u) u := fun u _ ↦
      (hasDerivAt_gaussianPDFReal 0 1 u).neg.congr_deriv (by simp)
    have htend : Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) atTop (nhds 0) := by
      have h0 := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two))).const_mul
        (Real.sqrt (2 * Real.pi))⁻¹).neg
      exact (h0.congr fun t ↦ by rw [gaussianPDFReal_zero_one]; rfl).trans (by simp)
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi1_all.integrableOn htend]
  have hI2 : ∫ u in Set.Ioi x, (u ^ 2 - 1) * gaussianPDFReal 0 1 u =
      x * gaussianPDFReal 0 1 x := by
    have hd : ∀ u ∈ Set.Ici x, HasDerivAt (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t)
        ((u ^ 2 - 1) * gaussianPDFReal 0 1 u) u := fun u _ ↦
      ((hasDerivAt_id u).neg.mul (hasDerivAt_gaussianPDFReal 0 1 u)).congr_deriv (by simp; ring)
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi2_all.integrableOn
      tendsto_neg_id_mul_gaussianPDFReal_atTop]
  have hdecomp : (fun u : ℝ ↦ gaussianPDFReal 0 1 u * (c + (x - u) ^ 2 / 2)) = fun u : ℝ ↦
      (c + x ^ 2 / 2 + 1 / 2) * gaussianPDFReal 0 1 u - x * (u * gaussianPDFReal 0 1 u) +
        (1 / 2) * ((u ^ 2 - 1) * gaussianPDFReal 0 1 u) := by ext u; ring
  have heval : ∫ u in Set.Ioi x, gaussianPDFReal 0 1 u * (c + (x - u) ^ 2 / 2) =
      (c + 1 / 2) * gaussianQ x + (x / 2) * (x * gaussianQ x - gaussianPDFReal 0 1 x) := by
    rw [hdecomp, integral_add
        (f := fun u : ℝ ↦ (c + x ^ 2 / 2 + 1 / 2) * gaussianPDFReal 0 1 u -
          x * (u * gaussianPDFReal 0 1 u))
        (g := fun u : ℝ ↦ (1 / 2) * ((u ^ 2 - 1) * gaussianPDFReal 0 1 u))
        ((hi0_all.integrableOn.const_mul _).sub (hi1_all.integrableOn.const_mul _))
        (hi2_all.integrableOn.const_mul _),
      integral_sub (f := fun u : ℝ ↦ (c + x ^ 2 / 2 + 1 / 2) * gaussianPDFReal 0 1 u)
        (g := fun u : ℝ ↦ x * (u * gaussianPDFReal 0 1 u))
        (hi0_all.integrableOn.const_mul _) (hi1_all.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hI0, hI1, hI2]; ring
  rw [hsubst, heval]
  have hrem : (x / 2) * (x * gaussianQ x - gaussianPDFReal 0 1 x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx zero_le_two)
      (sub_nonpos.mpr (mul_gaussianQ_lt_gaussianPDFReal x).le)
  linarith

private lemma integral_Iic_zero_scale_mul {σ : ℝ} (hσ : 0 < σ) (h : ℝ → ℝ) :
    (∫ y in Set.Iic 0, h y) = ∫ w in Set.Iic 0, σ * h (σ * w) := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ Set.indicator (Set.Iic 0) h y) σ
  rw [abs_inv, abs_of_pos hσ, smul_eq_mul] at hcomp
  have hmul : (∫ y : ℝ, Set.indicator (Set.Iic 0) h y) =
      ∫ w : ℝ, σ * Set.indicator (Set.Iic 0) h (σ * w) := by
    rw [integral_const_mul, hcomp]; field_simp [hσ.ne']
  refine hmul.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
  dsimp only; by_cases hw : w ≤ 0
  · rw [Set.indicator_of_mem (show σ * w ∈ Set.Iic 0 from mul_nonpos_of_nonneg_of_nonpos hσ.le hw),
      Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem (show σ * w ∉ Set.Iic 0 from
        fun (hle : σ * w ≤ 0) ↦ hw (nonpos_of_mul_nonpos_right hle hσ)),
      Set.indicator_of_notMem hw, mul_zero]

/-- Scaled left-tail Gaussian quadratic cross-entropy bound for variance `σ ^ 2` (`0 < σ`)
and mean `0 ≤ x`. -/
theorem integral_Iio_zero_gaussianPDFReal_mul_sq_var {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) :
    ∫ y in Set.Iio 0, gaussianPDFReal x (gaussianVar σ) y *
      (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + y ^ 2 / (2 * σ ^ 2)) ≤
      Real.log (Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) *
        ∫ y in Set.Iio 0, gaussianPDFReal x (gaussianVar σ) y := by
  have hsqrt_eq : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hlog_sqrt : Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) =
      Real.log (Real.sqrt (2 * Real.pi)) + Real.log σ := by
    rw [hsqrt_eq, Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hσ.ne']
  have hscale_pdf : ∀ w : ℝ,
      σ * gaussianPDFReal x (gaussianVar σ) (σ * w) = gaussianPDFReal (x / σ) 1 w := by
    intro w; rw [gaussianPDFReal_def, gaussianPDFReal_def, coe_gaussianVar, NNReal.coe_one,
      mul_one, hsqrt_eq]
    dsimp only; rw [show -((σ * w - x) ^ 2) / (2 * σ ^ 2) = -((w - x / σ) ^ 2) / 2 by
      field_simp [hσ.ne']]
    have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hσ.ne', hs2p]
  have hIic_q : (∫ w in Set.Iic 0, gaussianPDFReal (x / σ) 1 w) = gaussianQ (x / σ) := by
    rw [gaussianQ_eq_integral_gaussianPDFReal, ← integral_Ici_eq_integral_Ioi,
      ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic]
    have hsub := integral_sub_left_eq_self
      (fun u : ℝ ↦ Set.indicator (Set.Ici (x / σ)) (gaussianPDFReal 0 1) u) volume (x / σ)
    refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans hsub
    by_cases hw : w ≤ 0
    · rw [Set.indicator_of_mem hw,
        Set.indicator_of_mem (show x / σ - w ∈ Set.Ici (x / σ) from by simp [hw])]
      simp only [gaussianPDFReal_def]; ring_nf
    · rw [Set.indicator_of_notMem hw,
        Set.indicator_of_notMem (show x / σ - w ∉ Set.Ici (x / σ) from by simp [hw])]
  have htail_eq : (∫ y in Set.Iio 0, gaussianPDFReal x (gaussianVar σ) y) = gaussianQ (x / σ) := by
    rw [← integral_Iic_eq_integral_Iio,
      integral_Iic_zero_scale_mul hσ (gaussianPDFReal x (gaussianVar σ)),
      ← integral_indicator measurableSet_Iic]
    have hcongr : (∫ w : ℝ, Set.indicator (Set.Iic 0)
        (fun w ↦ σ * gaussianPDFReal x (gaussianVar σ) (σ * w)) w) =
        ∫ w : ℝ, Set.indicator (Set.Iic 0) (gaussianPDFReal (x / σ) 1) w :=
      integral_congr_ae (ae_of_all _ fun w ↦ by by_cases hw : w ≤ 0 <;> simp [hw, hscale_pdf])
    rw [hcongr, integral_indicator measurableSet_Iic, hIic_q]
  have hlhs_eq : (∫ y in Set.Iio 0, gaussianPDFReal x (gaussianVar σ) y *
      (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + y ^ 2 / (2 * σ ^ 2))) =
      Real.log σ * gaussianQ (x / σ) + ∫ w in Set.Iic 0,
        gaussianPDFReal (x / σ) 1 w * (Real.log (Real.sqrt (2 * Real.pi)) + w ^ 2 / 2) := by
    rw [← integral_Iic_eq_integral_Iio,
      integral_Iic_zero_scale_mul hσ (fun t ↦ gaussianPDFReal x (gaussianVar σ) t *
        (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + t ^ 2 / (2 * σ ^ 2)))]
    have hrew : (fun w : ℝ ↦ σ * (gaussianPDFReal x (gaussianVar σ) (σ * w) *
        (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + (σ * w) ^ 2 / (2 * σ ^ 2)))) =
        fun w : ℝ ↦ Real.log σ * gaussianPDFReal (x / σ) 1 w +
          gaussianPDFReal (x / σ) 1 w * (Real.log (Real.sqrt (2 * Real.pi)) + w ^ 2 / 2) := by
      ext w
      rw [show σ * (gaussianPDFReal x (gaussianVar σ) (σ * w) *
          (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + (σ * w) ^ 2 / (2 * σ ^ 2))) =
          (σ * gaussianPDFReal x (gaussianVar σ) (σ * w)) *
            (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + (σ * w) ^ 2 / (2 * σ ^ 2)) by ring,
        hscale_pdf w, hlog_sqrt, show (σ * w) ^ 2 / (2 * σ ^ 2) = w ^ 2 / 2 by field_simp [hσ.ne']]
      ring
    have hi_a : IntegrableOn (fun w : ℝ ↦ Real.log σ * gaussianPDFReal (x / σ) 1 w)
        (Set.Iic 0) volume := (integrable_gaussianPDFReal (x / σ) 1).integrableOn.const_mul _
    have hi_b : IntegrableOn (fun w : ℝ ↦ gaussianPDFReal (x / σ) 1 w *
        (Real.log (Real.sqrt (2 * Real.pi)) + w ^ 2 / 2)) (Set.Iic 0) volume :=
      (((integrable_gaussianPDFReal (x / σ) 1).const_mul _).add
        ((integrable_sq_mul_gaussianPDFReal (x / σ) one_ne_zero).div_const 2)).congr
        (ae_of_all _ fun w ↦ by
          change Real.log (Real.sqrt (2 * Real.pi)) * gaussianPDFReal (x / σ) 1 w +
            w ^ 2 * gaussianPDFReal (x / σ) 1 w / 2 =
            gaussianPDFReal (x / σ) 1 w * (Real.log (Real.sqrt (2 * Real.pi)) + w ^ 2 / 2)
          ring) |>.integrableOn
    rw [hrew, integral_add hi_a hi_b, integral_const_mul, hIic_q]
  have hbound := integral_Iic_zero_gaussianPDFReal_mul_sq (div_nonneg hx hσ.le)
  have hlog_comb : Real.log σ + (Real.log (Real.sqrt (2 * Real.pi)) + 1 / 2) =
      Real.log (Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) := by
    have hrad : Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1) * σ := by
      rw [show 2 * Real.pi * Real.exp 1 * σ ^ 2 = (2 * Real.pi * Real.exp 1) * σ ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    rw [hrad, Real.log_mul (by positivity) hσ.ne',
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne',
      Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp]; ring
  rw [hlhs_eq, htail_eq, ← hlog_comb, add_mul]; linarith

private lemma integral_Ioi_eq_integral_Iio_sub (A : ℝ) (f : ℝ → ℝ) :
    (∫ y in Set.Ioi A, f y) = ∫ z in Set.Iio 0, f (A - z) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
  have hsub := integral_sub_left_eq_self
    (fun z : ℝ ↦ Set.indicator (Set.Iio 0) (fun t : ℝ ↦ f (A - t)) z) volume A
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hsub
  by_cases hy : A < y
  · rw [Set.indicator_of_mem hy,
      Set.indicator_of_mem (show A - y ∈ Set.Iio 0 from sub_neg.mpr hy), sub_sub_cancel]
  · rw [Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (show A - y ∉ Set.Iio 0 from by simp; linarith)]

/-- Scaled right-tail Gaussian quadratic cross-entropy bound on `(A, ∞)` for `x ≤ A` and
`0 < σ`. -/
theorem integral_Ioi_gaussianPDFReal_mul_sq_var {x A σ : ℝ} (hxA : x ≤ A) (hσ : 0 < σ) :
    ∫ y in Set.Ioi A, gaussianPDFReal x (gaussianVar σ) y *
      (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + (y - A) ^ 2 / (2 * σ ^ 2)) ≤
      Real.log (Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) *
        ∫ y in Set.Ioi A, gaussianPDFReal x (gaussianVar σ) y := by
  rw [integral_Ioi_eq_integral_Iio_sub A, integral_Ioi_eq_integral_Iio_sub A]
  have h1 : (∫ z in Set.Iio 0, gaussianPDFReal x (gaussianVar σ) (A - z) *
      (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + ((A - z) - A) ^ 2 / (2 * σ ^ 2))) =
      ∫ z in Set.Iio 0, gaussianPDFReal (A - x) (gaussianVar σ) z *
        (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + z ^ 2 / (2 * σ ^ 2)) :=
    setIntegral_congr_fun measurableSet_Iio fun z _ ↦ by
      rw [gaussianPDFReal_def, gaussianPDFReal_def,
        show ((A - z) - A) ^ 2 / (2 * σ ^ 2) = z ^ 2 / (2 * σ ^ 2) by ring]
      congr 2; ring_nf
  have h2 : (∫ z in Set.Iio 0, gaussianPDFReal x (gaussianVar σ) (A - z)) =
      ∫ z in Set.Iio 0, gaussianPDFReal (A - x) (gaussianVar σ) z :=
    setIntegral_congr_fun measurableSet_Iio fun z _ ↦ by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]; ring_nf
  rw [h1, h2]; exact integral_Iio_zero_gaussianPDFReal_mul_sq_var (sub_nonneg.mpr hxA) hσ

private lemma integral_set_eq_integral_indicator_mul {s : Set ℝ} (hs : MeasurableSet s)
    (f g : ℝ → ℝ) : (∫ y in s, f y * g y) = ∫ y : ℝ, f y * s.indicator g y := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); by_cases hy : y ∈ s <;> simp [hy]

private lemma integral_smoothedPDF_mul_eq_integral_and_integrable {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (C : ℝ) (hφ_bound : ∀ y : ℝ, |φ y| ≤ C * (1 + y ^ 2)) :
    Integrable (fun x : ℝ ↦ ∫ y : ℝ, gaussianPDFReal x (gaussianVar σ) y * φ y) μ ∧
      ∫ y : ℝ, gaussianSmoothedPDF μ (σ ^ 2) y * φ y =
        ∫ x : ℝ, (∫ y : ℝ, gaussianPDFReal x (gaussianVar σ) y * φ y) ∂μ := by
  set v : ℝ≥0 := gaussianVar σ; have hv : v ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  have hv_eq : (σ ^ 2).toNNReal = v := by ext; simp [v, Real.coe_toNNReal _ (sq_nonneg σ)]
  let F : ℝ → ℝ → ℝ := fun x y ↦ φ y * gaussianPDFReal x v y
  have hm_prod : Measurable (Function.uncurry F) := by
    refine (hφ_meas.comp measurable_snd).mul ?_; simp only [gaussianPDFReal_def]; fun_prop
  have hi_dom_y : ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ C * ((1 + y ^ 2) * gaussianPDFReal x v y)) volume := fun x ↦
    (((integrable_gaussianPDFReal x v).add (integrable_sq_mul_gaussianPDFReal x hv)).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)).const_mul C
  have hpt_dom : ∀ x y : ℝ, ‖F x y‖ ≤ C * ((1 + y ^ 2) * gaussianPDFReal x v y) := fun x y ↦ by
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg x v y)]
    exact (mul_le_mul_of_nonneg_right (hφ_bound y)
      (gaussianPDFReal_nonneg x v y)).trans_eq (by ring)
  have hint_y : ∀ x : ℝ, Integrable (fun y : ℝ ↦ F x y) volume := fun x ↦
    (hi_dom_y x).mono' (hm_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hpt_dom x))
  have hint_x : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖F x y‖ ∂volume) μ := by
    have hdom_x : Integrable (fun x : ℝ ↦ C * (1 + (x ^ 2 + σ ^ 2))) μ :=
      ((integrable_const (1 : ℝ)).add (h2.integrable_sq.add (integrable_const (σ ^ 2)))).const_mul C
    refine hdom_x.mono' hm_prod.norm.aestronglyMeasurable.integral_prod_right'
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heval_dom : (∫ y : ℝ, C * ((1 + y ^ 2) * gaussianPDFReal x v y)) =
        C * (1 + (x ^ 2 + σ ^ 2)) := by
      rw [integral_const_mul, show (fun y : ℝ ↦ (1 + y ^ 2) * gaussianPDFReal x v y) =
          fun y : ℝ ↦ gaussianPDFReal x v y + y ^ 2 * gaussianPDFReal x v y from
          funext fun y ↦ by ring,
        integral_add (integrable_gaussianPDFReal x v) (integrable_sq_mul_gaussianPDFReal x hv),
        integral_gaussianPDFReal_eq_one x hv,
        show ∫ y : ℝ, y ^ 2 * gaussianPDFReal x v y = x ^ 2 + σ ^ 2 by
          have hsq_g := TauCeti.Probability.integral_sq_gaussianReal x v
          rw [integral_gaussianReal_eq_integral_smul hv] at hsq_g
          have hsq_g' : ∫ y : ℝ, y ^ 2 * gaussianPDFReal x v y =
              ∫ y : ℝ, gaussianPDFReal x v y • y ^ 2 :=
            integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
          rw [hsq_g', hsq_g, coe_gaussianVar, add_comm]]
    exact (integral_mono (hint_y x).norm (hi_dom_y x) (hpt_dom x)).trans_eq heval_dom
  have hprod : Integrable (Function.uncurry F) (μ.prod volume) :=
    (integrable_prod_iff hm_prod.aestronglyMeasurable).mpr ⟨ae_of_all _ hint_y, hint_x⟩
  refine ⟨hprod.integral_prod_left.congr
    (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)), ?_⟩
  have hswap := integral_integral_swap hprod
  have hlhs : (∫ y : ℝ, ∫ x : ℝ, F x y ∂μ) = ∫ y : ℝ, gaussianSmoothedPDF μ (σ ^ 2) y * φ y :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [F]; rw [integral_const_mul, gaussianSmoothedPDF_def, hv_eq, mul_comm])
  have hrhs : (∫ x : ℝ, ∫ y : ℝ, F x y ∂volume ∂μ) =
      ∫ x : ℝ, (∫ y : ℝ, gaussianPDFReal x v y * φ y) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _))
  rw [← hlhs, ← hrhs]; exact hswap.symm

private lemma integral_set_smoothedPDF_mul_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {σ : ℝ} (hσ : 0 < σ) {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hg_bound : ∀ y ∈ s, |g y| ≤ C * (1 + y ^ 2)) :
    Integrable (fun x : ℝ ↦ ∫ y in s, gaussianPDFReal x (gaussianVar σ) y * g y) μ ∧
      ∫ y in s, gaussianSmoothedPDF μ (σ ^ 2) y * g y =
        ∫ x : ℝ, (∫ y in s, gaussianPDFReal x (gaussianVar σ) y * g y) ∂μ := by
  have hbound : ∀ y : ℝ, |s.indicator g y| ≤ C * (1 + y ^ 2) := fun y ↦ by
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]; exact hg_bound y hy
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact mul_nonneg hC (by linarith [sq_nonneg y])
  obtain ⟨hint, hfub⟩ :=
    integral_smoothedPDF_mul_eq_integral_and_integrable h2 hσ (hg_meas.indicator hs) C hbound
  refine ⟨hint.congr (ae_of_all _ fun x ↦ (integral_set_eq_integral_indicator_mul hs _ g).symm), ?_⟩
  rw [integral_set_eq_integral_indicator_mul hs _ g, hfub]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (integral_set_eq_integral_indicator_mul hs _ g).symm)

/-- Lemma 2: tail cross-entropy bound against `highSNRTailDensity σ A`
outside `[0, A]` for any moment-constrained input `μ` when `0 < A` and `0 < σ`. -/
theorem integral_compl_Icc_smoothedPDF_mul_neg_log_tailDensity {μ : Measure ℝ}
    {α₁ α₂ A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hμ : IsMomentConstrainedInput μ α₁ α₂ A) :
    ∫ y in (Set.Icc 0 A)ᶜ,
      gaussianSmoothedPDF μ (σ ^ 2) y * (-Real.log (highSNRTailDensity σ A y)) ≤
      Real.log (Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) *
        ∫ y in (Set.Icc 0 A)ᶜ, gaussianSmoothedPDF μ (σ ^ 2) y := by
  let _ := hμ.isProbabilityMeasure; have hmem2 : MemLp id 2 μ := hμ.memLp_two hA.le
  set L : ℝ := Real.log (Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))
  set C₀ : ℝ := Real.log (Real.sqrt (2 * Real.pi * σ ^ 2))
  obtain ⟨hint_φ_l, hfub_φ_l⟩ := integral_set_smoothedPDF_mul_eq hmem2 hσ measurableSet_Iio
    (by fun_prop : Measurable fun y : ℝ ↦ C₀ + y ^ 2 / (2 * σ ^ 2)) (|C₀| + 2 / (2 * σ ^ 2))
    (by positivity) fun y _ ↦
    abs_add_sq_div_le C₀ (2 * σ ^ 2) y y (by positivity) (by linarith [sq_nonneg y])
  obtain ⟨hint_φ_r, hfub_φ_r⟩ := integral_set_smoothedPDF_mul_eq hmem2 hσ measurableSet_Ioi
    (by fun_prop : Measurable fun y : ℝ ↦ C₀ + (y - A) ^ 2 / (2 * σ ^ 2))
    (|C₀| + (1 + A ^ 2) / σ ^ 2) (by positivity) fun y _ ↦ by
      have h1 := abs_add_nonneg_le (a := C₀) (show 0 ≤ (y - A) ^ 2 / (2 * σ ^ 2) by positivity)
      have h2 : |C₀| ≤ |C₀| * (1 + y ^ 2) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg y])
      have h3 : (y - A) ^ 2 / (2 * σ ^ 2) ≤ ((1 + A ^ 2) / σ ^ 2) * (1 + y ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        calc (y - A) ^ 2 ≤ 2 * (1 + A ^ 2) * (1 + y ^ 2) := by
              nlinarith [sq_nonneg (y + A), sq_nonneg (A * y - 1)]
          _ = ((1 + A ^ 2) / σ ^ 2) * (1 + y ^ 2) * (2 * σ ^ 2) := by field_simp [hσ.ne']
      linarith
  obtain ⟨hint_ψ_l, hfub_ψ_l⟩ := integral_set_smoothedPDF_mul_eq hmem2 hσ measurableSet_Iio
    (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ)) 1 zero_le_one
    fun y _ ↦ by simp; linarith [sq_nonneg y]
  obtain ⟨hint_ψ_r, hfub_ψ_r⟩ := integral_set_smoothedPDF_mul_eq hmem2 hσ measurableSet_Ioi
    (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ)) 1 zero_le_one
    fun y _ ↦ by simp; linarith [sq_nonneg y]
  have hleft_ineq : (∫ y in Set.Iio 0, gaussianSmoothedPDF μ (σ ^ 2) y *
      (-Real.log (highSNRTailDensity σ A y))) ≤
      L * ∫ y in Set.Iio 0, gaussianSmoothedPDF μ (σ ^ 2) y := by
    rw [setIntegral_congr_fun measurableSet_Iio (fun y hy ↦ by
        rw [neg_log_highSNRTailDensity_of_lt_zero hA.le hσ hy]),
      hfub_φ_l, show (∫ y in Set.Iio 0, gaussianSmoothedPDF μ (σ ^ 2) y) =
        ∫ x : ℝ, (∫ y in Set.Iio 0, gaussianPDFReal x (gaussianVar σ) y) ∂μ by
        simpa using hfub_ψ_l, ← integral_const_mul]
    exact integral_mono_ae hint_φ_l (by simpa using hint_ψ_l.const_mul L)
      (hμ.ae_mem_Icc.mono fun x hx ↦ integral_Iio_zero_gaussianPDFReal_mul_sq_var hx.1 hσ)
  have hright_ineq : (∫ y in Set.Ioi A, gaussianSmoothedPDF μ (σ ^ 2) y *
      (-Real.log (highSNRTailDensity σ A y))) ≤
      L * ∫ y in Set.Ioi A, gaussianSmoothedPDF μ (σ ^ 2) y := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ by
        rw [neg_log_highSNRTailDensity_of_gt hA.le hσ hy]),
      hfub_φ_r, show (∫ y in Set.Ioi A, gaussianSmoothedPDF μ (σ ^ 2) y) =
        ∫ x : ℝ, (∫ y in Set.Ioi A, gaussianPDFReal x (gaussianVar σ) y) ∂μ by
        simpa using hfub_ψ_r, ← integral_const_mul]
    exact integral_mono_ae hint_φ_r (by simpa using hint_ψ_r.const_mul L)
      (hμ.ae_mem_Icc.mono fun x hx ↦ integral_Ioi_gaussianPDFReal_mul_sq_var hx.2 hσ)
  have hcompl_eq : (Set.Icc 0 A)ᶜ = Set.Iio 0 ∪ Set.Ioi A := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
    exact ⟨fun hy ↦ (lt_or_ge y 0).imp id hy, fun hy hy0' ↦ by rcases hy with h | h <;> linarith⟩
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi A) :=
    Set.disjoint_left.mpr fun y hy0 hyA ↦ by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hy0 hyA; linarith
  have hi_q : Integrable (gaussianSmoothedPDF μ (σ ^ 2)) volume :=
    integrable_gaussianSmoothedPDF μ (sq_pos_of_pos hσ)
  have hi_tail_log : IntegrableOn (fun y : ℝ ↦
      gaussianSmoothedPDF μ (σ ^ 2) y * (-Real.log (highSNRTailDensity σ A y)))
      (Set.Icc 0 A)ᶜ volume := by
    set K : ℝ := |C₀| + (1 + A ^ 2) / σ ^ 2 + 1 / σ ^ 2
    refine ((integrable_one_add_sq_mul_gaussianSmoothedPDF μ hmem2 (sq_pos_of_pos hσ)).const_mul
      K).integrableOn.mono' ?_ ?_
    · exact ((continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF μ (sq_pos_of_pos hσ) y).continuousAt).measurable.mul
        (Real.measurable_log.comp (measurable_highSNRTailDensity σ A)).neg).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with y hy
      have hq_pos := gaussianSmoothedPDF_pos μ (sq_pos_of_pos hσ) y
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq_pos]
      exact (mul_le_mul_of_nonneg_left (abs_neg_log_highSNRTailDensity_le hA.le hσ hy)
        hq_pos.le).trans_eq (by ring)
  rw [hcompl_eq,
    setIntegral_union hdisj measurableSet_Ioi
      (hi_tail_log.mono_set (by rw [hcompl_eq]; exact Set.subset_union_left))
      (hi_tail_log.mono_set (by rw [hcompl_eq]; exact Set.subset_union_right)),
    setIntegral_union hdisj measurableSet_Ioi hi_q.integrableOn hi_q.integrableOn]
  linarith

/-- Lemma 3: truncated output first-moment upper bound on `[0, A]`
for any moment-constrained input `μ` when `0 ≤ A` and `0 < σ`. -/
theorem integral_Icc_smoothedPDF_mul_id_le {μ : Measure ℝ} {α₁ α₂ A σ : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hμ : IsMomentConstrainedInput μ α₁ α₂ A) :
    ∫ y in Set.Icc 0 A, y * gaussianSmoothedPDF μ (σ ^ 2) y ≤
      (∫ x, x ∂μ) + σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-A ^ 2 / (2 * σ ^ 2))) := by
  let _ := hμ.isProbabilityMeasure; have hmem2 : MemLp id 2 μ := hμ.memLp_two hA
  set v : ℝ≥0 := gaussianVar σ; have hv : v ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  set C_err : ℝ := σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-A ^ 2 / (2 * σ ^ 2)))
  obtain ⟨hint1, hfub⟩ := integral_set_smoothedPDF_mul_eq hmem2 hσ measurableSet_Icc
    measurable_id A hA fun y hy ↦ by
      change |y| ≤ A * (1 + y ^ 2); rw [abs_of_nonneg hy.1]
      exact hy.2.trans (le_mul_of_one_le_right hA (by linarith [sq_nonneg y]))
  have hlhs_eq : (∫ y in Set.Icc 0 A, y * gaussianSmoothedPDF μ (σ ^ 2) y) =
      ∫ x : ℝ, (∫ y in Set.Icc 0 A, y * gaussianPDFReal x v y) ∂μ := by
    rw [show (∫ y in Set.Icc 0 A, y * gaussianSmoothedPDF μ (σ ^ 2) y) =
        ∫ y in Set.Icc 0 A, gaussianSmoothedPDF μ (σ ^ 2) y * id y from
        setIntegral_congr_fun measurableSet_Icc fun y _ ↦ mul_comm _ _, hfub]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ mul_comm _ _)
  have hint1' : Integrable (fun x : ℝ ↦ ∫ y in Set.Icc 0 A, y * gaussianPDFReal x v y) μ :=
    hint1.congr (ae_of_all _ fun x ↦ setIntegral_congr_fun measurableSet_Icc fun y _ ↦ mul_comm _ _)
  have hinner_le : ∀ x ∈ Set.Icc 0 A,
      (∫ y in Set.Icc 0 A, y * gaussianPDFReal x v y) ≤ x + C_err := by
    intro x hx
    have hi_sub : Integrable (fun y : ℝ ↦ (y - x) * gaussianPDFReal x v y) volume := by
      have hi0 := integrable_id_mul_gaussianPDFReal 0 hv
      have hpt : (fun y : ℝ ↦ (fun u : ℝ ↦ u * gaussianPDFReal 0 v u) (y - x)) =
          fun y : ℝ ↦ (y - x) * gaussianPDFReal x v y := funext fun y ↦ by
        change (y - x) * gaussianPDFReal 0 v (y - x) = (y - x) * gaussianPDFReal x v y
        rw [gaussianPDFReal_def, gaussianPDFReal_def]; simp
      exact hpt ▸ ((measurePreserving_sub_right volume x).integrable_comp hi0.aestronglyMeasurable
        |>.mpr hi0)
    have hi_mul : Integrable (fun y : ℝ ↦ x * gaussianPDFReal x v y) volume :=
      (integrable_gaussianPDFReal x v).const_mul x
    have hsplit : (∫ y in Set.Icc 0 A, y * gaussianPDFReal x v y) =
        (∫ y in Set.Icc 0 A, (y - x) * gaussianPDFReal x v y) +
          x * (∫ y in Set.Icc 0 A, gaussianPDFReal x v y) := by
      rw [show (fun y : ℝ ↦ y * gaussianPDFReal x v y) =
          fun y : ℝ ↦ (y - x) * gaussianPDFReal x v y + x * gaussianPDFReal x v y from
          funext fun y ↦ by ring,
        integral_add hi_sub.integrableOn hi_mul.integrableOn, integral_const_mul]
    have hterm2 : x * (∫ y in Set.Icc 0 A, gaussianPDFReal x v y) ≤ x := by
      have hle1 : ∫ y in Set.Icc 0 A, gaussianPDFReal x v y ≤ 1 :=
        (setIntegral_le_integral (integrable_gaussianPDFReal x v)
          (ae_of_all _ fun y ↦ gaussianPDFReal_nonneg x v y)).trans_eq
          (integral_gaussianPDFReal_eq_one x hv)
      simpa using mul_le_mul_of_nonneg_left hle1 hx.1
    have hterm1 : (∫ y in Set.Icc 0 A, (y - x) * gaussianPDFReal x v y) ≤ C_err := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA]
      have hd : ∀ y ∈ Set.uIcc 0 A, HasDerivAt (fun t : ℝ ↦ -(σ ^ 2) * gaussianPDFReal x v t)
          ((y - x) * gaussianPDFReal x v y) y := fun y _ ↦
        ((hasDerivAt_gaussianPDFReal x v y).const_mul (-(σ ^ 2))).congr_deriv
          (by rw [coe_gaussianVar]; field_simp [hσ.ne'])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop :
        Continuous fun y : ℝ ↦ (y - x) * gaussianPDFReal x v y).intervalIntegrable 0 A)
      have hsqrt_eq : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      have hpdf_val : ∀ u : ℝ, σ ^ 2 * gaussianPDFReal x v u =
          (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2)) := by
        intro u; rw [gaussianPDFReal_def, coe_gaussianVar, hsqrt_eq]
        have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hσ.ne', hs2p]
      rw [hftc, show -(σ ^ 2) * gaussianPDFReal x v A - -(σ ^ 2) * gaussianPDFReal x v 0 =
          σ ^ 2 * gaussianPDFReal x v 0 - σ ^ 2 * gaussianPDFReal x v A by ring,
        hpdf_val 0, hpdf_val A]
      have hexp0 : Real.exp (-(0 - x) ^ 2 / (2 * σ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hexpA : Real.exp (-A ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(A - x) ^ 2 / (2 * σ ^ 2)) := by
        rw [Real.exp_le_exp]; exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2])
          (by positivity)
      have hpref : 0 ≤ σ / Real.sqrt (2 * Real.pi) := by positivity
      dsimp only [C_err]
      calc (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(0 - x) ^ 2 / (2 * σ ^ 2)) -
            (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(A - x) ^ 2 / (2 * σ ^ 2))
          ≤ (σ / Real.sqrt (2 * Real.pi)) * 1 -
              (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-A ^ 2 / (2 * σ ^ 2)) := by gcongr
        _ = σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-A ^ 2 / (2 * σ ^ 2))) := by ring
    linarith
  rw [hlhs_eq]
  calc ∫ x : ℝ, (∫ y in Set.Icc 0 A, y * gaussianPDFReal x v y) ∂μ
      ≤ ∫ x : ℝ, (x + C_err) ∂μ :=
        integral_mono_ae hint1' ((hμ.integrable_id hA).add (integrable_const C_err))
          (hμ.ae_mem_Icc.mono hinner_le)
    _ = (∫ x, x ∂μ) + C_err := by
        rw [integral_add (hμ.integrable_id hA) (integrable_const C_err), integral_const,
          probReal_univ, one_smul]

/-- Lemma 3: truncated output second-moment upper bound on `[0, A]`
for any moment-constrained input `μ` when `0 ≤ A` and `0 < σ`. -/
theorem integral_Icc_smoothedPDF_mul_sq_le {μ : Measure ℝ} {α₁ α₂ A σ : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hμ : IsMomentConstrainedInput μ α₁ α₂ A) :
    ∫ y in Set.Icc 0 A, y ^ 2 * gaussianSmoothedPDF μ (σ ^ 2) y ≤ (∫ x, x ^ 2 ∂μ) + σ ^ 2 := by
  let _ := hμ.isProbabilityMeasure
  have hmem2 : MemLp id 2 μ := hμ.memLp_two hA; have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  calc ∫ y in Set.Icc 0 A, y ^ 2 * gaussianSmoothedPDF μ (σ ^ 2) y
      ≤ ∫ y : ℝ, y ^ 2 * gaussianSmoothedPDF μ (σ ^ 2) y :=
        setIntegral_le_integral (integrable_sq_mul_gaussianSmoothedPDF μ hmem2 hσ2)
          (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg y) (gaussianSmoothedPDF_pos μ hσ2 y).le)
    _ = (∫ x, x ^ 2 ∂μ) + σ ^ 2 := integral_sq_mul_gaussianSmoothedPDF μ hmem2 hσ2

private lemma abs_neg_log_upper_piece_le {σ A l₁ l₂ τ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hτ0 : 0 < τ) (hτ1 : τ < 1) (y : ℝ) :
    |-Real.log (Set.indicator (Set.Icc 0 A) (fun t ↦ τ * highSNRLowerDensity l₁ l₂ A t) y +
      Set.indicator (Set.Icc 0 A)ᶜ (fun t ↦ (1 - τ) * highSNRTailDensity σ A t) y)| ≤
      (|Real.log (A * zeta 0 l₁ l₂ / τ)| + l₁ / A + l₂ / A ^ 2 +
        (|-Real.log (1 - τ)| + |Real.log (Real.sqrt (2 * Real.pi * σ ^ 2))| +
          (1 + A ^ 2) / σ ^ 2 + 1 / σ ^ 2)) * (1 + y ^ 2) := by
  set Z₀ : ℝ := zeta 0 l₁ l₂; have hAZ₀ : 0 < A * Z₀ := mul_pos hA (zeta_pos 0 l₁ l₂)
  set C₀ : ℝ := Real.log (Real.sqrt (2 * Real.pi * σ ^ 2))
  set K : ℝ := |Real.log (A * Z₀ / τ)| + l₁ / A + l₂ / A ^ 2 +
    (|-Real.log (1 - τ)| + |C₀| + (1 + A ^ 2) / σ ^ 2 + 1 / σ ^ 2)
  by_cases hy : y ∈ Set.Icc 0 A
  · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero,
      highSNRLowerDensity_of_mem_Icc hy,
      show τ * ((A * Z₀)⁻¹ * Real.exp (-(l₁ / A) * y - (l₂ / A ^ 2) * y ^ 2)) =
        (A * Z₀ / τ)⁻¹ * Real.exp (-(l₁ / A) * y - (l₂ / A ^ 2) * y ^ 2) by
        field_simp [hτ0.ne', hAZ₀.ne'],
      Real.log_mul (inv_pos.mpr (div_pos hAZ₀ hτ0)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    have hnn : 0 ≤ (l₁ / A) * y + (l₂ / A ^ 2) * y ^ 2 :=
      add_nonneg (mul_nonneg (div_nonneg hl₁ hA.le) hy.1)
        (mul_nonneg (div_nonneg hl₂ (sq_nonneg A)) (sq_nonneg y))
    have h1 : |-( -Real.log (A * Z₀ / τ) + (-(l₁ / A) * y - (l₂ / A ^ 2) * y ^ 2))| ≤
        |Real.log (A * Z₀ / τ)| + (l₁ / A) * y + (l₂ / A ^ 2) * y ^ 2 := by
      rw [show -( -Real.log (A * Z₀ / τ) + (-(l₁ / A) * y - (l₂ / A ^ 2) * y ^ 2)) =
          Real.log (A * Z₀ / τ) + ((l₁ / A) * y + (l₂ / A ^ 2) * y ^ 2) by ring]
      linarith [abs_add_nonneg_le (a := Real.log (A * Z₀ / τ)) hnn]
    have ha : |Real.log (A * Z₀ / τ)| ≤ |Real.log (A * Z₀ / τ)| * (1 + y ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg y])
    have hb : (l₁ / A) * y ≤ (l₁ / A) * (1 + y ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - 1 / 2)]) (div_nonneg hl₁ hA.le)
    have hc' : (l₂ / A ^ 2) * y ^ 2 ≤ (l₂ / A ^ 2) * (1 + y ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hl₂ (sq_nonneg A))
    refine h1.trans ((by linarith : |Real.log (A * Z₀ / τ)| + (l₁ / A) * y + (l₂ / A ^ 2) * y ^ 2 ≤
        (|Real.log (A * Z₀ / τ)| + l₁ / A + l₂ / A ^ 2) * (1 + y ^ 2)).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    dsimp only [K]; linarith [show 0 ≤ |-Real.log (1 - τ)| + |C₀| +
      (1 + A ^ 2) / σ ^ 2 + 1 / σ ^ 2 by positivity]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy, zero_add,
      Real.log_mul (sub_pos.mpr hτ1).ne' (highSNRTailDensity_pos_of_notMem_Icc hA.le hσ hy).ne']
    have h1 : |-(Real.log (1 - τ) + Real.log (highSNRTailDensity σ A y))| ≤
        |-Real.log (1 - τ)| + |-Real.log (highSNRTailDensity σ A y)| := by
      rw [show -(Real.log (1 - τ) + Real.log (highSNRTailDensity σ A y)) =
          -Real.log (1 - τ) + -Real.log (highSNRTailDensity σ A y) by ring]
      exact abs_add_le _ _
    have h2 : |-Real.log (1 - τ)| ≤ |-Real.log (1 - τ)| * (1 + y ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg y])
    refine h1.trans ((add_le_add h2 (abs_neg_log_highSNRTailDensity_le hA.le hσ hy)).trans ?_)
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [K, C₀]; linarith [show 0 ≤ |Real.log (A * Z₀ / τ)| + l₁ / A + l₂ / A ^ 2 by
      positivity]

/-- Non-asymptotic high-SNR capacity upper bound (`\label{eq:u}` pre-limit bound) for all
`0 < A`, `0 < σ`, `0 ≤ α₁, α₂`, and `0 ≤ l₁, l₂`. -/
theorem highSNR_upper_bound {σ α₁ α₂ A l₁ l₂ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) ≤
      Real.log (1 + Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2) / (A * zeta 0 l₁ l₂)) +
        Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ +
        l₁ * (σ / (A * Real.sqrt (2 * Real.pi))) + l₂ * (σ ^ 2 / A ^ 2) := by
  rw [sub_le_iff_le_add]
  refine channelCapacity_le hA.le hα₁ hα₂ fun μ hμ ↦ ?_
  let _ := hμ.isProbabilityMeasure
  have hmem2 : MemLp id 2 μ := hμ.memLp_two hA.le; have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set c : ℝ := Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set Z₀ : ℝ := zeta 0 l₁ l₂; have hZ₀ : 0 < Z₀ := zeta_pos 0 l₁ l₂
  have hAZ₀ : 0 < A * Z₀ := mul_pos hA hZ₀
  set τ : ℝ := (A * Z₀) / (A * Z₀ + c)
  have hτ_pos : 0 < τ := div_pos hAZ₀ (by positivity)
  have hτ_lt : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1mτ : 1 - τ = c / (A * Z₀ + c) := by
    dsimp only [τ]; field_simp [(by positivity : A * Z₀ + c ≠ 0)]; ring
  have h1mτ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt
  set q : ℝ → ℝ := gaussianSmoothedPDF μ (σ ^ 2)
  set fY : ℝ → ℝ := highSNROutputUpperDensity τ l₁ l₂ σ A
  let g : ℝ → ℝ := fun y ↦
    Set.indicator (Set.Icc 0 A) (fun t ↦ τ * highSNRLowerDensity l₁ l₂ A t) y +
      Set.indicator (Set.Icc 0 A)ᶜ (fun t ↦ (1 - τ) * highSNRTailDensity σ A t) y
  have hg_meas : Measurable g :=
    ((measurable_highSNRLowerDensity l₁ l₂ A).const_mul τ).indicator measurableSet_Icc |>.add
      (((measurable_highSNRTailDensity σ A).const_mul (1 - τ)).indicator measurableSet_Icc.compl)
  have hg_pos : ∀ y : ℝ, 0 < g y := fun y ↦ by
    dsimp only [g]; by_cases hy : y ∈ Set.Icc 0 A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy),
        add_zero, highSNRLowerDensity_of_mem_Icc hy]
      exact mul_pos hτ_pos (mul_pos (inv_pos.mpr hAZ₀) (Real.exp_pos _))
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy, zero_add]
      exact mul_pos h1mτ_pos (highSNRTailDensity_pos_of_notMem_Icc hA.le hσ hy)
  have hg_le_fY : ∀ y : ℝ, g y ≤ fY y := fun y ↦ by
    dsimp only [g, fY, highSNROutputUpperDensity]; by_cases hy : y ∈ Set.Icc 0 A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
      exact le_add_of_nonneg_right (mul_nonneg h1mτ_pos.le (highSNRTailDensity_nonneg σ A y))
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy, zero_add]
      exact le_add_of_nonneg_left (mul_nonneg hτ_pos.le (highSNRLowerDensity_nonneg l₁ l₂ A y))
  have hg_Icc : ∀ y ∈ Set.Icc 0 A,
      -Real.log (g y) = Real.log (A * Z₀ / τ) + (l₁ / A) * y + (l₂ / A ^ 2) * y ^ 2 := fun y hy ↦ by
    dsimp only [g]
    rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero,
      highSNRLowerDensity_of_mem_Icc hy,
      show τ * ((A * Z₀)⁻¹ * Real.exp (-(l₁ / A) * y - (l₂ / A ^ 2) * y ^ 2)) =
        (A * Z₀ / τ)⁻¹ * Real.exp (-(l₁ / A) * y - (l₂ / A ^ 2) * y ^ 2) by
        field_simp [hτ_pos.ne', hAZ₀.ne'],
      Real.log_mul (inv_pos.mpr (div_pos hAZ₀ hτ_pos)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]; ring
  have hg_compl : ∀ y ∈ (Set.Icc 0 A)ᶜ,
      -Real.log (g y) = -Real.log (1 - τ) + (-Real.log (highSNRTailDensity σ A y)) := fun y hy ↦ by
    dsimp only [g]
    rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy, zero_add,
      Real.log_mul h1mτ_pos.ne' (highSNRTailDensity_pos_of_notMem_Icc hA.le hσ hy).ne']; ring
  have hi_qg : Integrable (fun y : ℝ ↦ q y * (-Real.log (g y))) volume := by
    set K : ℝ := |Real.log (A * Z₀ / τ)| + l₁ / A + l₂ / A ^ 2 +
      (|-Real.log (1 - τ)| + |Real.log (Real.sqrt (2 * Real.pi * σ ^ 2))| +
        (1 + A ^ 2) / σ ^ 2 + 1 / σ ^ 2)
    refine ((integrable_one_add_sq_mul_gaussianSmoothedPDF μ hmem2 hσ2).const_mul K).mono'
      ((continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF μ hσ2 y).continuousAt).measurable.mul
        (Real.measurable_log.comp hg_meas).neg).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hq_pos := gaussianSmoothedPDF_pos μ hσ2 y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq_pos]
    exact (mul_le_mul_of_nonneg_left (abs_neg_log_upper_piece_le hA hσ hl₁ hl₂ hτ_pos hτ_lt y)
      hq_pos.le).trans_eq (by ring)
  have hgibb_pt : ∀ y : ℝ,
      q y * (-Real.log (q y)) ≤ q y * (-Real.log (g y)) + (fY y - q y) := fun y ↦ by
    have hq_pos : 0 < q y := gaussianSmoothedPDF_pos μ hσ2 y
    have hfY_pos : 0 < fY y := highSNROutputUpperDensity_pos hτ_pos hτ_lt hA hσ y
    have hlog_div := Real.log_le_sub_one_of_pos (div_pos hfY_pos hq_pos)
    rw [Real.log_div hfY_pos.ne' hq_pos.ne'] at hlog_div
    have hmul : q y * (Real.log (fY y) - Real.log (q y)) ≤ fY y - q y :=
      (mul_le_mul_of_nonneg_left hlog_div hq_pos.le).trans_eq (by field_simp [hq_pos.ne'])
    have hmul_g : q y * (-Real.log (fY y)) ≤ q y * (-Real.log (g y)) :=
      mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (hg_pos y) (hg_le_fY y))) hq_pos.le
    linarith
  have hi_neg_qlog : Integrable (fun y : ℝ ↦ q y * (-Real.log (q y))) volume :=
    (integrable_gaussianSmoothedNegentropy μ hmem2 hσ2).neg.congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.neg_apply]; ring)
  have hi_q : Integrable q volume := integrable_gaussianSmoothedPDF μ hσ2
  have hi_fY : Integrable fY volume := integrable_highSNROutputUpperDensity τ l₁ l₂ σ A
  have hint_gibbs : ∫ y : ℝ, q y * (-Real.log (q y)) ≤ ∫ y : ℝ, q y * (-Real.log (g y)) := by
    have hsub_int : Integrable (fun y : ℝ ↦ fY y - q y) volume := hi_fY.sub hi_q
    have hmono := integral_mono hi_neg_qlog (hi_qg.add hsub_int) hgibb_pt
    have hadd_eq : (∫ x : ℝ, ((fun y ↦ q y * (-Real.log (g y))) + fun y ↦ fY y - q y) x) =
        (∫ y : ℝ, q y * (-Real.log (g y))) + ∫ y : ℝ, (fY y - q y) := integral_add hi_qg hsub_int
    have hzero : ∫ y : ℝ, (fY y - q y) = 0 := by
      rw [integral_sub hi_fY hi_q, integral_highSNROutputUpperDensity_eq_one hA hσ,
        integral_gaussianSmoothedPDF_eq_one μ hσ2, sub_self]
    linarith
  have hi_yq : Integrable (fun y : ℝ ↦ y * q y) volume := by
    refine (integrable_one_add_sq_mul_gaussianSmoothedPDF μ hmem2 hσ2).mono'
      (((by fun_prop : Continuous fun y : ℝ ↦ y).mul (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF μ hσ2 y).continuousAt)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    have hq_pos := gaussianSmoothedPDF_pos μ hσ2 y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq_pos]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]) hq_pos.le
  have hi_y2q : Integrable (fun y : ℝ ↦ y ^ 2 * q y) volume :=
    integrable_sq_mul_gaussianSmoothedPDF μ hmem2 hσ2
  have hIcc_eval : (∫ y in Set.Icc 0 A, q y * (-Real.log (g y))) =
      Real.log (A * Z₀ / τ) * (∫ y in Set.Icc 0 A, q y) + (l₁ / A) * (∫ y in Set.Icc 0 A, y * q y) +
        (l₂ / A ^ 2) * (∫ y in Set.Icc 0 A, y ^ 2 * q y) := by
    have h12 : Integrable (fun y : ℝ ↦ Real.log (A * Z₀ / τ) * q y + (l₁ / A) * (y * q y))
        volume := (hi_q.const_mul _).add (hi_yq.const_mul _)
    have hcongr : (∫ y in Set.Icc 0 A, q y * (-Real.log (g y))) =
        ∫ y in Set.Icc 0 A,
          (Real.log (A * Z₀ / τ) * q y + (l₁ / A) * (y * q y)) + (l₂ / A ^ 2) * (y ^ 2 * q y) :=
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by rw [hg_Icc y hy]; ring
    rw [hcongr, integral_add h12.integrableOn (hi_y2q.const_mul (l₂ / A ^ 2)).integrableOn,
      integral_add (hi_q.const_mul (Real.log (A * Z₀ / τ))).integrableOn
        (hi_yq.const_mul (l₁ / A)).integrableOn,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hcompl_eval : (∫ y in (Set.Icc 0 A)ᶜ, q y * (-Real.log (g y))) ≤
      Real.log (c / (1 - τ)) * (∫ y in (Set.Icc 0 A)ᶜ, q y) := by
    have hi_tail : IntegrableOn
        (fun y : ℝ ↦ q y * (-Real.log (highSNRTailDensity σ A y))) (Set.Icc 0 A)ᶜ volume :=
      ((hi_qg.integrableOn).add (hi_q.integrableOn.const_mul (Real.log (1 - τ)))).congr_fun
        (fun y hy ↦ by dsimp only [Pi.add_apply]; rw [hg_compl y hy]; ring) measurableSet_Icc.compl
    have hcongr : (∫ y in (Set.Icc 0 A)ᶜ, q y * (-Real.log (g y))) = ∫ y in (Set.Icc 0 A)ᶜ,
        (-Real.log (1 - τ)) * q y + q y * (-Real.log (highSNRTailDensity σ A y)) :=
      setIntegral_congr_fun measurableSet_Icc.compl fun y hy ↦ by rw [hg_compl y hy]; ring
    rw [hcongr, integral_add (hi_q.const_mul (-Real.log (1 - τ))).integrableOn hi_tail,
      integral_const_mul]
    have hlem2 := integral_compl_Icc_smoothedPDF_mul_neg_log_tailDensity hA hσ hμ
    have hlog_div : -Real.log (1 - τ) + Real.log c = Real.log (c / (1 - τ)) := by
      rw [Real.log_div hc.ne' h1mτ_pos.ne']; ring
    calc (-Real.log (1 - τ)) * (∫ y in (Set.Icc 0 A)ᶜ, q y) +
          ∫ y in (Set.Icc 0 A)ᶜ, q y * (-Real.log (highSNRTailDensity σ A y))
        ≤ (-Real.log (1 - τ)) * (∫ y in (Set.Icc 0 A)ᶜ, q y) +
            Real.log c * (∫ y in (Set.Icc 0 A)ᶜ, q y) := by linarith
      _ = Real.log (c / (1 - τ)) * (∫ y in (Set.Icc 0 A)ᶜ, q y) := by rw [← add_mul, hlog_div]
  have hprob_split : (∫ y in Set.Icc 0 A, q y) + (∫ y in (Set.Icc 0 A)ᶜ, q y) = 1 := by
    rw [integral_add_compl measurableSet_Icc hi_q, integral_gaussianSmoothedPDF_eq_one μ hσ2]
  have hlem3_id : (l₁ / A) * (∫ y in Set.Icc 0 A, y * q y) ≤
      l₁ * α₁ + l₁ * (σ / (A * Real.sqrt (2 * Real.pi))) := by
    have h1 := integral_Icc_smoothedPDF_mul_id_le hA.le hσ hμ
    have h2 : (∫ x, x ∂μ) + σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-A ^ 2 / (2 * σ ^ 2))) ≤
        α₁ * A + σ / Real.sqrt (2 * Real.pi) := by
      have hexp_pos : 0 < Real.exp (-A ^ 2 / (2 * σ ^ 2)) := Real.exp_pos _
      linarith [hμ.integral_id_le, mul_le_mul_of_nonneg_left
        (by linarith : 1 - Real.exp (-A ^ 2 / (2 * σ ^ 2)) ≤ 1)
        (by positivity : 0 ≤ σ / Real.sqrt (2 * Real.pi))]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg hl₁ hA.le)).trans_eq
      (by field_simp [hA.ne'])
  have hlem3_sq : (l₂ / A ^ 2) * (∫ y in Set.Icc 0 A, y ^ 2 * q y) ≤
      l₂ * α₂ + l₂ * (σ ^ 2 / A ^ 2) := by
    have h1 := integral_Icc_smoothedPDF_mul_sq_le hA.le hσ hμ
    have h2 : (∫ x, x ^ 2 ∂μ) + σ ^ 2 ≤ α₂ * A ^ 2 + σ ^ 2 := by linarith [hμ.integral_sq_le]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2)
      (div_nonneg hl₂ (sq_nonneg A))).trans_eq (by field_simp [hA.ne'])
  have hqg_ub : ∫ y : ℝ, q y * (-Real.log (g y)) ≤ Real.log (A * Z₀ + c) + l₁ * α₁ + l₂ * α₂ +
      l₁ * (σ / (A * Real.sqrt (2 * Real.pi))) + l₂ * (σ ^ 2 / A ^ 2) := by
    rw [← integral_add_compl measurableSet_Icc hi_qg, hIcc_eval, show A * Z₀ / τ = A * Z₀ + c by
      dsimp only [τ]; field_simp [hAZ₀.ne', (by positivity : A * Z₀ + c ≠ 0)]]
    rw [show c / (1 - τ) = A * Z₀ + c by
      rw [h1mτ]; field_simp [hc.ne', (by positivity : A * Z₀ + c ≠ 0)]] at hcompl_eval
    have hcombine : Real.log (A * Z₀ + c) * (∫ y in Set.Icc 0 A, q y) +
        Real.log (A * Z₀ + c) * (∫ y in (Set.Icc 0 A)ᶜ, q y) = Real.log (A * Z₀ + c) := by
      rw [← mul_add, hprob_split, mul_one]
    linarith
  obtain ⟨_, _, _, hmi⟩ := toReal_channelMutualInfo_gaussianChannelKernel_eq_diffEntropy μ hmem2 hσ
  have hvar_eq : gaussianVar σ = (σ ^ 2).toNNReal := by ext; simp [Real.coe_toNNReal _ hσ2.le]
  have hdiff_eq : (diffEntropy (μ ∗ gaussianReal 0 (gaussianVar σ))).toReal =
      ∫ y : ℝ, q y * (-Real.log (q y)) := by
    rw [hvar_eq, diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy hmem2 hσ2,
      EReal.toReal_coe, gaussianSmoothedNegentropy_def, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hlog_c : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) = Real.log c := by
    rw [Real.log_sqrt (by positivity), inv_mul_eq_div]
  have hlog_rhs : Real.log (A * Z₀ + c) - Real.log c =
      Real.log (1 + c / (A * Z₀)) + Real.log Z₀ + Real.log (A / c) := by
    rw [← Real.log_div (by positivity) hc.ne', ← Real.log_mul (by positivity) hZ₀.ne',
      ← Real.log_mul (by positivity) (div_pos hA hc).ne']
    congr 1; field_simp [hA.ne', hc.ne', hZ₀.ne']
  linarith

private lemma tendsto_highSNR_upper_bound_rhs (σ α₁ α₂ l₁ l₂ : ℝ) :
    Tendsto (fun A : ℝ ↦
        Real.log (1 + Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2) / (A * zeta 0 l₁ l₂)) +
          Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ +
          l₁ * (σ / (A * Real.sqrt (2 * Real.pi))) + l₂ * (σ ^ 2 / A ^ 2))
      atTop (nhds (Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂)) := by
  set c : ℝ := Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)
  have hz0 : 0 < zeta 0 l₁ l₂ := zeta_pos 0 l₁ l₂
  have h_inv1 : Tendsto (fun A : ℝ ↦ c / (A * zeta 0 l₁ l₂)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hz0)
  have h_log : Tendsto (fun A : ℝ ↦ Real.log (1 + c / (A * zeta 0 l₁ l₂))) atTop (nhds 0) := by
    have h1 : Tendsto (fun A : ℝ ↦ 1 + c / (A * zeta 0 l₁ l₂)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add h_inv1
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have h_inv2 : Tendsto (fun A : ℝ ↦ l₁ * (σ / (A * Real.sqrt (2 * Real.pi)))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)))).const_mul l₁
  have h_inv3 : Tendsto (fun A : ℝ ↦ l₂ * (σ ^ 2 / A ^ 2)) atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul l₂
  have hsum := ((h_log.add (tendsto_const_nhds (x := Real.log (zeta 0 l₁ l₂) + l₁ * α₁ +
    l₂ * α₂))).add h_inv2).add h_inv3
  rw [zero_add, add_zero, add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun A ↦ ?_); dsimp only; ring

/-- High-SNR `limsup` capacity upper bound: for all `0 < σ`, `0 < α₁`, `0 < α₂`,
and `0 ≤ l₁, l₂`,
$\varlimsup_{A \to \infty} \left(\mathsf{C}(\alpha_1, \alpha_2, A) -
\log\frac{A}{\sqrt{2\pi e \sigma^2}}\right) \le
\log\zeta_0(\lambda_1, \lambda_2) + \lambda_1 \alpha_1 + \lambda_2 \alpha_2$. -/
theorem limsup_channelCapacity_sub_log_le {σ α₁ α₂ l₁ l₂ : ℝ} (hσ : 0 < σ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop ≤
      Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ := by
  set f : ℝ → ℝ := fun A ↦
    channelCapacity σ α₁ α₂ A - Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))
  set g : ℝ → ℝ := fun A ↦
    Real.log (1 + Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2) / (A * zeta 0 l₁ l₂)) +
      Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ +
      l₁ * (σ / (A * Real.sqrt (2 * Real.pi))) + l₂ * (σ ^ 2 / A ^ 2)
  have hg_tendsto := tendsto_highSNR_upper_bound_rhs σ α₁ α₂ l₁ l₂
  have h_ev_lb : ∃ L' : ℝ, ∀ᶠ A : ℝ in atTop, L' ≤ f A := by
    let l₁' : ℝ := max (1 / α₁) (Real.sqrt (2 / α₂)) + 1; have hl₁'_pos : 0 < l₁' := by positivity
    have h1' : zeta 1 l₁' 0 / zeta 0 l₁' 0 ≤ α₁ := by
      rw [div_zeta_zero_right_one hl₁'_pos.ne']
      have hterm_nn : 0 ≤ Real.exp (-l₁') / (1 - Real.exp (-l₁')) := div_nonneg (Real.exp_pos _).le
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl₁'_pos))).le
      have hinv_le : 1 / l₁' ≤ α₁ := (div_le_iff₀ hl₁'_pos).mpr
        (((div_le_iff₀ hα₁).mp ((le_max_left _ _).trans
          (le_add_of_nonneg_right zero_le_one))).trans_eq (mul_comm _ _))
      exact (sub_le_self (1 / l₁') hterm_nn).trans hinv_le
    have h2' : zeta 2 l₁' 0 / zeta 0 l₁' 0 ≤ α₂ := by
      rw [div_zeta_zero_right_two hl₁'_pos.ne']
      have hterm_nn : 0 ≤ Real.exp (-l₁') * (1 + 2 / l₁') / (1 - Real.exp (-l₁')) :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl₁'_pos))).le
      have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (2 / α₂)) hl₁'_pos.le).mpr
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hsq_le : 2 / l₁' ^ 2 ≤ α₂ := (div_le_iff₀ (sq_pos_of_pos hl₁'_pos)).mpr
        (((div_le_iff₀ hα₂).mp hsq).trans_eq (mul_comm _ _))
      exact (sub_le_self (2 / l₁' ^ 2) hterm_nn).trans hsq_le
    exact ⟨Real.log (zeta 0 l₁' 0) + l₁' * (zeta 1 l₁' 0 / zeta 0 l₁' 0) +
        0 * (zeta 2 l₁' 0 / zeta 0 l₁' 0),
      (eventually_gt_atTop (0 : ℝ)).mono fun A hA ↦ highSNR_lower_bound_sub hA hσ h1' h2'⟩
  obtain ⟨L', hL'⟩ := h_ev_lb
  have h_bdd : BddBelow { b : ℝ | ∀ᶠ A : ℝ in atTop, f A ≤ b } :=
    ⟨L', fun b hb ↦ by obtain ⟨A, hA1, hA2⟩ := (hL'.and hb).exists; exact hA1.trans hA2⟩
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have h_ev_g : ∀ᶠ A : ℝ in atTop, g A ≤ b :=
    (hg_tendsto.eventually (gt_mem_nhds hb)).mono fun _ hlt ↦ hlt.le
  have h_ev_fg : ∀ᶠ A : ℝ in atTop, f A ≤ g A :=
    (eventually_gt_atTop (0 : ℝ)).mono fun A hA ↦ highSNR_upper_bound hA hσ hα₁.le hα₂.le hl₁ hl₂
  exact csInf_le h_bdd ((h_ev_fg.and h_ev_g).mono fun A ⟨h1, h2⟩ ↦ h1.trans h2)

/-- High-SNR limit theorem (`Tendsto`) under KKT primal feasibility and complementary slackness:
whenever `0 ≤ l₁, l₂`, `zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁`, `zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂`,
`l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0`, and
`l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0`, the normalized channel capacity converges as
$A \to \infty$ to $\log \zeta_0(\lambda_1, \lambda_2) + \lambda_1 \alpha_1 + \lambda_2 \alpha_2$. -/
theorem tendsto_channelCapacity_sub_log_of_kkt {σ α₁ α₂ l₁ l₂ : ℝ} (hσ : 0 < σ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (h1 : zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁)
    (h2 : zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂) (hcs1 : l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0)
    (hcs2 : l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0) :
    Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
      atTop (nhds (Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂)) := by
  have hmul1 : l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) = l₁ * α₁ := by linarith
  have hmul2 : l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂) = l₂ * α₂ := by linarith
  have h_lb : ∀ᶠ A : ℝ in atTop, Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ ≤
      channelCapacity σ α₁ α₂ A - Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    have hlow := highSNR_lower_bound_sub hA hσ h1 h2; rw [hmul1, hmul2] at hlow; exact hlow
  have h_ub : ∀ᶠ A : ℝ in atTop,
      channelCapacity σ α₁ α₂ A - Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)) ≤
        Real.log (1 + Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2) / (A * zeta 0 l₁ l₂)) +
          Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ +
          l₁ * (σ / (A * Real.sqrt (2 * Real.pi))) + l₂ * (σ ^ 2 / A ^ 2) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun A hA ↦ highSNR_upper_bound hA hσ
      ((div_pos (zeta_pos 1 l₁ l₂) (zeta_pos 0 l₁ l₂)).le.trans h1)
      ((div_pos (zeta_pos 2 l₁ l₂) (zeta_pos 0 l₁ l₂)).le.trans h2) hl₁ hl₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_highSNR_upper_bound_rhs σ α₁ α₂ l₁ l₂) h_lb h_ub

/-- High-SNR `limsup` equality under KKT primal feasibility and complementary slackness:
whenever `0 ≤ l₁, l₂`, `zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁`, `zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂`,
`l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0`, and
`l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0`,
$\varlimsup_{A \to \infty} \left(\mathsf{C}(\alpha_1, \alpha_2, A) -
\log\frac{A}{\sqrt{2\pi e \sigma^2}}\right) =
\log\zeta_0(\lambda_1, \lambda_2) + \lambda_1 \alpha_1 + \lambda_2 \alpha_2$. -/
theorem limsup_channelCapacity_sub_log_of_kkt {σ α₁ α₂ l₁ l₂ : ℝ} (hσ : 0 < σ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (h1 : zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁)
    (h2 : zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂) (hcs1 : l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0)
    (hcs2 : l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0) :
    Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
      Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ :=
  (tendsto_channelCapacity_sub_log_of_kkt hσ hl₁ hl₂ h1 h2 hcs1 hcs2).limsup_eq

end UpperBound

end Papers.arxiv_2102_02388
