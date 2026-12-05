module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01566.TweedieAndStein

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Entire Complex Extension of the Auxiliary Function $h$

This module formalizes the entire complex analytic extension $\breve{h} : \mathbb{C} \to \mathbb{C}$
of the Tweedie score-difference function $h(y) = \sigma_1^2 f_{Y_1}(y) g'(y)$ from Section III-B
(lines 458–507) of Barletta and Dytso, *Scalar Gaussian Wiretap Channel: Properties of the Support
Size of the Secrecy-Capacity-Achieving Distribution* (`arXiv:2109.01566v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2109_01566.complexGaussianPDF`,
  `Papers.arxiv_2109_01566.complexWiretapOutputPDF`,
  `Papers.arxiv_2109_01566.complexWeightedOutputPDF`,
  `Papers.arxiv_2109_01566.complexSmoothedPosteriorMean`,
  `Papers.arxiv_2109_01566.complexAuxFunctionH`: complex Gaussian kernel $\phi_\sigma(z)$, output
  transforms, Gaussian-smoothed posterior mean, and $\breve{h}(z)$.
- `Papers.arxiv_2109_01566.complexGaussianPDF_ofReal`,
  `Papers.arxiv_2109_01566.complexWiretapOutputPDF_ofReal`,
  `Papers.arxiv_2109_01566.complexWeightedOutputPDF_ofReal`,
  `Papers.arxiv_2109_01566.complexSmoothedPosteriorMean_ofReal`,
  `Papers.arxiv_2109_01566.complexAuxFunctionH_ofReal`: real-axis compatibility with the real
  Tweedie representation from `TweedieAndStein`.
- `Papers.arxiv_2109_01566.norm_complexGaussianPDF`,
  `Papers.arxiv_2109_01566.norm_complexWiretapOutputPDF_le`,
  `Papers.arxiv_2109_01566.IsAmplitudeConstrained.norm_complexWeightedOutputPDF_le`: elementary
  complex Gaussian modulus bounds.
- `Papers.arxiv_2109_01566.differentiable_complexWiretapOutputPDF`,
  `Papers.arxiv_2109_01566.IsAmplitudeConstrained.differentiable_complexWeightedOutputPDF`,
  `Papers.arxiv_2109_01566.IsAmplitudeConstrained.differentiable_complexSmoothedPosteriorMean`,
  `Papers.arxiv_2109_01566.differentiable_complexAuxFunctionH`,
  `Papers.arxiv_2109_01566.analyticOnNhd_complexAuxFunctionH`: entireness and neighborhood
  analyticity of $\breve{h}$.

## Source correspondence

- `arxiv.tex`, Section III-B, lines 458–462, lines 489–491, and lines
  496–507 (Lemma 4 analytic continuation setup).

## Formalization Notes

None in the scope of this module; the disk modulus bounds and counterexample to the un-repaired
exponential growth factor in Lemma 4 are formalized in `ComplexModulusBounds`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2109_01566

/-! ### 1. Complex Gaussian Kernels and Entire Extension $\breve{h}$ -/

section ComplexExtension

/-- Complex zero-mean Gaussian kernel $\phi_\sigma(z) = (2\pi\sigma^2)^{-1/2}
\exp(-z^2 / (2\sigma^2))$ on $\mathbb{C}$. -/
@[expose] noncomputable def complexGaussianPDF (σ : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * σ ^ 2) : ℂ))⁻¹ * Complex.exp (-z ^ 2 / (2 * (σ : ℂ) ^ 2))

/-- Definitional unfolding of `complexGaussianPDF`. -/
lemma complexGaussianPDF_def (σ : ℝ) (z : ℂ) :
    complexGaussianPDF σ z =
      ((Real.sqrt (2 * Real.pi * σ ^ 2) : ℂ))⁻¹ *
        Complex.exp (-z ^ 2 / (2 * (σ : ℂ) ^ 2)) := rfl

/-- Evaluation of `complexGaussianPDF`. -/
@[simp, grind =]
lemma complexGaussianPDF_apply (σ : ℝ) (z : ℂ) :
    complexGaussianPDF σ z =
      ((Real.sqrt (2 * Real.pi * σ ^ 2) : ℂ))⁻¹ *
        Complex.exp (-z ^ 2 / (2 * (σ : ℂ) ^ 2)) := rfl

/-- Even symmetry $\phi_\sigma(-z) = \phi_\sigma(z)$ of the complex Gaussian kernel. -/
theorem complexGaussianPDF_neg (σ : ℝ) (z : ℂ) :
    complexGaussianPDF σ (-z) = complexGaussianPDF σ z := by simp

/-- Complex extension $f_Y(z) = \int_{\mathbb{R}} \phi_\sigma(z - x)\,\mathrm{d}P_X(x)$ of the
wiretap channel marginal output density. -/
@[expose] noncomputable def complexWiretapOutputPDF (P_X : Measure ℝ) (σ : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, complexGaussianPDF σ (z - (x : ℂ)) ∂P_X

/-- Definitional unfolding of `complexWiretapOutputPDF`. -/
lemma complexWiretapOutputPDF_def (P_X : Measure ℝ) (σ : ℝ) (z : ℂ) :
    complexWiretapOutputPDF P_X σ z =
      ∫ x : ℝ, complexGaussianPDF σ (z - (x : ℂ)) ∂P_X := rfl

/-- Evaluation of `complexWiretapOutputPDF`. -/
@[simp, grind =]
lemma complexWiretapOutputPDF_apply (P_X : Measure ℝ) (σ : ℝ) (z : ℂ) :
    complexWiretapOutputPDF P_X σ z =
      ∫ x : ℝ, complexGaussianPDF σ (z - (x : ℂ)) ∂P_X := rfl

/-- Complex extension $\int_{\mathbb{R}} x \phi_\sigma(z - x)\,\mathrm{d}P_X(x)$ of the
first-moment weighted output density $\mathbb{E}[X \phi_\sigma(z - X)]$. -/
@[expose] noncomputable def complexWeightedOutputPDF (P_X : Measure ℝ) (σ : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) * complexGaussianPDF σ (z - (x : ℂ)) ∂P_X

/-- Definitional unfolding of `complexWeightedOutputPDF`. -/
lemma complexWeightedOutputPDF_def (P_X : Measure ℝ) (σ : ℝ) (z : ℂ) :
    complexWeightedOutputPDF P_X σ z =
      ∫ x : ℝ, (x : ℂ) * complexGaussianPDF σ (z - (x : ℂ)) ∂P_X := rfl

/-- Evaluation of `complexWeightedOutputPDF`. -/
@[simp, grind =]
lemma complexWeightedOutputPDF_apply (P_X : Measure ℝ) (σ : ℝ) (z : ℂ) :
    complexWeightedOutputPDF P_X σ z =
      ∫ x : ℝ, (x : ℂ) * complexGaussianPDF σ (z - (x : ℂ)) ∂P_X := rfl

/-- Complex Gaussian-smoothed posterior mean
$\int_{\mathbb{R}} \phi_{\sqrt{\sigma_2^2 - \sigma_1^2}}(u - z)
\mathbb{E}[X \mid Y_2 = u]\,\mathrm{d}u$. -/
@[expose] noncomputable def complexSmoothedPosteriorMean
    (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, complexGaussianPDF (Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) ((u : ℂ) - z) *
    (posteriorMeanX P_X σ₂ u : ℂ)

/-- Definitional unfolding of `complexSmoothedPosteriorMean`. -/
lemma complexSmoothedPosteriorMean_def (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) (z : ℂ) :
    complexSmoothedPosteriorMean P_X σ₁ σ₂ z =
      ∫ u : ℝ, complexGaussianPDF (Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) ((u : ℂ) - z) *
        (posteriorMeanX P_X σ₂ u : ℂ) := rfl

/-- Evaluation of `complexSmoothedPosteriorMean`. -/
@[simp, grind =]
lemma complexSmoothedPosteriorMean_apply (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) (z : ℂ) :
    complexSmoothedPosteriorMean P_X σ₁ σ₂ z =
      ∫ u : ℝ, complexGaussianPDF (Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) ((u : ℂ) - z) *
        (posteriorMeanX P_X σ₂ u : ℂ) := rfl

/-- Complex extension $\breve{h} : \mathbb{C} \to \mathbb{C}$ of the auxiliary function
$h(y) = \sigma_1^2 f_{Y_1}(y) g'(y)$. -/
@[expose] noncomputable def complexAuxFunctionH (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) (z : ℂ) : ℂ :=
  ((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * complexWiretapOutputPDF P_X σ₁ z *
      complexSmoothedPosteriorMean P_X σ₁ σ₂ z +
    ((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z * complexWiretapOutputPDF P_X σ₁ z -
    complexWeightedOutputPDF P_X σ₁ z

/-- Definitional unfolding of `complexAuxFunctionH`. -/
lemma complexAuxFunctionH_def (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) (z : ℂ) :
    complexAuxFunctionH P_X σ₁ σ₂ z =
      ((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * complexWiretapOutputPDF P_X σ₁ z *
          complexSmoothedPosteriorMean P_X σ₁ σ₂ z +
        ((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z * complexWiretapOutputPDF P_X σ₁ z -
        complexWeightedOutputPDF P_X σ₁ z := rfl

/-- Evaluation of `complexAuxFunctionH`. -/
@[simp, grind =]
lemma complexAuxFunctionH_apply (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) (z : ℂ) :
    complexAuxFunctionH P_X σ₁ σ₂ z =
      ((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * complexWiretapOutputPDF P_X σ₁ z *
          complexSmoothedPosteriorMean P_X σ₁ σ₂ z +
        ((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z * complexWiretapOutputPDF P_X σ₁ z -
        complexWeightedOutputPDF P_X σ₁ z := rfl

/-! ### 2. Real-Axis Compatibility -/

/-- On the real axis, `complexGaussianPDF` agrees with `gaussianPDF` cast to $\mathbb{C}$ when
$\sigma > 0$. -/
theorem complexGaussianPDF_ofReal {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    complexGaussianPDF σ (y : ℂ) = (gaussianPDF σ y : ℂ) := by
  rw [complexGaussianPDF_def, gaussianPDF_of_pos hσ y, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- On the real axis, `complexWiretapOutputPDF` agrees with `wiretapOutputPDF` cast to $\mathbb{C}$
when $\sigma > 0$. -/
theorem complexWiretapOutputPDF_ofReal (P_X : Measure ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    complexWiretapOutputPDF P_X σ (y : ℂ) = (wiretapOutputPDF P_X σ y : ℂ) := by
  rw [complexWiretapOutputPDF_def, wiretapOutputPDF_eq_integral, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [← Complex.ofReal_sub, complexGaussianPDF_ofReal hσ (y - x)])

/-- On the real axis, `complexWeightedOutputPDF` agrees with the real weighted output integral cast
to $\mathbb{C}$ when $\sigma > 0$. -/
theorem complexWeightedOutputPDF_ofReal (P_X : Measure ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    complexWeightedOutputPDF P_X σ (y : ℂ) =
      ((∫ x : ℝ, x * gaussianPDF σ (y - x) ∂P_X : ℝ) : ℂ) := by
  rw [complexWeightedOutputPDF_def, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    rw [← Complex.ofReal_sub, complexGaussianPDF_ofReal hσ (y - x), Complex.ofReal_mul])

/-- On the real axis, `complexSmoothedPosteriorMean` agrees with the expectation under
$N \sim \mathcal{N}(0, \sigma_2^2 - \sigma_1^2)$ of `posteriorMeanX` at $y + N$, cast to
$\mathbb{C}$, when $0 < \sigma_1 < \sigma_2$. -/
theorem complexSmoothedPosteriorMean_ofReal (P_X : Measure ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    complexSmoothedPosteriorMean P_X σ₁ σ₂ (y : ℂ) =
      ((∫ n : ℝ, posteriorMeanX P_X σ₂ (y + n)
        ∂(gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) : ℝ) : ℂ) := by
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hsqrt_pos : 0 < Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2) := Real.sqrt_pos.mpr hdiff
  have hv_ne : (σ₂ ^ 2 - σ₁ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hdiff).ne'
  rw [complexSmoothedPosteriorMean_def,
    integral_gaussianReal_eq_integral_smul hv_ne (f := fun n : ℝ ↦ posteriorMeanX P_X σ₂ (y + n))]
  have hcast :
      (fun u : ℝ ↦
        complexGaussianPDF (Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) ((u : ℂ) - (y : ℂ)) *
          (posteriorMeanX P_X σ₂ u : ℂ)) =
      fun u : ℝ ↦
        ((gaussianPDF (Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) (u - y) *
          posteriorMeanX P_X σ₂ u : ℝ) : ℂ) := by
    ext u
    rw [← Complex.ofReal_sub, complexGaussianPDF_ofReal hsqrt_pos (u - y), Complex.ofReal_mul]
  rw [hcast, integral_complex_ofReal]
  congr 1
  rw [← integral_add_right_eq_self (μ := volume)
    (fun u : ℝ ↦ gaussianPDF (Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) (u - y) *
      posteriorMeanX P_X σ₂ u) y]
  exact integral_congr_ae (ae_of_all _ fun n ↦ by
    dsimp only
    rw [add_sub_cancel_right, add_comm n y, smul_eq_mul, gaussianPDF_def, Real.sq_sqrt hdiff.le])

/-- On the real axis, `complexAuxFunctionH` agrees with the real Tweedie representation of $h(y)$
cast to $\mathbb{C}$ when $0 < \sigma_1 < \sigma_2$. -/
theorem complexAuxFunctionH_ofReal (P_X : Measure ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    complexAuxFunctionH P_X σ₁ σ₂ (y : ℂ) =
      (((σ₁ ^ 2 / σ₂ ^ 2) * wiretapOutputPDF P_X σ₁ y *
        (∫ n : ℝ, posteriorMeanX P_X σ₂ (y + n)
          ∂(gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) +
        (1 - σ₁ ^ 2 / σ₂ ^ 2) * y * wiretapOutputPDF P_X σ₁ y -
        ∫ x : ℝ, x * gaussianPDF σ₁ (y - x) ∂P_X : ℝ) : ℂ) := by
  rw [complexAuxFunctionH_def, complexWiretapOutputPDF_ofReal P_X hσ₁ y,
    complexSmoothedPosteriorMean_ofReal P_X hσ₁ hσ₁₂ y, complexWeightedOutputPDF_ofReal P_X hσ₁ y]
  push_cast; rfl

/-! ### 3. Complex Kernel Modulus Bounds and Entireness -/

/-- Real-part helper for dividing a complex number by a real scalar. -/
lemma re_div_ofReal (z : ℂ) (r : ℝ) : (z / (r : ℂ)).re = z.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← div_eq_mul_inv]

/-- Real-part helper for dividing a complex number by `2 * (r : ℂ)`. -/
lemma re_div_two_mul_ofReal (z : ℂ) (r : ℝ) : (z / (2 * (r : ℂ))).re = z.re / (2 * r) := by
  have h : (2 : ℂ) * (r : ℂ) = ((2 * r : ℝ) : ℂ) := by push_cast; rfl
  rw [h, re_div_ofReal]

/-- Exact formula for the modulus of `complexGaussianPDF σ w`. -/
theorem norm_complexGaussianPDF (σ : ℝ) (w : ℂ) :
    ‖complexGaussianPDF σ w‖ =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp ((w.im ^ 2 - w.re ^ 2) / (2 * σ ^ 2)) := by
  rw [complexGaussianPDF_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  congr 2
  have h : (2 : ℂ) * (σ : ℂ) ^ 2 = ((2 * σ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, re_div_ofReal, sq, Complex.neg_re, Complex.mul_re]; ring

/-- Modulus formula for `complexGaussianPDF σ (z - (x : ℂ))`. -/
theorem norm_complexGaussianPDF_sub_ofReal (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖complexGaussianPDF σ (z - (x : ℂ))‖ =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp ((z.im ^ 2 - (z.re - x) ^ 2) / (2 * σ ^ 2)) := by
  rw [norm_complexGaussianPDF σ]; simp [Complex.sub_re, Complex.sub_im]

/-- Modulus upper bound
`‖complexGaussianPDF σ (z - (x : ℂ))‖ ≤ (2πσ²)^{-1/2} exp(‖z‖² / (2σ²))` for $\sigma > 0$. -/
theorem norm_complexGaussianPDF_sub_ofReal_le {σ : ℝ} (hσ : 0 < σ) (z : ℂ) (x : ℝ) :
    ‖complexGaussianPDF σ (z - (x : ℂ))‖ ≤
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (‖z‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [norm_complexGaussianPDF_sub_ofReal σ]
  have hpos : 0 < 2 * σ ^ 2 := by positivity
  gcongr
  have him : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im, sq_abs z.im]
  linarith [sq_nonneg (z.re - x)]

/-- Integrability of `x ↦ complexGaussianPDF σ (z - (x : ℂ))` under any finite measure $P_X$ for
$\sigma > 0$. -/
lemma integrable_complexGaussianPDF_sub_ofReal (P_X : Measure ℝ) [IsFiniteMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    Integrable (fun x : ℝ ↦ complexGaussianPDF σ (z - (x : ℂ))) P_X := by
  have hcont : Continuous (fun x : ℝ ↦ complexGaussianPDF σ (z - (x : ℂ))) := by
    simp only [complexGaussianPDF_def]; fun_prop
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable
    ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (‖z‖ ^ 2 / (2 * σ ^ 2)))
    (ae_of_all _ fun x ↦ norm_complexGaussianPDF_sub_ofReal_le hσ z x)

/-- Modulus bound `‖complexWiretapOutputPDF P_X σ z‖ ≤ (2πσ²)^{-1/2} exp(‖z‖² / (2σ²))` for any
probability measure $P_X$ and $\sigma > 0$. -/
theorem norm_complexWiretapOutputPDF_le (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    ‖complexWiretapOutputPDF P_X σ z‖ ≤
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (‖z‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [complexWiretapOutputPDF_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (integrable_complexGaussianPDF_sub_ofReal P_X hσ z).norm
    (integrable_const _) (norm_complexGaussianPDF_sub_ofReal_le hσ z)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Modulus bound on `complexWiretapOutputPDF` for an amplitude-constrained input distribution
$P_X$ and $\sigma > 0$. -/
theorem IsAmplitudeConstrained.norm_complexWiretapOutputPDF_le {P_X : Measure ℝ} {A σ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) (z : ℂ) :
    ‖complexWiretapOutputPDF P_X σ z‖ ≤
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (‖z‖ ^ 2 / (2 * σ ^ 2)) := by
  have := hP.1; exact Papers.arxiv_2109_01566.norm_complexWiretapOutputPDF_le P_X hσ z

/-- Integrability of `x ↦ (x : ℂ) * complexGaussianPDF σ (z - (x : ℂ))` for an
amplitude-constrained input distribution $P_X$ and $\sigma > 0$. -/
lemma IsAmplitudeConstrained.integrable_complexWeightedOutputPDF {P_X : Measure ℝ} {A σ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) (z : ℂ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * complexGaussianPDF σ (z - (x : ℂ))) P_X := by
  have := hP.1
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) * complexGaussianPDF σ (z - (x : ℂ))) := by
    simp only [complexGaussianPDF_def]; fun_prop
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable
    (A * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (‖z‖ ^ 2 / (2 * σ ^ 2)))
    (hP.ae_abs_le.mono fun x hx ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul hx (norm_complexGaussianPDF_sub_ofReal_le hσ z x) (norm_nonneg _) hP.nonneg

/-- Modulus bound `‖complexWeightedOutputPDF P_X σ z‖ ≤ A (2πσ²)^{-1/2} exp(‖z‖² / (2σ²))` for
an amplitude-constrained input distribution $P_X$ and $\sigma > 0$. -/
theorem IsAmplitudeConstrained.norm_complexWeightedOutputPDF_le {P_X : Measure ℝ} {A σ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) (z : ℂ) :
    ‖complexWeightedOutputPDF P_X σ z‖ ≤
      A * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (‖z‖ ^ 2 / (2 * σ ^ 2)) := by
  have := hP.1
  set C := A * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (‖z‖ ^ 2 / (2 * σ ^ 2))
  rw [complexWeightedOutputPDF_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hP.integrable_complexWeightedOutputPDF hσ z).norm (integrable_const C)
    (hP.ae_abs_le.mono fun x hx ↦ ?_)).trans_eq ?_
  · dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hx (norm_complexGaussianPDF_sub_ofReal_le hσ z x) (norm_nonneg _)
      hP.nonneg).trans_eq (by dsimp [C]; ring)
  · rw [integral_const, probReal_univ, one_smul]

/-- Complex derivative of `complexGaussianPDF σ` for $\sigma > 0$. -/
lemma hasDerivAt_complexGaussianPDF {σ : ℝ} (hσ : 0 < σ) (w : ℂ) :
    HasDerivAt (complexGaussianPDF σ) (-w / (σ : ℂ) ^ 2 * complexGaussianPDF σ w) w := by
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hquad : HasDerivAt (fun z : ℂ ↦ -z ^ 2 / (2 * (σ : ℂ) ^ 2))
      (-(2 * w) / (2 * (σ : ℂ) ^ 2)) w := by
    simpa using ((hasDerivAt_pow 2 w).neg).div_const (2 * (σ : ℂ) ^ 2)
  have hexp := (hquad.cexp).const_mul (((Real.sqrt (2 * Real.pi * σ ^ 2) : ℂ))⁻¹)
  refine hexp.congr_deriv ?_
  rw [complexGaussianPDF_def]; field_simp [hσ_ne]

private lemma hasDerivAt_complexGaussianPDF_sub_ofReal {σ : ℝ} (hσ : 0 < σ) (x : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ complexGaussianPDF σ (w - (x : ℂ)))
      (-(z - (x : ℂ)) / (σ : ℂ) ^ 2 * complexGaussianPDF σ (z - (x : ℂ))) z := by
  have h := (hasDerivAt_complexGaussianPDF hσ (z - (x : ℂ))).comp z
    ((hasDerivAt_id z).sub_const (x : ℂ))
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_complexGaussianPDF_ofReal_sub {σ : ℝ} (hσ : 0 < σ) (u : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ complexGaussianPDF σ ((u : ℂ) - w))
      (((u : ℂ) - z) / (σ : ℂ) ^ 2 * complexGaussianPDF σ ((u : ℂ) - z)) z := by
  have h := (hasDerivAt_complexGaussianPDF hσ ((u : ℂ) - z)).comp z
    ((hasDerivAt_const z (u : ℂ)).sub (hasDerivAt_id z))
  exact h.congr_deriv (by ring)

/-- Entireness of `complexGaussianPDF σ`. -/
theorem differentiable_complexGaussianPDF (σ : ℝ) : Differentiable ℂ (complexGaussianPDF σ) := by
  rw [show complexGaussianPDF σ = _ from funext (complexGaussianPDF_def σ)]; fun_prop

private lemma abs_mul_exp_neg_sq_div_four_le {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    |r| * Real.exp (-r ^ 2 / (4 * σ ^ 2)) ≤ 1 + 4 * σ ^ 2 := by
  set u := r ^ 2 / (4 * σ ^ 2)
  have hu : 0 ≤ u := by positivity
  have hr : |r| ≤ (1 + 4 * σ ^ 2) * (1 + u) := by
    have h1 : |r| ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (|r| - 1), sq_abs r]
    have h2 : r ^ 2 = 4 * σ ^ 2 * u := by dsimp [u]; field_simp [hσ.ne']
    nlinarith
  have hle : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp : (1 + u) * Real.exp (-u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  rw [neg_div (4 * σ ^ 2) (r ^ 2)]
  exact (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans
    ((by ring :
      ((1 + 4 * σ ^ 2) * (1 + u)) * Real.exp (-u) =
        (1 + 4 * σ ^ 2) * ((1 + u) * Real.exp (-u))).le.trans
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)))

private lemma norm_mul_complexGaussianPDF_le {σ : ℝ} (hσ : 0 < σ) (w : ℂ) :
    ‖w / (σ : ℂ) ^ 2 * complexGaussianPDF σ w‖ ≤
      ((1 + 4 * σ ^ 2 + |w.im|) / σ ^ 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (w.im ^ 2 / (2 * σ ^ 2)) * Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) := by
  have hw : ‖w‖ ≤ |w.re| + |w.im| := by
    rw [← Complex.re_add_im w]; exact (norm_add_le _ _).trans (by simp [Real.norm_eq_abs])
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.le,
    norm_complexGaussianPDF]
  have hsplit : (w.im ^ 2 - w.re ^ 2) / (2 * σ ^ 2) =
      w.im ^ 2 / (2 * σ ^ 2) + -w.re ^ 2 / (4 * σ ^ 2) + -w.re ^ 2 / (4 * σ ^ 2) := by ring
  rw [hsplit, Real.exp_add, Real.exp_add]
  have h_re_exp :
      (|w.re| + |w.im|) * Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) ≤ 1 + 4 * σ ^ 2 + |w.im| := by
    rw [add_mul]
    have h1 := abs_mul_exp_neg_sq_div_four_le hσ w.re
    have h2 : |w.im| * Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) ≤ |w.im| * 1 :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (abs_nonneg _)
    linarith
  have h_w_exp : ‖w‖ * Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) ≤ 1 + 4 * σ ^ 2 + |w.im| :=
    (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans h_re_exp
  calc ‖w‖ / σ ^ 2 * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        (Real.exp (w.im ^ 2 / (2 * σ ^ 2)) * Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-w.re ^ 2 / (4 * σ ^ 2)))) =
      (‖w‖ * Real.exp (-w.re ^ 2 / (4 * σ ^ 2))) *
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (w.im ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) / σ ^ 2) := by ring
    _ ≤ (1 + 4 * σ ^ 2 + |w.im|) *
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (w.im ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) / σ ^ 2) :=
      mul_le_mul_of_nonneg_right h_w_exp (by positivity)
    _ = ((1 + 4 * σ ^ 2 + |w.im|) / σ ^ 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (w.im ^ 2 / (2 * σ ^ 2)) * Real.exp (-w.re ^ 2 / (4 * σ ^ 2)) := by ring

/-- Ball norm bound `‖z‖ ≤ ‖z₀‖ + 1` on `Metric.ball z₀ 1`. -/
lemma norm_le_add_one_of_mem_ball {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) : ‖z‖ ≤ ‖z₀‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
    _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
    _ ≤ ‖z₀‖ + 1 := by linarith

private lemma norm_deriv_complexGaussianPDF_sub_le_on_ball {σ : ℝ} (hσ : 0 < σ)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) (x : ℝ) :
    ‖-(z - (x : ℂ)) / (σ : ℂ) ^ 2 * complexGaussianPDF σ (z - (x : ℂ))‖ ≤
      ((2 + ‖z₀‖ + 4 * σ ^ 2) / σ ^ 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * σ ^ 2)) := by
  have hnorm : ‖z‖ ≤ ‖z₀‖ + 1 := norm_le_add_one_of_mem_ball hz
  have him : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans hnorm
  have him_sq : z.im ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
  rw [neg_div, neg_mul, norm_neg]
  refine (norm_mul_complexGaussianPDF_le hσ (z - (x : ℂ))).trans ?_
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hexp_re : Real.exp (-(z - (x : ℂ)).re ^ 2 / (4 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  refine (mul_le_of_le_one_right (by positivity) hexp_re).trans ?_
  have hnum_le : (1 + 4 * σ ^ 2 + |z.im|) / σ ^ 2 ≤ (2 + ‖z₀‖ + 4 * σ ^ 2) / σ ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hexp_im : Real.exp (z.im ^ 2 / (2 * σ ^ 2)) ≤ Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right him_sq (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hnum_le (by positivity)) hexp_im
    (Real.exp_pos _).le (by positivity)

/-- For any finite measure $P_X$ and $\sigma > 0$, `complexWiretapOutputPDF P_X σ` is entire on
$\mathbb{C}$. -/
theorem differentiable_complexWiretapOutputPDF (P_X : Measure ℝ) [IsFiniteMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) : Differentiable ℂ (complexWiretapOutputPDF P_X σ) := by
  intro z₀
  set B : ℝ :=
    ((2 + ‖z₀‖ + 4 * σ ^ 2) / σ ^ 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * σ ^ 2))
  let F' : ℂ → ℝ → ℂ := fun z x ↦ -(z - (x : ℂ)) / (σ : ℂ) ^ 2 * complexGaussianPDF σ (z - (x : ℂ))
  have hF'_cont : Continuous (F' z₀) := by
    dsimp only [F']; simp only [complexGaussianPDF_def]; fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ 1)
    (bound := fun _ ↦ B) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦
      (integrable_complexGaussianPDF_sub_ofReal P_X hσ z).aestronglyMeasurable)
    (integrable_complexGaussianPDF_sub_ofReal P_X hσ z₀)
    hF'_cont.measurable.aestronglyMeasurable
    (ae_of_all _ fun x _ hz ↦ norm_deriv_complexGaussianPDF_sub_le_on_ball hσ hz x)
    (integrable_const B)
    (ae_of_all _ fun x z _ ↦ hasDerivAt_complexGaussianPDF_sub_ofReal hσ x z)).2.differentiableAt

/-- For an amplitude-constrained input distribution $P_X$ and $\sigma > 0$,
`complexWeightedOutputPDF P_X σ` is entire on $\mathbb{C}$. -/
theorem IsAmplitudeConstrained.differentiable_complexWeightedOutputPDF
    {P_X : Measure ℝ} {A σ : ℝ} (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) :
    Differentiable ℂ (complexWeightedOutputPDF P_X σ) := by
  have := hP.1
  intro z₀
  set B : ℝ :=
    ((2 + ‖z₀‖ + 4 * σ ^ 2) / σ ^ 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * σ ^ 2))
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    (x : ℂ) * (-(z - (x : ℂ)) / (σ : ℂ) ^ 2 * complexGaussianPDF σ (z - (x : ℂ)))
  have hF'_cont : Continuous (F' z₀) := by
    dsimp only [F']; simp only [complexGaussianPDF_def]; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ 1)
    (bound := fun _ ↦ A * B) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦
      (hP.integrable_complexWeightedOutputPDF hσ z).aestronglyMeasurable)
    (hP.integrable_complexWeightedOutputPDF hσ z₀) hF'_cont.measurable.aestronglyMeasurable
    (hP.ae_abs_le.mono fun x hx z hz ↦ ?_) (integrable_const (A * B))
    (ae_of_all _ fun x z _ ↦
      (hasDerivAt_complexGaussianPDF_sub_ofReal hσ x z).const_mul (x : ℂ))).2.differentiableAt
  dsimp only [F']; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hx (norm_deriv_complexGaussianPDF_sub_le_on_ball hσ hz x)
    (norm_nonneg _) hP.nonneg

private lemma exp_neg_sub_sq_div_four_le_gaussianPDF {σ : ℝ} (hσ : 0 < σ)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) (u : ℝ) :
    Real.exp (-(u - z.re) ^ 2 / (4 * σ ^ 2)) ≤
      Real.exp (1 / (4 * σ ^ 2)) * Real.sqrt (2 * Real.pi * (2 * σ) ^ 2) *
        gaussianPDF (2 * σ) (u - z₀.re) := by
  have h2σ : 0 < 2 * σ := by positivity
  have hre : |z.re - z₀.re| ≤ 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz; exact (Complex.abs_re_le_norm (z - z₀)).trans hz.le
  have hsq : (u - z₀.re) ^ 2 / 2 - 1 ≤ (u - z.re) ^ 2 := by
    have h1 : (z.re - z₀.re) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (z.re - z₀.re), abs_nonneg (z.re - z₀.re)]
    nlinarith [sq_nonneg (u - z₀.re - 2 * (z.re - z₀.re))]
  rw [gaussianPDF_of_pos h2σ (u - z₀.re)]
  have h2π : 0 < 2 * Real.pi * (2 * σ) ^ 2 := by positivity
  rw [mul_assoc (Real.exp _), ← mul_assoc (Real.sqrt _),
    mul_inv_cancel₀ (Real.sqrt_pos.mpr h2π).ne', one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin :
      1 / (4 * σ ^ 2) + -(u - z₀.re) ^ 2 / (2 * (2 * σ) ^ 2) =
        -((u - z₀.re) ^ 2 / 2 - 1) / (4 * σ ^ 2) := by ring
  rw [hlin, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hsq (by positivity)

/-- Modulus identity
`‖complexGaussianPDF σ ((u : ℂ) - z)‖ = exp(z.im² / (2σ²)) * gaussianPDF σ (u - z.re)`
for $\sigma > 0$. -/
theorem norm_complexGaussianPDF_ofReal_sub_eq {σ : ℝ} (hσ : 0 < σ) (u : ℝ) (z : ℂ) :
    ‖complexGaussianPDF σ ((u : ℂ) - z)‖ =
      Real.exp (z.im ^ 2 / (2 * σ ^ 2)) * gaussianPDF σ (u - z.re) := by
  rw [norm_complexGaussianPDF σ, gaussianPDF_of_pos hσ (u - z.re)]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    neg_sq]
  rw [show (z.im ^ 2 - (u - z.re) ^ 2) / (2 * σ ^ 2) =
    z.im ^ 2 / (2 * σ ^ 2) + -(u - z.re) ^ 2 / (2 * σ ^ 2) by ring, Real.exp_add]
  ring

/-- Integrability of the integrand of `complexSmoothedPosteriorMean` for an amplitude-constrained
input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$. -/
lemma IsAmplitudeConstrained.integrable_complexSmoothedPosteriorMean
    {P_X : Measure ℝ} {A σ₁ σ₂ : ℝ} (hP : IsAmplitudeConstrained P_X A)
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (z : ℂ) :
    Integrable (fun u : ℝ ↦
      complexGaussianPDF (Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) ((u : ℂ) - z) *
        (posteriorMeanX P_X σ₂ u : ℂ)) volume := by
  have := hP.1
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  set σ₂₁ := Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)
  have hσ₂₁ : 0 < σ₂₁ := Real.sqrt_pos.mpr hdiff
  have hcont : Continuous (fun u : ℝ ↦
      complexGaussianPDF σ₂₁ ((u : ℂ) - z) * (posteriorMeanX P_X σ₂ u : ℂ)) := by
    have hc1 : Continuous (fun u : ℝ ↦ complexGaussianPDF σ₂₁ ((u : ℂ) - z)) := by
      simp only [complexGaussianPDF_def]; fun_prop
    exact hc1.mul (Complex.continuous_ofReal.comp (continuous_posteriorMeanX P_X hσ₂))
  refine ((integrable_gaussianPDF_sub hσ₂₁ z.re).const_mul
    (A * Real.exp (z.im ^ 2 / (2 * σ₂₁ ^ 2)))).mono'
    hcont.measurable.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, norm_complexGaussianPDF_ofReal_sub_eq hσ₂₁ u z, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_posteriorMeanX_le hP hσ₂ u)
    (mul_nonneg (Real.exp_pos _).le (gaussianPDF_nonneg _ _))).trans_eq (by ring)

/-- For an amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$,
`complexSmoothedPosteriorMean P_X σ₁ σ₂` is entire on $\mathbb{C}$. -/
theorem IsAmplitudeConstrained.differentiable_complexSmoothedPosteriorMean
    {P_X : Measure ℝ} {A σ₁ σ₂ : ℝ} (hP : IsAmplitudeConstrained P_X A)
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Differentiable ℂ (complexSmoothedPosteriorMean P_X σ₁ σ₂) := by
  have := hP.1
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  set σ₂₁ := Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)
  have hσ₂₁ : 0 < σ₂₁ := Real.sqrt_pos.mpr hdiff
  have h2σ₂₁ : 0 < 2 * σ₂₁ := by positivity
  intro z₀
  set C₀ : ℝ :=
    ((2 + ‖z₀‖ + 4 * σ₂₁ ^ 2) / σ₂₁ ^ 2) * (Real.sqrt (2 * Real.pi * σ₂₁ ^ 2))⁻¹ *
      Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * σ₂₁ ^ 2)) * Real.exp (1 / (4 * σ₂₁ ^ 2)) *
      Real.sqrt (2 * Real.pi * (2 * σ₂₁) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun z u ↦
    (((u : ℂ) - z) / (σ₂₁ : ℂ) ^ 2 * complexGaussianPDF σ₂₁ ((u : ℂ) - z)) *
      (posteriorMeanX P_X σ₂ u : ℂ)
  have hF'_cont : Continuous (F' z₀) := by
    dsimp only [F']
    have hc1 : Continuous (fun u : ℝ ↦
        ((u : ℂ) - z₀) / (σ₂₁ : ℂ) ^ 2 * complexGaussianPDF σ₂₁ ((u : ℂ) - z₀)) := by
      simp only [complexGaussianPDF_def]; fun_prop
    exact hc1.mul (Complex.continuous_ofReal.comp (continuous_posteriorMeanX P_X hσ₂))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ 1)
    (bound := fun u ↦ (A * C₀) * gaussianPDF (2 * σ₂₁) (u - z₀.re))
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦
      (hP.integrable_complexSmoothedPosteriorMean hσ₁ hσ₁₂ z).aestronglyMeasurable)
    (hP.integrable_complexSmoothedPosteriorMean hσ₁ hσ₁₂ z₀)
    hF'_cont.measurable.aestronglyMeasurable
    (ae_of_all _ fun u z hz ↦ ?_)
    ((integrable_gaussianPDF_sub h2σ₂₁ z₀.re).const_mul (A * C₀))
    (ae_of_all _ fun u z _ ↦
      (hasDerivAt_complexGaussianPDF_ofReal_sub hσ₂₁ u z).mul_const
        (posteriorMeanX P_X σ₂ u : ℂ))).2.differentiableAt
  dsimp only [F']; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖z‖ ≤ ‖z₀‖ + 1 := norm_le_add_one_of_mem_ball hz
  have him : |((u : ℂ) - z).im| ≤ ‖z₀‖ + 1 := by
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
    exact (Complex.abs_im_le_norm z).trans hnorm
  have him_sq : ((u : ℂ) - z).im ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := by
    nlinarith [abs_nonneg ((u : ℂ) - z).im, sq_abs ((u : ℂ) - z).im]
  have hkern :
      ‖((u : ℂ) - z) / (σ₂₁ : ℂ) ^ 2 * complexGaussianPDF σ₂₁ ((u : ℂ) - z)‖ ≤
        C₀ * gaussianPDF (2 * σ₂₁) (u - z₀.re) := by
    refine (norm_mul_complexGaussianPDF_le hσ₂₁ ((u : ℂ) - z)).trans ?_
    have hre_bound := exp_neg_sub_sq_div_four_le_gaussianPDF hσ₂₁ hz u
    have hre_eq : ((u : ℂ) - z).re = u - z.re := by simp
    rw [hre_eq]
    have hnum_le :
        (1 + 4 * σ₂₁ ^ 2 + |((u : ℂ) - z).im|) / σ₂₁ ^ 2 ≤
          (2 + ‖z₀‖ + 4 * σ₂₁ ^ 2) / σ₂₁ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hexp_im :
        Real.exp (((u : ℂ) - z).im ^ 2 / (2 * σ₂₁ ^ 2)) ≤
          Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * σ₂₁ ^ 2)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right him_sq (by positivity))
    have hcoeff :
        ((1 + 4 * σ₂₁ ^ 2 + |((u : ℂ) - z).im|) / σ₂₁ ^ 2) *
            (Real.sqrt (2 * Real.pi * σ₂₁ ^ 2))⁻¹ *
            Real.exp (((u : ℂ) - z).im ^ 2 / (2 * σ₂₁ ^ 2)) ≤
          ((2 + ‖z₀‖ + 4 * σ₂₁ ^ 2) / σ₂₁ ^ 2) * (Real.sqrt (2 * Real.pi * σ₂₁ ^ 2))⁻¹ *
            Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * σ₂₁ ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hnum_le (by positivity)) hexp_im
        (Real.exp_pos _).le (by positivity)
    exact (mul_le_mul hcoeff hre_bound (Real.exp_pos _).le (by positivity)).trans_eq
      (by dsimp [C₀]; ring)
  exact (mul_le_mul hkern (abs_posteriorMeanX_le hP hσ₂ u) (abs_nonneg _)
    (mul_nonneg (by positivity) (gaussianPDF_nonneg _ _))).trans_eq (by ring)

/-- For an amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$,
`complexAuxFunctionH P_X σ₁ σ₂` is entire (`Differentiable ℂ`) on $\mathbb{C}$. -/
theorem differentiable_complexAuxFunctionH {P_X : Measure ℝ} {A σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Differentiable ℂ (complexAuxFunctionH P_X σ₁ σ₂) := by
  have := hP.1
  rw [show complexAuxFunctionH P_X σ₁ σ₂ = _ from funext (complexAuxFunctionH_def P_X σ₁ σ₂)]
  refine (((differentiable_const _).mul (differentiable_complexWiretapOutputPDF P_X hσ₁)).mul
    (hP.differentiable_complexSmoothedPosteriorMean hσ₁ hσ₁₂)).add
    (((differentiable_const _).mul differentiable_id).mul
      (differentiable_complexWiretapOutputPDF P_X hσ₁)) |>.sub
    (hP.differentiable_complexWeightedOutputPDF hσ₁)

/-- For an amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$,
`complexAuxFunctionH P_X σ₁ σ₂` is analytic on a neighborhood of every point in $\mathbb{C}$
(`AnalyticOnNhd ℂ _ Set.univ`). -/
theorem analyticOnNhd_complexAuxFunctionH {P_X : Measure ℝ} {A σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    AnalyticOnNhd ℂ (complexAuxFunctionH P_X σ₁ σ₂) Set.univ :=
  (differentiable_complexAuxFunctionH hP hσ₁ hσ₁₂).differentiableOn.analyticOnNhd isOpen_univ

end ComplexExtension

end Papers.arxiv_2109_01566
