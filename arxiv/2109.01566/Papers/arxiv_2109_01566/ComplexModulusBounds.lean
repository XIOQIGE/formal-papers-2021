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

public import Papers.arxiv_2109_01566.BinaryAntipodalWitness
public import Papers.arxiv_2109_01566.ComplexExtension

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Disk Modulus Upper and Lower Bounds for $\breve{h}$ (Lemmas 4 and 5)

This module formalizes the repaired disk modulus upper bound (Lemma 4), the counterexample on the
capacity-achieving binary antipodal distribution showing that the un-repaired exponential factor
$\exp(\mathsf{B}^2 / (2\sigma_1^2))$ in Lemma 4 fails for every entire complex analytic extension
of $h$ when $0 < \sigma_1 < \sigma_2$ and $0 < \mathsf{A} \le \sigma_1 \sqrt{1 - \sigma_1^2 /
\sigma_2^2}$, and the disk modulus lower bound (Lemma 5) from Section III-B of Barletta and Dytso,
*Scalar Gaussian Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
Distribution* (`arXiv:2109.01566v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_01566.modulusUpperCoeffA1`,
  `Papers.arxiv_2109_01566.modulusUpperCoeffA2`,
  `Papers.arxiv_2109_01566.modulusUpperCoeffA3`,
  `Papers.arxiv_2109_01566.norm_complexSmoothedPosteriorMean_le`,
  `Papers.arxiv_2109_01566.norm_complexAuxFunctionH_le_sharp`,
  `Papers.arxiv_2109_01566.lemma4_modulus_upper_bound_repaired`,
  `Papers.arxiv_2109_01566.lemma4_sSup_modulus_upper_bound_repaired`: coefficients $a_1, a_2,
  a_3$ and the repaired Lemma 4 disk modulus upper bound on $\mathcal{D}_{\mathsf{B}}$.
- `Papers.arxiv_2109_01566.posteriorMeanX_binaryAntipodalMeasure`,
  `Papers.arxiv_2109_01566.eq_complexAuxFunctionH_of_differentiable_of_ofReal`,
  `Papers.arxiv_2109_01566.not_lemma4_unrepaired_on_binaryAntipodalMeasure`,
  `Papers.arxiv_2109_01566.not_lemma4_unrepaired_for_any_entire_extension`: closed-form
  antipodal posterior mean, uniqueness of entire analytic continuation of $h$, and counterexamples
  to the un-repaired Lemma 4 bound on both `complexAuxFunctionH` and any entire extension of $h$.
- `Papers.arxiv_2109_01566.modulusLowerCoeffC1`,
  `Papers.arxiv_2109_01566.modulusLowerCoeffC2`,
  `Papers.arxiv_2109_01566.wiretapOutputPDF_ge_of_nonneg`,
  `Papers.arxiv_2109_01566.norm_complexAuxFunctionH_ofReal_ge`,
  `Papers.arxiv_2109_01566.lemma5_modulus_lower_bound`,
  `Papers.arxiv_2109_01566.lemma5_modulus_lower_bound_pos`,
  `Papers.arxiv_2109_01566.exists_complexAuxFunctionH_ne_zero_on_closedBall`,
  `Papers.arxiv_2109_01566.lemma5_lower_bound_eq_zero_at_threshold`: Lemma 5 lower bound, strict
  positivity under strict radius threshold, and vanishing at boundary equality.

## Source correspondence

- `arxiv.tex`, Section III-B:
  - Lines 496–507 (Lemma 4): `modulusUpperCoeffA1`–`A3`,
    `lemma4_modulus_upper_bound_repaired`, `lemma4_sSup_modulus_upper_bound_repaired`,
    `not_lemma4_unrepaired_on_binaryAntipodalMeasure`,
    `not_lemma4_unrepaired_for_any_entire_extension`.
  - Lines 575–620 (Lemma 5): `modulusLowerCoeffC1`,
    `modulusLowerCoeffC2`, `lemma5_modulus_lower_bound`, `lemma5_modulus_lower_bound_pos`,
    `exists_complexAuxFunctionH_ne_zero_on_closedBall`, `lemma5_lower_bound_eq_zero_at_threshold`.

## Formalization Notes

In `arxiv.tex`, Lemma 4 (`\label{lem:moduls_upper_bound}`, lines
496–507) states the disk modulus upper bound with exponential factor
$\exp(\mathsf{B}^2 / (2\sigma_1^2))$; the Gaussian-smoothed conditional expectation contributes an
additional factor $\exp(\mathsf{B}^2 / (2(\sigma_2^2 - \sigma_1^2)))$, proved in
`lemma4_modulus_upper_bound_repaired` with counterexamples
`not_lemma4_unrepaired_on_binaryAntipodalMeasure` and
`not_lemma4_unrepaired_for_any_entire_extension`. In Lemma 5 (`\label{lem:moduls_lower_bound}`,
lines 579–584), strict positivity `> 0` requires strict inequality in `\label{eq:Condition_on_B}`
(`lemma5_modulus_lower_bound_pos`, `lemma5_lower_bound_eq_zero_at_threshold`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2109_01566

/-! ### 1. Lemma 4 — Repaired Modulus Upper Bound & Counterexamples -/

section ModulusUpperBound

/-- Quadratic coefficient
$a_1 = \frac{3\sigma_1^2}{\sigma_2^2 \sqrt{\sigma_2^2 - \sigma_1^2}}$ in the disk modulus upper
bound polynomial of Lemma 4. -/
@[expose] noncomputable def modulusUpperCoeffA1 (σ₁ σ₂ : ℝ) : ℝ :=
  3 * σ₁ ^ 2 / (σ₂ ^ 2 * Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2))

/-- Definitional unfolding of `modulusUpperCoeffA1`. -/
lemma modulusUpperCoeffA1_def (σ₁ σ₂ : ℝ) :
    modulusUpperCoeffA1 σ₁ σ₂ = 3 * σ₁ ^ 2 / (σ₂ ^ 2 * Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) := rfl

/-- Linear coefficient
$a_2 = \frac{\sqrt{2}\sigma_1^2}{\sqrt{\sigma_2^2}\sqrt{\sigma_2^2 - \sigma_1^2}} + 2$ in the
disk modulus upper bound polynomial of Lemma 4. -/
@[expose] noncomputable def modulusUpperCoeffA2 (σ₁ σ₂ : ℝ) : ℝ :=
  Real.sqrt 2 * σ₁ ^ 2 / (Real.sqrt (σ₂ ^ 2) * Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) + 2

/-- Definitional unfolding of `modulusUpperCoeffA2`. -/
lemma modulusUpperCoeffA2_def (σ₁ σ₂ : ℝ) :
    modulusUpperCoeffA2 σ₁ σ₂ =
      Real.sqrt 2 * σ₁ ^ 2 / (Real.sqrt (σ₂ ^ 2) * Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) + 2 := rfl

/-- Constant term
$a_3 = \frac{\sigma_1^2}{\sqrt{\sigma_2^2 - \sigma_1^2}} \sqrt{|\log(2\pi\sigma_2^2)|^2 +
\frac{24(\sigma_2^2 - \sigma_1^2)^2}{\sigma_2^4} + \pi^2}$ in the disk modulus upper bound
polynomial of Lemma 4. -/
@[expose] noncomputable def modulusUpperCoeffA3 (σ₁ σ₂ : ℝ) : ℝ :=
  (σ₁ ^ 2 / Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) *
    Real.sqrt (|Real.log (2 * Real.pi * σ₂ ^ 2)| ^ 2 +
      24 * (σ₂ ^ 2 - σ₁ ^ 2) ^ 2 / σ₂ ^ 4 + Real.pi ^ 2)

/-- Definitional unfolding of `modulusUpperCoeffA3`. -/
lemma modulusUpperCoeffA3_def (σ₁ σ₂ : ℝ) :
    modulusUpperCoeffA3 σ₁ σ₂ =
      (σ₁ ^ 2 / Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) *
        Real.sqrt (|Real.log (2 * Real.pi * σ₂ ^ 2)| ^ 2 +
          24 * (σ₂ ^ 2 - σ₁ ^ 2) ^ 2 / σ₂ ^ 4 + Real.pi ^ 2) := rfl

/-- Strict positivity $0 < a_1$ for $0 < \sigma_1 < \sigma_2$. -/
lemma modulusUpperCoeffA1_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    0 < modulusUpperCoeffA1 σ₁ σ₂ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  rw [modulusUpperCoeffA1_def]; positivity

/-- Lower bound $2 < a_2$ for $0 < \sigma_1 < \sigma_2$. -/
lemma two_lt_modulusUpperCoeffA2 {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    2 < modulusUpperCoeffA2 σ₁ σ₂ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  rw [modulusUpperCoeffA2_def]
  have hpos : 0 < Real.sqrt 2 * σ₁ ^ 2 / (Real.sqrt (σ₂ ^ 2) * Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)) := by
    positivity
  linarith

/-- Strict positivity $0 < a_3$ for $0 < \sigma_1 < \sigma_2$. -/
lemma modulusUpperCoeffA3_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    0 < modulusUpperCoeffA3 σ₁ σ₂ := by
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  rw [modulusUpperCoeffA3_def]; have hpi : 0 < Real.pi := Real.pi_pos; positivity

/-- For $0 < \sigma_1 < \sigma_2$ and $B \ge 0$, $2 B \le a_1 B^2 + a_2 B + a_3$. -/
lemma two_mul_le_modulusUpperPoly {σ₁ σ₂ B : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hB : 0 ≤ B) :
    2 * B ≤
      modulusUpperCoeffA1 σ₁ σ₂ * B ^ 2 + modulusUpperCoeffA2 σ₁ σ₂ * B +
        modulusUpperCoeffA3 σ₁ σ₂ := by
  have ha1 := (modulusUpperCoeffA1_pos hσ₁ hσ₁₂).le
  have ha2 := (two_lt_modulusUpperCoeffA2 hσ₁ hσ₁₂).le
  have ha3 := (modulusUpperCoeffA3_pos hσ₁ hσ₁₂).le
  nlinarith [sq_nonneg B]

/-- Modulus upper bound
`‖complexSmoothedPosteriorMean P_X σ₁ σ₂ z‖ ≤ A * exp(‖z‖² / (2(σ₂² - σ₁²)))` for an
amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$. -/
theorem norm_complexSmoothedPosteriorMean_le {P_X : Measure ℝ} {A σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (z : ℂ) :
    ‖complexSmoothedPosteriorMean P_X σ₁ σ₂ z‖ ≤
      A * Real.exp (‖z‖ ^ 2 / (2 * (σ₂ ^ 2 - σ₁ ^ 2))) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  set σ₂₁ := Real.sqrt (σ₂ ^ 2 - σ₁ ^ 2)
  have hσ₂₁ : 0 < σ₂₁ := Real.sqrt_pos.mpr hdiff
  rw [complexSmoothedPosteriorMean_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono :
      ∫ u : ℝ, ‖complexGaussianPDF σ₂₁ ((u : ℂ) - z) * (posteriorMeanX P_X σ₂ u : ℂ)‖ ≤
        ∫ u : ℝ, (A * Real.exp (z.im ^ 2 / (2 * σ₂₁ ^ 2))) * gaussianPDF σ₂₁ (u - z.re) := by
    refine integral_mono (hP.integrable_complexSmoothedPosteriorMean hσ₁ hσ₁₂ z).norm
      ((integrable_gaussianPDF_sub hσ₂₁ z.re).const_mul _) fun u ↦ ?_
    dsimp only
    rw [norm_mul, norm_complexGaussianPDF_ofReal_sub_eq hσ₂₁ u z, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_posteriorMeanX_le hP hσ₂ u)
      (mul_nonneg (Real.exp_pos _).le (gaussianPDF_nonneg _ _))).trans_eq (by ring)
  refine hmono.trans ?_
  rw [integral_const_mul, integral_gaussianPDF_sub_eq_one hσ₂₁ z.re, mul_one, Real.sq_sqrt hdiff.le]
  have him : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im, sq_abs z.im]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right him (by positivity))) hP.nonneg

/-- Sharp disk modulus upper bound on `complexAuxFunctionH P_X σ₁ σ₂ z` for `‖z‖ ≤ B` and
`A ≤ B`. -/
theorem norm_complexAuxFunctionH_le_sharp {P_X : Measure ℝ} {A B σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hAB : A ≤ B) {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖complexAuxFunctionH P_X σ₁ σ₂ z‖ ≤
      (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ *
        Real.exp (B ^ 2 / (2 * σ₁ ^ 2) + B ^ 2 / (2 * (σ₂ ^ 2 - σ₁ ^ 2))) * (2 * B) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hA_nn : 0 ≤ A := hP.nonneg
  have hB_nn : 0 ≤ B := hA_nn.trans hAB
  have h_ratio_pos : 0 < σ₁ ^ 2 / σ₂ ^ 2 := by positivity
  have h_ratio_le : σ₁ ^ 2 / σ₂ ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hσ₂)).mpr
      (sq_le_sq.mpr (by rw [abs_of_pos hσ₁, abs_of_pos hσ₂]; exact hσ₁₂.le))
  have h_z_sq : ‖z‖ ^ 2 ≤ B ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg z), abs_of_nonneg hB_nn]; exact hz)
  set E₁ := Real.exp (B ^ 2 / (2 * σ₁ ^ 2))
  set E₂ := Real.exp (B ^ 2 / (2 * (σ₂ ^ 2 - σ₁ ^ 2)))
  set C₁ := (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹
  have hE₂_ge : 1 ≤ E₂ := Real.one_le_exp (by positivity)
  have hE₁_z : Real.exp (‖z‖ ^ 2 / (2 * σ₁ ^ 2)) ≤ E₁ :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h_z_sq (by positivity))
  have hE₂_z : Real.exp (‖z‖ ^ 2 / (2 * (σ₂ ^ 2 - σ₁ ^ 2))) ≤ E₂ :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h_z_sq (by positivity))
  have h_f1 : ‖complexWiretapOutputPDF P_X σ₁ z‖ ≤ C₁ * E₁ :=
    (hP.norm_complexWiretapOutputPDF_le hσ₁ z).trans
      (mul_le_mul_of_nonneg_left hE₁_z (by positivity))
  have h_w1 : ‖complexWeightedOutputPDF P_X σ₁ z‖ ≤ B * C₁ * E₁ * E₂ := by
    have h1 : ‖complexWeightedOutputPDF P_X σ₁ z‖ ≤ A * C₁ * E₁ :=
      (hP.norm_complexWeightedOutputPDF_le hσ₁ z).trans
        (mul_le_mul_of_nonneg_left hE₁_z (by positivity))
    have h2 : A * C₁ * E₁ ≤ B * C₁ * E₁ := by gcongr
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) hE₂_ge)
  have h_sm : ‖complexSmoothedPosteriorMean P_X σ₁ σ₂ z‖ ≤ B * E₂ :=
    (norm_complexSmoothedPosteriorMean_le hP hσ₁ hσ₁₂ z).trans
      (mul_le_mul hAB hE₂_z (Real.exp_pos _).le hB_nn)
  have h_t1 :
      ‖((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * complexWiretapOutputPDF P_X σ₁ z *
          complexSmoothedPosteriorMean P_X σ₁ σ₂ z‖ ≤
        (σ₁ ^ 2 / σ₂ ^ 2) * B * C₁ * E₁ * E₂ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_ratio_pos.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h_f1 h_ratio_pos.le) h_sm (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h_t2 :
      ‖((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z * complexWiretapOutputPDF P_X σ₁ z‖ ≤
        (1 - σ₁ ^ 2 / σ₂ ^ 2) * B * C₁ * E₁ * E₂ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h_ratio_le)]
    have h1 :
        (1 - σ₁ ^ 2 / σ₂ ^ 2) * ‖z‖ * ‖complexWiretapOutputPDF P_X σ₁ z‖ ≤
          (1 - σ₁ ^ 2 / σ₂ ^ 2) * B * (C₁ * E₁) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h_ratio_le)) h_f1 (norm_nonneg _)
        (mul_nonneg (sub_nonneg.mpr h_ratio_le) hB_nn)
    exact h1.trans ((le_mul_of_one_le_right (by positivity) hE₂_ge).trans_eq (by ring))
  rw [complexAuxFunctionH_def, Real.exp_add]
  have htri :
      ‖((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * complexWiretapOutputPDF P_X σ₁ z *
            complexSmoothedPosteriorMean P_X σ₁ σ₂ z +
          ((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z * complexWiretapOutputPDF P_X σ₁ z -
          complexWeightedOutputPDF P_X σ₁ z‖ ≤
        ‖((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * complexWiretapOutputPDF P_X σ₁ z *
            complexSmoothedPosteriorMean P_X σ₁ σ₂ z‖ +
          ‖((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z * complexWiretapOutputPDF P_X σ₁ z‖ +
          ‖complexWeightedOutputPDF P_X σ₁ z‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact htri.trans ((add_le_add (add_le_add h_t1 h_t2) h_w1).trans_eq (by ring))

/-- **Repaired Lemma 4 (Disk Modulus Upper Bound)**: for any amplitude-constrained input
distribution $P_X$ ($|X| \le A$), $0 < \sigma_1 < \sigma_2$, and $B \ge A$, every
$z \in \mathcal{D}_B = \{z \in \mathbb{C} : |z| \le B\}$ satisfies
$$|\breve{h}(z)| \le \frac{1}{\sqrt{2\pi\sigma_1^2}}
\exp\!\left(\frac{B^2}{2\sigma_1^2} + \frac{B^2}{2(\sigma_2^2 - \sigma_1^2)}\right)
(a_1 B^2 + a_2 B + a_3).$$ -/
theorem lemma4_modulus_upper_bound_repaired {P_X : Measure ℝ} {A B σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hAB : A ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) B,
      ‖complexAuxFunctionH P_X σ₁ σ₂ z‖ ≤
        (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ *
          Real.exp (B ^ 2 / (2 * σ₁ ^ 2) + B ^ 2 / (2 * (σ₂ ^ 2 - σ₁ ^ 2))) *
          (modulusUpperCoeffA1 σ₁ σ₂ * B ^ 2 + modulusUpperCoeffA2 σ₁ σ₂ * B +
            modulusUpperCoeffA3 σ₁ σ₂) := by
  intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hB_nn : 0 ≤ B := hP.nonneg.trans hAB
  refine (norm_complexAuxFunctionH_le_sharp hP hσ₁ hσ₁₂ hAB hz).trans ?_
  exact mul_le_mul_of_nonneg_left (two_mul_le_modulusUpperPoly hσ₁ hσ₁₂ hB_nn) (by positivity)

/-- Supremum form of the repaired Lemma 4 disk modulus upper bound on
`Metric.closedBall (0 : ℂ) B`. -/
theorem lemma4_sSup_modulus_upper_bound_repaired {P_X : Measure ℝ} {A B σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hAB : A ≤ B) :
    sSup ((fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖) '' Metric.closedBall (0 : ℂ) B) ≤
      (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ *
        Real.exp (B ^ 2 / (2 * σ₁ ^ 2) + B ^ 2 / (2 * (σ₂ ^ 2 - σ₁ ^ 2))) *
        (modulusUpperCoeffA1 σ₁ σ₂ * B ^ 2 + modulusUpperCoeffA2 σ₁ σ₂ * B +
          modulusUpperCoeffA3 σ₁ σ₂) := by
  have hB_nn : 0 ≤ B := hP.nonneg.trans hAB
  refine csSup_le
    ⟨‖complexAuxFunctionH P_X σ₁ σ₂ 0‖, ⟨0, Metric.mem_closedBall_self hB_nn, rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact lemma4_modulus_upper_bound_repaired hP hσ₁ hσ₁₂ hAB z hz

/-- Closed-form conditional expectation (posterior mean)
$\mathbb{E}[X^\star \mid Y_\sigma = u] = A \tanh(A u / \sigma^2)$ under `binaryAntipodalMeasure A`
for $\sigma > 0$. -/
theorem posteriorMeanX_binaryAntipodalMeasure (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    posteriorMeanX (binaryAntipodalMeasure A) σ u =
      A * Real.sinh (A * u / σ ^ 2) / Real.cosh (A * u / σ ^ 2) := by
  have h2π : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [posteriorMeanX_def, wiretapOutputPDF_binaryAntipodalMeasure_of_pos A hσ u,
    integral_binaryAntipodalMeasure]
  simp only [smul_eq_mul]
  rw [gaussianPDF_of_pos hσ (u - -A), gaussianPDF_of_pos hσ (u - A), Real.sinh_eq]
  have h1 : -(u - -A) ^ 2 / (2 * σ ^ 2) = -(u ^ 2 + A ^ 2) / (2 * σ ^ 2) + -(A * u / σ ^ 2) := by
    field_simp [hσ.ne']; ring
  have h2 : -(u - A) ^ 2 / (2 * σ ^ 2) = -(u ^ 2 + A ^ 2) / (2 * σ ^ 2) + A * u / σ ^ 2 := by
    field_simp [hσ.ne']; ring
  rw [h1, h2, Real.exp_add, Real.exp_add]
  have hnum :
      1 / 2 * (-A * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          (Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ ^ 2)) * Real.exp (-(A * u / σ ^ 2))))) +
        1 / 2 * (A * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          (Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ ^ 2)) * Real.exp (A * u / σ ^ 2)))) =
      ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ ^ 2))) *
        (A * ((Real.exp (A * u / σ ^ 2) - Real.exp (-(A * u / σ ^ 2))) / 2)) := by ring
  rw [hnum, mul_div_mul_left _ _
    (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr h2π).ne') (Real.exp_pos _).ne')]

private lemma norm_complexWiretapOutputPDF_binaryAntipodalMeasure_vertical_ge
    {A σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (1 / 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (1 - Real.exp (-2 * A ^ 2 / σ ^ 2)) *
        Real.exp (y ^ 2 / (2 * σ ^ 2)) ≤
      ‖complexWiretapOutputPDF (binaryAntipodalMeasure A) σ ((A : ℂ) + Complex.I * (y : ℂ))‖ := by
  set z : ℂ := (A : ℂ) + Complex.I * (y : ℂ)
  rw [complexWiretapOutputPDF_def, integral_binaryAntipodalMeasure]
  set a : ℂ := (1 / 2 : ℝ) • complexGaussianPDF σ (z - ((-A : ℝ) : ℂ))
  set b : ℂ := (1 / 2 : ℝ) • complexGaussianPDF σ (z - (A : ℂ))
  have hrev : ‖b‖ - ‖a‖ ≤ ‖a + b‖ := by
    have htri := norm_sub_le (a + b) a; rw [add_sub_cancel_left] at htri; linarith
  have hz_re : z.re = A := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hb : ‖b‖ =
      (1 / 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (y ^ 2 / (2 * σ ^ 2)) := by
    change ‖(1 / 2 : ℝ) • complexGaussianPDF σ (z - (A : ℂ))‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_complexGaussianPDF_sub_ofReal, hz_re,
      hz_im, sub_self]
    ring_nf
  have ha : ‖a‖ =
      (1 / 2) * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-2 * A ^ 2 / σ ^ 2) *
        Real.exp (y ^ 2 / (2 * σ ^ 2)) := by
    change ‖(1 / 2 : ℝ) • complexGaussianPDF σ (z - ((-A : ℝ) : ℂ))‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_complexGaussianPDF_sub_ofReal, hz_re,
      hz_im]
    have hexp :
        (y ^ 2 - (A - -A) ^ 2) / (2 * σ ^ 2) = -2 * A ^ 2 / σ ^ 2 + y ^ 2 / (2 * σ ^ 2) := by
      field_simp [hσ.ne']; ring
    rw [hexp, Real.exp_add]; ring
  linarith

private lemma quad_radius_poly_le {a₁ a₂ a₃ A y B : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hA : 0 ≤ A) (hB_sq : B ^ 2 = A ^ 2 + y ^ 2) :
    (a₁ * B ^ 2 + a₂ * B + a₃) + B + A ≤ (a₁ + a₂ + a₃ + 2 + A) * (1 + A ^ 2) * (1 + y ^ 2) := by
  have hB_le : B ≤ 1 + B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
  have h1_B_sq_le : 1 + B ^ 2 ≤ (1 + A ^ 2) * (1 + y ^ 2) := by
    rw [hB_sq]; nlinarith [sq_nonneg (A * y)]
  have hB_le' : B ≤ (1 + A ^ 2) * (1 + y ^ 2) := hB_le.trans h1_B_sq_le
  have h1_le : 1 ≤ (1 + A ^ 2) * (1 + y ^ 2) := by nlinarith [sq_nonneg A, sq_nonneg y]
  have hA_le : A ≤ A * ((1 + A ^ 2) * (1 + y ^ 2)) := le_mul_of_one_le_right hA h1_le
  nlinarith

private lemma exists_poly_bound_on_vertical_of_unrepaired_lemma4 {σ₁ σ₂ A : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hA : 0 < A)
    (hunrep : ∀ B ≥ A, ∀ z ∈ Metric.closedBall (0 : ℂ) B,
      ‖complexAuxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ z‖ ≤
        (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (B ^ 2 / (2 * σ₁ ^ 2)) *
          (modulusUpperCoeffA1 σ₁ σ₂ * B ^ 2 + modulusUpperCoeffA2 σ₁ σ₂ * B +
            modulusUpperCoeffA3 σ₁ σ₂)) :
    ∃ M > 0, ∀ y : ℝ,
      ‖complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂
          ((A : ℂ) + Complex.I * (y : ℂ))‖ ≤ M * (1 + y ^ 2) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hP : IsAmplitudeConstrained (binaryAntipodalMeasure A) A :=
    isAmplitudeConstrained_binaryAntipodalMeasure hA
  set c₀ := (σ₁ ^ 2 / σ₂ ^ 2) * (1 / 2) * (1 - Real.exp (-2 * A ^ 2 / σ₁ ^ 2))
  have hexp_lt : Real.exp (-2 * A ^ 2 / σ₁ ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith) (by positivity))
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]; have : 0 < 1 - Real.exp (-2 * A ^ 2 / σ₁ ^ 2) := sub_pos.mpr hexp_lt; positivity
  set a₁ := modulusUpperCoeffA1 σ₁ σ₂
  set a₂ := modulusUpperCoeffA2 σ₁ σ₂
  set a₃ := modulusUpperCoeffA3 σ₁ σ₂
  have ha₁ : 0 < a₁ := modulusUpperCoeffA1_pos hσ₁ hσ₁₂
  have ha₂ : 0 < a₂ := zero_lt_two.trans (two_lt_modulusUpperCoeffA2 hσ₁ hσ₁₂)
  have ha₃ : 0 < a₃ := modulusUpperCoeffA3_pos hσ₁ hσ₁₂
  set K := Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * ((a₁ + a₂ + a₃ + 2 + A) * (1 + A ^ 2))
  have hK_pos : 0 < K := by positivity
  refine ⟨K / c₀, div_pos hK_pos hc₀_pos, fun y ↦ ?_⟩
  set z : ℂ := (A : ℂ) + Complex.I * (y : ℂ)
  set B : ℝ := Real.sqrt (A ^ 2 + y ^ 2)
  have hB_sq : B ^ 2 = A ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hAB : A ≤ B := by
    rw [← Real.sqrt_sq hA.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hz_norm : ‖z‖ = B := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : z.re = A := by simp [z]
    have him : z.im = y := by simp [z]
    rw [hre, him]; dsimp [B]; congr 1; ring
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) B := by
    rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
  have h_h := hunrep B hAB z hz_mem
  have h_f1 := hP.norm_complexWiretapOutputPDF_le hσ₁ z
  have h_w1 := hP.norm_complexWeightedOutputPDF_le hσ₁ z
  rw [hz_norm] at h_f1 h_w1
  have h_id :
      ((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z *
          complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ z =
        complexAuxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ z -
          ((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z *
            complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z +
          complexWeightedOutputPDF (binaryAntipodalMeasure A) σ₁ z := by
    rw [complexAuxFunctionH_def]; ring
  have h_ratio_le : σ₁ ^ 2 / σ₂ ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hσ₂)).mpr
      (sq_le_sq.mpr (by rw [abs_of_pos hσ₁, abs_of_pos hσ₂]; exact hσ₁₂.le))
  have h_abs_one_sub : |1 - σ₁ ^ 2 / σ₂ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h_ratio_le)]
    linarith [show 0 ≤ σ₁ ^ 2 / σ₂ ^ 2 by positivity]
  set E_y := (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (y ^ 2 / (2 * σ₁ ^ 2))
  have hE_y_pos : 0 < E_y := by positivity
  have hE_B :
      (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (B ^ 2 / (2 * σ₁ ^ 2)) =
        Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y := by
    dsimp [E_y]; rw [hB_sq, add_div, Real.exp_add]; ring
  have h_lhs_ge :
      c₀ * E_y *
          ‖complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ z‖ ≤
        ‖((σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) *
            complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z *
            complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hge := norm_complexWiretapOutputPDF_binaryAntipodalMeasure_vertical_ge (A := A) hσ₁ y
    have h1 : c₀ * E_y =
        (σ₁ ^ 2 / σ₂ ^ 2) * ((1 / 2) * (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ *
          (1 - Real.exp (-2 * A ^ 2 / σ₁ ^ 2)) * Real.exp (y ^ 2 / (2 * σ₁ ^ 2))) := by
      dsimp [c₀, E_y]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (by positivity)) (norm_nonneg _)
  have h_rhs_le :
      ‖complexAuxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ z -
          ((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z *
            complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z +
          complexWeightedOutputPDF (binaryAntipodalMeasure A) σ₁ z‖ ≤ K * (1 + y ^ 2) * E_y := by
    have htri :
        ‖complexAuxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ z -
            ((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z *
              complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z +
            complexWeightedOutputPDF (binaryAntipodalMeasure A) σ₁ z‖ ≤
          ‖complexAuxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ z‖ +
            ‖((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z *
              complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z‖ +
            ‖complexWeightedOutputPDF (binaryAntipodalMeasure A) σ₁ z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h_f1' :
        ‖complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z‖ ≤
          Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y := h_f1.trans_eq hE_B
    have h_mid :
        ‖((1 - σ₁ ^ 2 / σ₂ ^ 2 : ℝ) : ℂ) * z *
            complexWiretapOutputPDF (binaryAntipodalMeasure A) σ₁ z‖ ≤
          B * (Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz_norm]
      have h1 : |1 - σ₁ ^ 2 / σ₂ ^ 2| * B ≤ 1 * B :=
        mul_le_mul_of_nonneg_right h_abs_one_sub (hA.le.trans hAB)
      rw [one_mul] at h1
      exact mul_le_mul h1 h_f1' (norm_nonneg _) (hA.le.trans hAB)
    have h_h' :
        ‖complexAuxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ z‖ ≤
          Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y * (a₁ * B ^ 2 + a₂ * B + a₃) :=
      h_h.trans_eq (by rw [hE_B])
    have h_w1' :
        ‖complexWeightedOutputPDF (binaryAntipodalMeasure A) σ₁ z‖ ≤
          A * (Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y) :=
      h_w1.trans_eq (by rw [mul_assoc, hE_B])
    have h_poly := quad_radius_poly_le ha₁.le ha₂.le ha₃.le hA.le hB_sq
    refine htri.trans ((add_le_add (add_le_add h_h' h_mid) h_w1').trans ?_)
    have h_eq :
        Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y * (a₁ * B ^ 2 + a₂ * B + a₃) +
            B * (Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y) +
            A * (Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y) =
          Real.exp (A ^ 2 / (2 * σ₁ ^ 2)) * E_y * ((a₁ * B ^ 2 + a₂ * B + a₃) + B + A) := by ring
    rw [h_eq]
    exact (mul_le_mul_of_nonneg_left h_poly (by positivity)).trans_eq (by dsimp [K]; ring)
  rw [h_id] at h_lhs_ge
  have h_comb := h_lhs_ge.trans h_rhs_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
  have h_cancel :
      ‖complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ z‖ * c₀ * E_y ≤
        K * (1 + y ^ 2) * E_y := by
    calc ‖complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ z‖ * c₀ * E_y =
          c₀ * E_y * ‖complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ z‖ := by ring
      _ ≤ K * (1 + y ^ 2) * E_y := h_comb
  exact le_of_mul_le_mul_right h_cancel hE_y_pos

private lemma exp_mul_complexSmoothedPosteriorMean_vertical_eq {σ₁ σ₂ A : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    let v := σ₂ ^ 2 - σ₁ ^ 2
    let σ₂₁ := Real.sqrt v
    ((Real.exp (-y ^ 2 / (2 * v)) : ℝ) : ℂ) *
        complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂
          ((A : ℂ) + Complex.I * (y : ℂ)) =
      ∫ w : ℝ, ((gaussianPDF σ₂₁ w * posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + w) : ℝ) :
        ℂ) * Complex.exp (Complex.I * (w : ℂ) * (y : ℂ) / (v : ℂ)) := by
  intro v σ₂₁
  have hv : 0 < v := sq_sub_sq_pos hσ₁ hσ₁₂
  have hσ₂₁ : 0 < σ₂₁ := Real.sqrt_pos.mpr hv
  have hσ₂₁_sq : σ₂₁ ^ 2 = v := Real.sq_sqrt hv.le
  rw [complexSmoothedPosteriorMean_def,
    ← integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ complexGaussianPDF σ₂₁ ((u : ℂ) - ((A : ℂ) + Complex.I * (y : ℂ))) *
        (posteriorMeanX (binaryAntipodalMeasure A) σ₂ u : ℂ)) A,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [add_comm w A, complexGaussianPDF_def, gaussianPDF_of_pos hσ₂₁ w, hσ₂₁_sq,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
    Complex.ofReal_exp]
  have h_sub :
      ((A + w : ℝ) : ℂ) - ((A : ℂ) + Complex.I * (y : ℂ)) = (w : ℂ) - Complex.I * (y : ℂ) := by
    push_cast; ring
  have h_cast_sq : (σ₂₁ : ℂ) ^ 2 = (v : ℂ) := by norm_cast
  rw [h_sub, h_cast_sq]
  have hexp_eq :
      Complex.exp ((-y ^ 2 / (2 * v) : ℝ) : ℂ) *
          Complex.exp (-((w : ℂ) - Complex.I * (y : ℂ)) ^ 2 / (2 * (v : ℂ))) =
        Complex.exp ((-w ^ 2 / (2 * v) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (w : ℂ) * (y : ℂ) / (v : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    push_cast; field_simp [hv_ne]; ring_nf; rw [Complex.I_sq]; ring
  calc Complex.exp ((-y ^ 2 / (2 * v) : ℝ) : ℂ) *
        (((Real.sqrt (2 * Real.pi * v) : ℂ))⁻¹ *
          Complex.exp (-((w : ℂ) - Complex.I * (y : ℂ)) ^ 2 / (2 * (v : ℂ))) *
          (posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + w) : ℂ)) =
      ((Real.sqrt (2 * Real.pi * v) : ℂ))⁻¹ *
        (Complex.exp ((-y ^ 2 / (2 * v) : ℝ) : ℂ) *
          Complex.exp (-((w : ℂ) - Complex.I * (y : ℂ)) ^ 2 / (2 * (v : ℂ)))) *
        (posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + w) : ℂ) := by ring
    _ = ((Real.sqrt (2 * Real.pi * v) : ℂ))⁻¹ *
        (Complex.exp ((-w ^ 2 / (2 * v) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (w : ℂ) * (y : ℂ) / (v : ℂ))) *
        (posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + w) : ℂ) := by rw [hexp_eq]
    _ = ((Real.sqrt (2 * Real.pi * v) : ℂ))⁻¹ * Complex.exp ((-w ^ 2 / (2 * v) : ℝ) : ℂ) *
        (posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + w) : ℂ) *
        Complex.exp (Complex.I * (w : ℂ) * (y : ℂ) / (v : ℂ)) := by ring

private lemma one_add_sq_sq_mul_exp_neg_div_eight_le {v : ℝ} (hv : 0 < v) (y : ℝ) :
    (1 + y ^ 2) ^ 2 * Real.exp (-y ^ 2 / (8 * v)) ≤ (1 + 16 * v) ^ 2 := by
  set u := y ^ 2 / (8 * v)
  have hu : 0 ≤ u := by positivity
  have hy : 1 + y ^ 2 ≤ (1 + 16 * v) * (1 + u / 2) := by
    have : y ^ 2 = 8 * v * u := by dsimp [u]; field_simp [hv.ne']
    nlinarith
  have hexp_half : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have h1 : 1 + y ^ 2 ≤ (1 + 16 * v) * Real.exp (u / 2) :=
    hy.trans (mul_le_mul_of_nonneg_left hexp_half (by positivity))
  have hsq : (1 + y ^ 2) ^ 2 ≤ (1 + 16 * v) ^ 2 * Real.exp u := by
    calc (1 + y ^ 2) ^ 2 ≤ ((1 + 16 * v) * Real.exp (u / 2)) ^ 2 :=
          sq_le_sq.mpr
            (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; exact h1)
      _ = (1 + 16 * v) ^ 2 * (Real.exp (u / 2) * Real.exp (u / 2)) := by ring
      _ = (1 + 16 * v) ^ 2 * Real.exp u := by rw [← Real.exp_add, add_halves]
  rw [neg_div (8 * v) (y ^ 2)]
  calc (1 + y ^ 2) ^ 2 * Real.exp (-u) ≤ ((1 + 16 * v) ^ 2 * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = (1 + 16 * v) ^ 2 * (Real.exp u * Real.exp (-u)) := by ring
    _ = (1 + 16 * v) ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma norm_exp_quad_phase_le_on_ball {v : ℝ} (hv : 0 < v)
    {z₀ w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball z₀ 1) (y : ℝ) :
    ‖Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ))‖ ≤
      Real.exp ((‖z₀‖ + 1) ^ 2 / v) * Real.exp (-y ^ 2 / (8 * v)) *
        (Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
          gaussianPDF (2 * Real.sqrt v) (y - 0)) := by
  have hnorm : ‖w₀‖ ≤ ‖z₀‖ + 1 := norm_le_add_one_of_mem_ball hw₀
  have him : |w₀.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm w₀).trans hnorm
  have h2σ : 0 < 2 * Real.sqrt v := by positivity
  rw [Complex.norm_exp, gaussianPDF_of_pos h2σ (y - 0), sub_zero]
  have h2π : 0 < 2 * Real.pi * (2 * Real.sqrt v) ^ 2 := by positivity
  rw [← mul_assoc (Real.sqrt _), mul_inv_cancel₀ (Real.sqrt_pos.mpr h2π).ne', one_mul,
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hre :
      (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ)).re =
        (-y ^ 2 / 2 + w₀.im * y) / v := by
    rw [Complex.sub_re, re_div_two_mul_ofReal, re_div_ofReal, sq]
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, mul_pow, Real.sq_sqrt hv.le]
  have hprod : w₀.im * y ≤ y ^ 2 / 4 + (‖z₀‖ + 1) ^ 2 := by
    have h1 : w₀.im * y ≤ |w₀.im| * |y| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |w₀.im| * |y| ≤ (‖z₀‖ + 1) * |y| := mul_le_mul_of_nonneg_right him (abs_nonneg y)
    have h3 : (‖z₀‖ + 1) * |y| ≤ y ^ 2 / 4 + (‖z₀‖ + 1) ^ 2 := by
      nlinarith [sq_nonneg (|y| / 2 - (‖z₀‖ + 1)), sq_abs y]
    exact (h1.trans h2).trans h3
  have hdiv_le : (-y ^ 2 / 2 + w₀.im * y) / v ≤ ((‖z₀‖ + 1) ^ 2 - y ^ 2 / 4) / v :=
    div_le_div_of_nonneg_right (by linarith) hv.le
  refine hdiv_le.trans_eq ?_
  field_simp [hv.ne']; ring

private lemma integrable_fourierTransformPhi {v M : ℝ} (hv : 0 < v) {Φ : ℝ → ℂ}
    (hΦ_cont : Continuous Φ) (hΦ_le : ∀ y : ℝ, ‖Φ y‖ ≤ M * (1 + y ^ 2)) (w₀ : ℂ) :
    Integrable (fun y : ℝ ↦
      Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ)) * Φ y)
      volume := by
  have h2σ : 0 < 2 * Real.sqrt v := by positivity
  have hM : 0 ≤ M := by have h0 := (norm_nonneg (Φ 0)).trans (hΦ_le 0); linarith
  set C := M * Real.exp ((‖w₀‖ + 1) ^ 2 / v) * (1 + 16 * v) ^ 2 *
    Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2)
  have hcont : Continuous (fun y : ℝ ↦
      Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ)) * Φ y) :=
    (Continuous.cexp (by fun_prop)).mul hΦ_cont
  refine ((integrable_gaussianPDF_sub h2σ 0).const_mul C).mono'
    hcont.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul]
  have hexp := norm_exp_quad_phase_le_on_ball hv (z₀ := w₀) (w₀ := w₀)
    (Metric.mem_ball_self zero_lt_one) y
  have hpoly : (1 + y ^ 2) * Real.exp (-y ^ 2 / (8 * v)) ≤ (1 + 16 * v) ^ 2 := by
    have h1 : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ 2 := by nlinarith [sq_nonneg y]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
      (one_add_sq_sq_mul_exp_neg_div_eight_le hv y)
  have hgauss_nn : 0 ≤ gaussianPDF (2 * Real.sqrt v) (y - 0) := gaussianPDF_nonneg _ _
  calc ‖Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ))‖ *
        ‖Φ y‖ ≤
      (Real.exp ((‖w₀‖ + 1) ^ 2 / v) * Real.exp (-y ^ 2 / (8 * v)) *
        (Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
          gaussianPDF (2 * Real.sqrt v) (y - 0))) * (M * (1 + y ^ 2)) :=
      mul_le_mul hexp (hΦ_le y) (norm_nonneg _) (by positivity)
    _ = ((1 + y ^ 2) * Real.exp (-y ^ 2 / (8 * v))) *
        (M * Real.exp ((‖w₀‖ + 1) ^ 2 / v) *
          Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
          gaussianPDF (2 * Real.sqrt v) (y - 0)) := by ring
    _ ≤ (1 + 16 * v) ^ 2 *
        (M * Real.exp ((‖w₀‖ + 1) ^ 2 / v) *
          Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
          gaussianPDF (2 * Real.sqrt v) (y - 0)) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = C * gaussianPDF (2 * Real.sqrt v) (y - 0) := by dsimp [C]; ring

private lemma differentiable_fourierTransformPhi {v M : ℝ} (hv : 0 < v) {Φ : ℝ → ℂ}
    (hΦ_cont : Continuous Φ) (hΦ_le : ∀ y : ℝ, ‖Φ y‖ ≤ M * (1 + y ^ 2)) :
    Differentiable ℂ (fun w₀ : ℂ ↦
      (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
          Complex.I * w₀ * (y : ℂ) / (v : ℂ)) * Φ y) := by
  have h2σ : 0 < 2 * Real.sqrt v := by positivity
  have hM : 0 ≤ M := by have h0 := (norm_nonneg (Φ 0)).trans (hΦ_le 0); linarith
  refine (differentiable_const _).mul (fun z₀ ↦ ?_)
  set C := M * (1 / v) * Real.exp ((‖z₀‖ + 1) ^ 2 / v) * (1 + 16 * v) ^ 2 *
    Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2)
  let F : ℂ → ℝ → ℂ := fun w₀ y ↦
    Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ)) * Φ y
  let F' : ℂ → ℝ → ℂ := fun w₀ y ↦
    (-Complex.I * (y : ℂ) / (v : ℂ)) *
      Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ)) * Φ y
  have hF'_cont : Continuous (F' z₀) := by
    dsimp only [F']
    exact (Continuous.mul (by fun_prop) (Continuous.cexp (by fun_prop))).mul hΦ_cont
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ 1)
    (bound := fun y ↦ C * gaussianPDF (2 * Real.sqrt v) (y - 0))
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun w₀ ↦
      (integrable_fourierTransformPhi hv hΦ_cont hΦ_le w₀).aestronglyMeasurable)
    (integrable_fourierTransformPhi hv hΦ_cont hΦ_le z₀)
    hF'_cont.measurable.aestronglyMeasurable (ae_of_all _ fun y w₀ hw₀ ↦ ?_)
    ((integrable_gaussianPDF_sub h2σ 0).const_mul C)
    (ae_of_all _ fun y w₀ _ ↦ ?_)).2.differentiableAt
  · dsimp only [F']
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hv.le]
    have hexp := norm_exp_quad_phase_le_on_ball hv hw₀ y
    have hgauss_nn : 0 ≤ gaussianPDF (2 * Real.sqrt v) (y - 0) := gaussianPDF_nonneg _ _
    have hpoly : |y| * (1 + y ^ 2) * Real.exp (-y ^ 2 / (8 * v)) ≤ (1 + 16 * v) ^ 2 := by
      have hy : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
      have h1 : |y| * (1 + y ^ 2) ≤ (1 + y ^ 2) ^ 2 := by nlinarith [hy, sq_nonneg y]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
        (one_add_sq_sq_mul_exp_neg_div_eight_le hv y)
    have h1 :
        |y| / v *
            ‖Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * w₀ * (y : ℂ) / (v : ℂ))‖ *
            ‖Φ y‖ ≤
          |y| / v * (Real.exp ((‖z₀‖ + 1) ^ 2 / v) * Real.exp (-y ^ 2 / (8 * v)) *
            (Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
              gaussianPDF (2 * Real.sqrt v) (y - 0))) * (M * (1 + y ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (hΦ_le y)
        (norm_nonneg _) (by positivity)
    refine h1.trans ?_
    calc |y| / v * (Real.exp ((‖z₀‖ + 1) ^ 2 / v) * Real.exp (-y ^ 2 / (8 * v)) *
          (Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
            gaussianPDF (2 * Real.sqrt v) (y - 0))) * (M * (1 + y ^ 2)) =
        (|y| * (1 + y ^ 2) * Real.exp (-y ^ 2 / (8 * v))) *
          (M * (1 / v) * Real.exp ((‖z₀‖ + 1) ^ 2 / v) *
            Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
            gaussianPDF (2 * Real.sqrt v) (y - 0)) := by ring
      _ ≤ (1 + 16 * v) ^ 2 *
          (M * (1 / v) * Real.exp ((‖z₀‖ + 1) ^ 2 / v) *
            Real.sqrt (2 * Real.pi * (2 * Real.sqrt v) ^ 2) *
            gaussianPDF (2 * Real.sqrt v) (y - 0)) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = C * gaussianPDF (2 * Real.sqrt v) (y - 0) := by dsimp [C]; ring
  · dsimp only [F, F']
    have hlin : HasDerivAt
        (fun z : ℂ ↦ -(y : ℂ) ^ 2 / (2 * (v : ℂ)) - Complex.I * z * (y : ℂ) / (v : ℂ))
        (-Complex.I * (y : ℂ) / (v : ℂ)) w₀ := by
      have h1 : HasDerivAt (fun z : ℂ ↦ Complex.I * z * (y : ℂ) / (v : ℂ))
          (Complex.I * 1 * (y : ℂ) / (v : ℂ)) w₀ :=
        (((hasDerivAt_id w₀).const_mul Complex.I).mul_const (y : ℂ)).div_const (v : ℂ)
      exact ((hasDerivAt_const w₀ (-(y : ℂ) ^ 2 / (2 * (v : ℂ)))).sub h1).congr_deriv (by ring)
    exact (hlin.cexp.mul_const (Φ y)).congr_deriv (by ring)

private lemma integral_cexp_neg_real_sq_add_imag_eq
    {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) (w x₀ : ℝ) :
    (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) +
          Complex.I * ((w - x₀ : ℝ) : ℂ) * (y : ℂ) / (v : ℂ)) =
      (gaussianPDF (Real.sqrt ε * Real.sqrt v) (w - x₀) : ℂ) := by
  set a := ε / (2 * v)
  have ha : 0 < a := by positivity
  set t := (w - x₀) / v
  have hre : (-(a : ℂ)).re < 0 := by simpa using ha
  have h_rew :
      (fun y : ℝ ↦ Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) +
        Complex.I * ((w - x₀ : ℝ) : ℂ) * (y : ℂ) / (v : ℂ))) =
      fun y : ℝ ↦ Complex.exp (-(a : ℂ) * (y : ℂ) ^ 2 + ((t : ℂ) * Complex.I) * (y : ℂ) + 0) := by
    ext y; congr 1; dsimp [a, t]; push_cast; ring
  rw [h_rew, integral_cexp_quadratic hre ((t : ℂ) * Complex.I) 0]
  simp only [neg_neg, zero_sub]
  have hpi : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  have hexp :
      Complex.exp (-(((t : ℂ) * Complex.I) ^ 2 / (4 * -(a : ℂ)))) =
        ((Real.exp (-t ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    rw [mul_pow, Complex.I_sq, mul_neg_one]; push_cast; field_simp [ha.ne']
  rw [hpi, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  have hs : 0 < Real.sqrt ε * Real.sqrt v := by positivity
  rw [gaussianPDF_of_pos hs (w - x₀), ← mul_assoc]; congr 1
  · have h_rad : Real.pi / a = (2 * Real.pi * v) / ε := by
      dsimp [a]; field_simp [hv.ne', hε.ne']
    have h2πv : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
    have hε_sqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have h_mul : 2 * Real.pi * (Real.sqrt ε * Real.sqrt v) ^ 2 = (2 * Real.pi * v) * ε := by
      rw [mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hv.le]; ring
    have h_lhs : 2 * Real.pi * v = Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * v) :=
      (Real.mul_self_sqrt (by positivity)).symm
    rw [h_rad, Real.sqrt_div (by positivity), h_mul,
      Real.sqrt_mul (x := 2 * Real.pi * v) (by positivity) ε]
    (conv_lhs => arg 1; rw [h_lhs])
    field_simp [h2πv.ne', hε_sqrt.ne']
  · congr 1
    rw [mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hv.le]
    dsimp [a, t]; field_simp [hv.ne', hε.ne']; ring

private lemma integral_mul_gaussianPDF_scale_eq {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (x₀ : ℝ) :
    ∫ w : ℝ, f w * gaussianPDF s (w - x₀) = ∫ u : ℝ, f (s * u + x₀) * gaussianPDF 1 u := by
  have h_scale : ∀ u : ℝ, f (s * u + x₀) * gaussianPDF 1 u =
      s * (f (s * u + x₀) * gaussianPDF s (s * u)) := fun u ↦ by
    rw [gaussianPDF_of_pos zero_lt_one u, gaussianPDF_of_pos hs (s * u)]
    have hsqrt : (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ = s * (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ := by
      have h2π : 0 < 2 * Real.pi := by positivity
      rw [one_pow, mul_one, Real.sqrt_mul h2π.le, Real.sqrt_sq hs.le, mul_inv]
      field_simp [hs.ne', (Real.sqrt_pos.mpr h2π).ne']
    have hexp : -(s * u) ^ 2 / (2 * s ^ 2) = -u ^ 2 / (2 * 1 ^ 2) := by field_simp [hs.ne']
    rw [hexp, hsqrt]; ring
  simp_rw [h_scale]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun z : ℝ ↦ f (z + x₀) * gaussianPDF s z) s,
    smul_eq_mul, abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
    ← integral_add_right_eq_self (fun w : ℝ ↦ f w * gaussianPDF s (w - x₀)) x₀]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [add_sub_cancel_right])

private lemma fourierTransformPhi_ofReal_eq {σ₁ σ₂ A M : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hA : 0 < A)
    (hΦ_le : ∀ y : ℝ,
      ‖complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂
          ((A : ℂ) + Complex.I * (y : ℂ))‖ ≤ M * (1 + y ^ 2))
    (x₀ : ℝ) :
    let v := σ₂ ^ 2 - σ₁ ^ 2
    let σ₂₁ := Real.sqrt v
    (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
        (∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
            Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) *
          complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂
            ((A : ℂ) + Complex.I * (y : ℂ))) =
      ((gaussianPDF σ₂₁ x₀ * posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + x₀) : ℝ) : ℂ) := by
  intro v σ₂₁
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hv : 0 < v := sq_sub_sq_pos hσ₁ hσ₁₂
  have hσ₂₁ : 0 < σ₂₁ := Real.sqrt_pos.mpr hv
  have hP : IsAmplitudeConstrained (binaryAntipodalMeasure A) A :=
    isAmplitudeConstrained_binaryAntipodalMeasure hA
  set Φ : ℝ → ℂ := fun y ↦
    complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ ((A : ℂ) + Complex.I * (y : ℂ))
  have hΦ_cont : Continuous Φ :=
    (hP.differentiable_complexSmoothedPosteriorMean hσ₁ hσ₁₂).continuous.comp (by fun_prop)
  set f : ℝ → ℝ := fun w ↦ gaussianPDF σ₂₁ w * posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + w)
  have hf_cont : Continuous f := by
    have hc1 : Continuous (fun w : ℝ ↦ gaussianPDF σ₂₁ w) := by
      simp_rw [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
    exact hc1.mul ((continuous_posteriorMeanX (binaryAntipodalMeasure A) hσ₂).comp
      (continuous_const.add continuous_id))
  have hf_le_gauss : ∀ w : ℝ, |f w| ≤ A * gaussianPDF σ₂₁ w := fun w ↦ by
    change |gaussianPDF σ₂₁ w * posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + w)| ≤ _
    rw [abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_posteriorMeanX_le hP hσ₂ (A + w))
      (gaussianPDF_nonneg _ _)
  have hf_le_const : ∀ w : ℝ, |f w| ≤ A * (Real.sqrt (2 * Real.pi * σ₂₁ ^ 2))⁻¹ := fun w ↦
    (hf_le_gauss w).trans (mul_le_mul_of_nonneg_left (gaussianPDF_le_inv_sqrt hσ₂₁ w) hA.le)
  let I_approx : ℝ → ℂ := fun ε ↦
    (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
      ∫ y : ℝ, Complex.exp (-((1 + ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) -
        Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y
  have h_fubini : ∀ ε ∈ Set.Ioi (0 : ℝ),
      I_approx ε = ((∫ u : ℝ, f (Real.sqrt ε * σ₂₁ * u + x₀) * gaussianPDF 1 u : ℝ) : ℂ) := by
    intro ε hε; have hε_pos : 0 < ε := hε; have hs_pos : 0 < Real.sqrt ε * σ₂₁ := by positivity
    have h_pt : ∀ y : ℝ,
        Complex.exp (-((1 + ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) -
            Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y =
          ∫ w : ℝ, (f w : ℂ) * Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) +
            Complex.I * ((w - x₀ : ℝ) : ℂ) * (y : ℂ) / (v : ℂ)) := fun y ↦ by
      have hsplit :
          Complex.exp (-((1 + ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) -
              Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y =
            Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) -
              Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) *
              (((Real.exp (-y ^ 2 / (2 * v)) : ℝ) : ℂ) * Φ y) := by
        rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have h_vert : ((Real.exp (-y ^ 2 / (2 * v)) : ℝ) : ℂ) * Φ y =
          ∫ w : ℝ, (f w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (y : ℂ) / (v : ℂ)) :=
        exp_mul_complexSmoothedPosteriorMean_vertical_eq hσ₁ hσ₁₂ y
      rw [hsplit, h_vert, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    dsimp only [I_approx]; simp_rw [h_pt]
    have hprod :
        Integrable (Function.uncurry fun y w : ℝ ↦
          (f w : ℂ) * Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) +
            Complex.I * ((w - x₀ : ℝ) : ℂ) * (y : ℂ) / (v : ℂ)))
          (volume.prod volume) := by
      have hcont_2d : Continuous (Function.uncurry fun y w : ℝ ↦
          (f w : ℂ) * Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) +
            Complex.I * ((w - x₀ : ℝ) : ℂ) * (y : ℂ) / (v : ℂ))) :=
        (Complex.continuous_ofReal.comp (hf_cont.comp continuous_snd)).mul
          (Continuous.cexp (by fun_prop))
      have hdom_y : Integrable (fun y : ℝ ↦ Real.exp (-(ε / (2 * v)) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      have hdom_w : Integrable (fun w : ℝ ↦ A * gaussianPDF σ₂₁ (w - 0)) volume :=
        (integrable_gaussianPDF_sub hσ₂₁ 0).const_mul A
      refine (hdom_y.mul_prod hdom_w).mono' hcont_2d.measurable.aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp, sub_zero]
      have hre : (-((ε : ℝ) : ℂ) * (p.1 : ℂ) ^ 2 / (2 * (v : ℂ)) +
          Complex.I * ((p.2 - x₀ : ℝ) : ℂ) * (p.1 : ℂ) / (v : ℂ)).re =
          -(ε / (2 * v)) * p.1 ^ 2 := by
        rw [Complex.add_re, re_div_two_mul_ofReal, re_div_ofReal, sq]
        simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hre, mul_comm]
      exact mul_le_mul_of_nonneg_left (hf_le_gauss p.2) (Real.exp_pos _).le
    rw [integral_integral_swap hprod, ← integral_const_mul]
    have h_inner :
        (fun w : ℝ ↦ (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, (f w : ℂ) * Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) +
            Complex.I * ((w - x₀ : ℝ) : ℂ) * (y : ℂ) / (v : ℂ))) =
        fun w : ℝ ↦ ((f w * gaussianPDF (Real.sqrt ε * σ₂₁) (w - x₀) : ℝ) : ℂ) := by
      ext w
      rw [integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ), mul_assoc,
        integral_cexp_neg_real_sq_add_imag_eq hv hε_pos w x₀, ← Complex.ofReal_mul]
    rw [h_inner, integral_complex_ofReal, integral_mul_gaussianPDF_scale_eq hs_pos f x₀]
  have h_tendsto_lhs :
      Tendsto I_approx (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
            Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y)) := by
    refine Tendsto.const_mul _ ?_
    have hdom_int := (integrable_fourierTransformPhi hv hΦ_cont hΦ_le (x₀ : ℂ)).norm
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ ‖Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
        Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y‖)
      (eventually_nhdsWithin_of_forall fun ε _ ↦
        (Continuous.mul (Continuous.cexp (by fun_prop)) hΦ_cont).measurable.aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ae_of_all _ fun y ↦ ?_)
      hdom_int (ae_of_all _ fun y ↦ ?_)
    · have hε_pos : 0 < ε := hε
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      rw [Complex.sub_re, Complex.sub_re, re_div_two_mul_ofReal, re_div_two_mul_ofReal,
        re_div_ofReal, sq]
      simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_div]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg y]) (by positivity)
    · have hcont_ε : Continuous (fun ε : ℝ ↦
          Complex.exp (-((1 + ε : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) -
            Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y) := by fun_prop
      have hlim := (hcont_ε.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h0 :
          Complex.exp (-((1 + (0 : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ 2 / (2 * (v : ℂ)) -
              Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y =
            Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
              Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y := by
        congr 2; push_cast; ring
      rwa [h0] at hlim
  have h_tendsto_rhs :
      Tendsto (fun ε : ℝ ↦ ((∫ u : ℝ, f (Real.sqrt ε * σ₂₁ * u + x₀) * gaussianPDF 1 u : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x₀ : ℂ)) := by
    have h_real :
        Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, f (Real.sqrt ε * σ₂₁ * u + x₀) * gaussianPDF 1 u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u : ℝ, f x₀ * gaussianPDF 1 u)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ ↦ A * (Real.sqrt (2 * Real.pi * σ₂₁ ^ 2))⁻¹ * gaussianPDF 1 u)
        (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
        (eventually_nhdsWithin_of_forall fun ε _ ↦ ae_of_all _ fun u ↦ ?_)
        (by simpa [sub_zero] using (integrable_gaussianPDF_sub zero_lt_one 0).const_mul _)
        (ae_of_all _ fun u ↦ ?_)
      · have hc : Continuous (fun u : ℝ ↦ f (Real.sqrt ε * σ₂₁ * u + x₀) * gaussianPDF 1 u) := by
          have hc2 : Continuous (fun u : ℝ ↦ gaussianPDF 1 u) := by
            simp_rw [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
          exact (hf_cont.comp (by fun_prop)).mul hc2
        exact hc.measurable.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right (hf_le_const _) (gaussianPDF_nonneg _ _)
      · have hcont_ε : Continuous
            (fun ε : ℝ ↦ f (Real.sqrt ε * σ₂₁ * u + x₀) * gaussianPDF 1 u) :=
          (hf_cont.comp (by fun_prop)).mul continuous_const
        have hlim := (hcont_ε.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have h0 : f (Real.sqrt 0 * σ₂₁ * u + x₀) * gaussianPDF 1 u = f x₀ * gaussianPDF 1 u := by
          simp
        rwa [h0] at hlim
    rw [integral_const_mul, integral_gaussianPDF_eq_one zero_lt_one, mul_one] at h_real
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h_real
  have h_tendsto_lhs' :
      Tendsto (fun ε : ℝ ↦ ((∫ u : ℝ, f (Real.sqrt ε * σ₂₁ * u + x₀) * gaussianPDF 1 u : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
            Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) * Φ y)) :=
    h_tendsto_lhs.congr' (eventually_nhdsWithin_of_forall h_fubini)
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h_tendsto_lhs' h_tendsto_rhs

/-- Uniqueness of the entire complex analytic continuation of $h$: any entire function
`h_ext : ℂ → ℂ` agreeing with `auxFunctionH P_X σ₁ σ₂` on $\mathbb{R}$ equals
`complexAuxFunctionH P_X σ₁ σ₂` identically on $\mathbb{C}$. -/
theorem eq_complexAuxFunctionH_of_differentiable_of_ofReal
    {P_X : Measure ℝ} {A σ₁ σ₂ : ℝ} (hP : IsAmplitudeConstrained P_X A)
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) {h_ext : ℂ → ℂ} (h_entire : Differentiable ℂ h_ext)
    (h_agree : ∀ y : ℝ, h_ext (y : ℂ) = (auxFunctionH P_X σ₁ σ₂ y : ℂ)) :
    h_ext = complexAuxFunctionH P_X σ₁ σ₂ := by
  have h_an1 : AnalyticOnNhd ℂ h_ext Set.univ := h_entire.differentiableOn.analyticOnNhd isOpen_univ
  have h_an2 : AnalyticOnNhd ℂ (complexAuxFunctionH P_X σ₁ σ₂) Set.univ :=
    analyticOnNhd_complexAuxFunctionH hP hσ₁ hσ₁₂
  have h_real : ∀ y : ℝ, h_ext (y : ℂ) = complexAuxFunctionH P_X σ₁ σ₂ (y : ℂ) := fun y ↦ by
    rw [h_agree y, complexAuxFunctionH_ofReal P_X hσ₁ hσ₁₂ y,
      auxFunctionH_eq_tweedie_form hP hσ₁ hσ₁₂ y]
  have h_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), h_ext z = complexAuxFunctionH P_X σ₁ σ₂ z := by
    have h_r : ∃ᶠ (x : ℝ) in 𝓝[≠] (0 : ℝ),
        h_ext (x : ℂ) = complexAuxFunctionH P_X σ₁ σ₂ (x : ℂ) := .of_forall h_real
    rw [frequently_iff_seq_forall] at h_r ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_r
    refine ⟨fun n ↦ (xs n : ℂ), ?_, fun n ↦ hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    have h1 : Tendsto (fun n ↦ (xs n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
    rw [Complex.ofReal_zero] at h1
    exact ⟨h1, by simpa using hx_tendsto.2⟩
  exact h_an1.eq_of_frequently_eq h_an2 h_freq

/-- **Counterexample to the Un-repaired Lemma 4 Modulus Upper Bound on the
Secrecy-Capacity-Achieving Antipodal Distribution**: for any $0 < \sigma_1 < \sigma_2$ and
$0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$, `binaryAntipodalMeasure A` achieves the
secrecy capacity $C_s(\sigma_1, \sigma_2, A)$, and there exist $B \ge A$ and
$z \in \mathcal{D}_B = \{z \in \mathbb{C} : |z| \le B\}$ such that
$$|\breve{h}(z)| > \frac{1}{\sqrt{2\pi\sigma_1^2}}
\exp\!\left(\frac{B^2}{2\sigma_1^2}\right) (a_1 B^2 + a_2 B + a_3).$$ -/
theorem not_lemma4_unrepaired_on_binaryAntipodalMeasure {σ₁ σ₂ A : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hA : 0 < A)
    (hA_le : A ≤ σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2)) :
    IsSecrecyCapacityAchieving (binaryAntipodalMeasure A) σ₁ σ₂ A ∧
      ∃ B ≥ A, ∃ z ∈ Metric.closedBall (0 : ℂ) B,
        (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (B ^ 2 / (2 * σ₁ ^ 2)) *
          (modulusUpperCoeffA1 σ₁ σ₂ * B ^ 2 + modulusUpperCoeffA2 σ₁ σ₂ * B +
            modulusUpperCoeffA3 σ₁ σ₂) <
          ‖complexAuxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ z‖ := by
  refine ⟨isSecrecyCapacityAchieving_binaryAntipodalMeasure hA hσ₁ hσ₁₂ hA_le, ?_⟩
  by_contra h_not; push Not at h_not
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  set v := σ₂ ^ 2 - σ₁ ^ 2
  have hv : 0 < v := sq_sub_sq_pos hσ₁ hσ₁₂
  set σ₂₁ := Real.sqrt v
  have hσ₂₁ : 0 < σ₂₁ := Real.sqrt_pos.mpr hv
  have hP : IsAmplitudeConstrained (binaryAntipodalMeasure A) A :=
    isAmplitudeConstrained_binaryAntipodalMeasure hA
  obtain ⟨M, _, hΦ_le⟩ := exists_poly_bound_on_vertical_of_unrepaired_lemma4 hσ₁ hσ₁₂ hA h_not
  set Φ : ℝ → ℂ := fun y ↦
    complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂ ((A : ℂ) + Complex.I * (y : ℂ))
  have hΦ_cont : Continuous Φ :=
    (hP.differentiable_complexSmoothedPosteriorMean hσ₁ hσ₁₂).continuous.comp (by fun_prop)
  set Ψ : ℂ → ℂ := fun w₀ ↦
    (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
      ∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
        Complex.I * w₀ * (y : ℂ) / (v : ℂ)) * Φ y
  have hΨ_diff : Differentiable ℂ Ψ := differentiable_fourierTransformPhi hv hΦ_cont hΦ_le
  let G₁ : ℂ → ℂ := fun w₀ ↦ Ψ w₀ * Complex.cosh ((A : ℂ) * ((A : ℂ) + w₀) / (σ₂ : ℂ) ^ 2)
  let G₂ : ℂ → ℂ := fun w₀ ↦
    (A : ℂ) * complexGaussianPDF σ₂₁ w₀ * Complex.sinh ((A : ℂ) * ((A : ℂ) + w₀) / (σ₂ : ℂ) ^ 2)
  have h_aff : Differentiable ℂ (fun w₀ : ℂ ↦ (A : ℂ) * ((A : ℂ) + w₀) / (σ₂ : ℂ) ^ 2) := by
    fun_prop
  have hG₁_an : AnalyticOnNhd ℂ G₁ Set.univ :=
    (hΨ_diff.mul h_aff.ccosh).differentiableOn.analyticOnNhd isOpen_univ
  have hG₂_an : AnalyticOnNhd ℂ G₂ Set.univ :=
    (((differentiable_const _).mul (differentiable_complexGaussianPDF σ₂₁)).mul
      h_aff.csinh).differentiableOn.analyticOnNhd isOpen_univ
  have hG_real : ∀ x₀ : ℝ, G₁ (x₀ : ℂ) = G₂ (x₀ : ℂ) := fun x₀ ↦ by
    dsimp only [G₁, G₂, Ψ, Φ]
    have hΨ_eval :
        (((2 * Real.pi * v)⁻¹ : ℝ) : ℂ) *
            (∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2 / (2 * (v : ℂ)) -
                Complex.I * (x₀ : ℂ) * (y : ℂ) / (v : ℂ)) *
              complexSmoothedPosteriorMean (binaryAntipodalMeasure A) σ₁ σ₂
                ((A : ℂ) + Complex.I * (y : ℂ))) =
          ((gaussianPDF σ₂₁ x₀ *
            posteriorMeanX (binaryAntipodalMeasure A) σ₂ (A + x₀) : ℝ) : ℂ) :=
      fourierTransformPhi_ofReal_eq hσ₁ hσ₁₂ hA hΦ_le x₀
    rw [hΨ_eval, posteriorMeanX_binaryAntipodalMeasure A hσ₂ (A + x₀),
      complexGaussianPDF_ofReal hσ₂₁ x₀]
    have h_arg : (A : ℂ) * ((A : ℂ) + (x₀ : ℂ)) / (σ₂ : ℂ) ^ 2 =
        ((A * (A + x₀) / σ₂ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h_arg, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    have hcosh_ne : Real.cosh (A * (A + x₀) / σ₂ ^ 2) ≠ 0 := (Real.cosh_pos _).ne'
    norm_cast
    rw [mul_assoc, div_mul_cancel₀ _ hcosh_ne]; ring
  have h_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G₁ z = G₂ z := by
    have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] (0 : ℝ), G₁ (x : ℂ) = G₂ (x : ℂ) := .of_forall hG_real
    rw [frequently_iff_seq_forall] at h_real ⊢; obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n ↦ (xs n : ℂ), ?_, fun n ↦ hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    have h1 : Tendsto (fun n ↦ (xs n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
    rw [Complex.ofReal_zero] at h1
    exact ⟨h1, by simpa using hx_tendsto.2⟩
  have hG_eq : G₁ = G₂ := hG₁_an.eq_of_frequently_eq hG₂_an h_freq
  set wstar : ℂ := -(A : ℂ) + Complex.I * ((Real.pi * σ₂ ^ 2 / (2 * A) : ℝ) : ℂ)
  have h_eval := congr_fun hG_eq wstar
  have h_arg_star : (A : ℂ) * ((A : ℂ) + wstar) / (σ₂ : ℂ) ^ 2 =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [wstar]
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hσ₂_ne : (σ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₂.ne'
    push_cast; field_simp [hA_ne, hσ₂_ne]; ring
  have hG₁_zero : G₁ wstar = 0 := by
    dsimp [G₁]
    rw [h_arg_star, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two,
      Complex.ofReal_zero, mul_zero]
  have hG₂_ne : G₂ wstar ≠ 0 := by
    dsimp [G₂]
    rw [h_arg_star, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two,
      Complex.ofReal_one, one_mul]
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have h2πv : 0 < 2 * Real.pi * σ₂₁ ^ 2 := by positivity
    have hpdf_ne : complexGaussianPDF σ₂₁ wstar ≠ 0 := by
      rw [complexGaussianPDF_def]
      exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2πv).ne'))
        (Complex.exp_ne_zero _)
    exact mul_ne_zero (mul_ne_zero hA_ne hpdf_ne) Complex.I_ne_zero
  exact hG₂_ne (h_eval.symm.trans hG₁_zero)

/-- **Arbitrary-Extension Counterexample to the Un-repaired Lemma 4 Bound**: for any
$0 < \sigma_1 < \sigma_2$, $0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$, and ANY
entire function `h_ext : ℂ → ℂ` agreeing with `auxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂` on
$\mathbb{R}$, `h_ext` violates the un-repaired Lemma 4 disk modulus upper bound on some disk
$\mathcal{D}_B$ ($B \ge A$). -/
theorem not_lemma4_unrepaired_for_any_entire_extension {σ₁ σ₂ A : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hA : 0 < A)
    (hA_le : A ≤ σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2))
    {h_ext : ℂ → ℂ} (h_entire : Differentiable ℂ h_ext)
    (h_agree : ∀ y : ℝ, h_ext (y : ℂ) = (auxFunctionH (binaryAntipodalMeasure A) σ₁ σ₂ y : ℂ)) :
    ∃ B ≥ A, ∃ z ∈ Metric.closedBall (0 : ℂ) B,
      (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (B ^ 2 / (2 * σ₁ ^ 2)) *
        (modulusUpperCoeffA1 σ₁ σ₂ * B ^ 2 + modulusUpperCoeffA2 σ₁ σ₂ * B +
          modulusUpperCoeffA3 σ₁ σ₂) < ‖h_ext z‖ := by
  have h_eq := eq_complexAuxFunctionH_of_differentiable_of_ofReal
    (isAmplitudeConstrained_binaryAntipodalMeasure hA) hσ₁ hσ₁₂ h_entire h_agree
  rw [h_eq]
  exact (not_lemma4_unrepaired_on_binaryAntipodalMeasure hσ₁ hσ₁₂ hA hA_le).2

end ModulusUpperBound

/-! ### 2. Lemma 5 — Modulus Lower Bound -/

section ModulusLowerBound

/-- Linear coefficient $c_1 = 1 - \frac{\sigma_1^2}{\sigma_2^2}$ in Lemma 5. -/
@[expose] noncomputable def modulusLowerCoeffC1 (σ₁ σ₂ : ℝ) : ℝ := 1 - σ₁ ^ 2 / σ₂ ^ 2

/-- Definitional unfolding of `modulusLowerCoeffC1`. -/
lemma modulusLowerCoeffC1_def (σ₁ σ₂ : ℝ) : modulusLowerCoeffC1 σ₁ σ₂ = 1 - σ₁ ^ 2 / σ₂ ^ 2 := rfl

/-- Constant coefficient $c_2 = 1 + \frac{\sigma_1^2}{\sigma_2^2}$ in Lemma 5. -/
@[expose] noncomputable def modulusLowerCoeffC2 (σ₁ σ₂ : ℝ) : ℝ := 1 + σ₁ ^ 2 / σ₂ ^ 2

/-- Definitional unfolding of `modulusLowerCoeffC2`. -/
lemma modulusLowerCoeffC2_def (σ₁ σ₂ : ℝ) : modulusLowerCoeffC2 σ₁ σ₂ = 1 + σ₁ ^ 2 / σ₂ ^ 2 := rfl

/-- Output density lower bound
$f_{Y_1}(B) \ge (2\pi\sigma_1^2)^{-1/2} \exp(-(B + A)^2 / (2\sigma_1^2))$ for an
amplitude-constrained input distribution $P_X$, $\sigma_1 > 0$, and $B \ge 0$. -/
theorem wiretapOutputPDF_ge_of_nonneg {P_X : Measure ℝ} {A B σ₁ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hB : 0 ≤ B) :
    (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-(B + A) ^ 2 / (2 * σ₁ ^ 2)) ≤
      wiretapOutputPDF P_X σ₁ B := by
  have := hP.1; have hA : 0 ≤ A := hP.nonneg
  set C := (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-(B + A) ^ 2 / (2 * σ₁ ^ 2))
  have hint_g : Integrable (fun x : ℝ ↦ gaussianPDF σ₁ (B - x)) P_X :=
    (ProbabilityTheory.integrable_gaussianPDFReal_left P_X (sq_pos_of_pos hσ₁) B).congr
      (ae_of_all _ fun x ↦ gaussianPDFReal_eq_gaussianPDF_sub x σ₁ B)
  rw [wiretapOutputPDF_eq_integral]
  refine (le_of_eq (b := ∫ _ : ℝ, C ∂P_X) ?_).trans
    (integral_mono_ae (integrable_const C) hint_g (hP.ae_mem_Icc.mono fun x hx ↦ ?_))
  · rw [integral_const, probReal_univ, one_smul]
  · dsimp only [C]; rw [gaussianPDF_of_pos hσ₁ (B - x)]
    have hsq : (B - x) ^ 2 ≤ (B + A) ^ 2 := by nlinarith [hx.1, hx.2]
    gcongr

/-- Nonnegativity $0 \le c_1 B - c_2 A$ under the radius threshold
$B \ge A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$ for $0 < \sigma_1 < \sigma_2$. -/
lemma modulusLowerLinear_nonneg {A B σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hB : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) ≤ B) :
    0 ≤ modulusLowerCoeffC1 σ₁ σ₂ * B - modulusLowerCoeffC2 σ₁ σ₂ * A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  rw [modulusLowerCoeffC1_def, modulusLowerCoeffC2_def]
  have hc1 : 0 < 1 - σ₁ ^ 2 / σ₂ ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hσ₂)]
    exact sq_lt_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos hσ₂])
  have hmul := mul_le_mul_of_nonneg_left hB hc1.le
  have hid :
      (1 - σ₁ ^ 2 / σ₂ ^ 2) * (A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2))) =
        (1 + σ₁ ^ 2 / σ₂ ^ 2) * A := by
    field_simp [hσ₂.ne', hdiff.ne']
  linarith

/-- Strict positivity $0 < c_1 B - c_2 A$ under the strict radius threshold
$B > A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$ for $0 < \sigma_1 < \sigma_2$. -/
lemma modulusLowerLinear_pos {A B σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hB : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) < B) :
    0 < modulusLowerCoeffC1 σ₁ σ₂ * B - modulusLowerCoeffC2 σ₁ σ₂ * A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  rw [modulusLowerCoeffC1_def, modulusLowerCoeffC2_def]
  have hc1 : 0 < 1 - σ₁ ^ 2 / σ₂ ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hσ₂)]
    exact sq_lt_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos hσ₂])
  have hmul := mul_lt_mul_of_pos_left hB hc1
  have hid :
      (1 - σ₁ ^ 2 / σ₂ ^ 2) * (A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2))) =
        (1 + σ₁ ^ 2 / σ₂ ^ 2) * A := by
    field_simp [hσ₂.ne', hdiff.ne']
  linarith

/-- Lower bound on $|\breve{h}(B)|$ at the real boundary point $z = B$ for
$B \ge A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$. -/
theorem norm_complexAuxFunctionH_ofReal_ge {P_X : Measure ℝ} {A B σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hB : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) ≤ B) :
    (modulusLowerCoeffC1 σ₁ σ₂ * B - modulusLowerCoeffC2 σ₁ σ₂ * A) *
        ((Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-(B + A) ^ 2 / (2 * σ₁ ^ 2))) ≤
      ‖complexAuxFunctionH P_X σ₁ σ₂ (B : ℂ)‖ := by
  have := hP.1; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hA : 0 ≤ A := hP.nonneg
  have hB_nn : 0 ≤ B := (by positivity : 0 ≤ A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2))).trans hB
  set ν := gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  have h_pm_int : Integrable (fun n : ℝ ↦ posteriorMeanX P_X σ₂ (B + n)) ν := by
    have hcont : Continuous (fun n : ℝ ↦ posteriorMeanX P_X σ₂ (B + n)) :=
      (continuous_posteriorMeanX P_X hσ₂).comp (continuous_const.add continuous_id)
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable A (ae_of_all _ fun n ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_posteriorMeanX_le hP hσ₂ (B + n)
  have h_exp_ge : -A ≤ ∫ n : ℝ, posteriorMeanX P_X σ₂ (B + n) ∂ν := by
    have h1 := integral_mono (integrable_const (-A)) h_pm_int fun n ↦
      neg_le_of_abs_le (abs_posteriorMeanX_le hP hσ₂ (B + n))
    rwa [integral_const, probReal_univ, one_smul] at h1
  have h_w1_le : ∫ x : ℝ, x * gaussianPDF σ₁ (B - x) ∂P_X ≤ A * wiretapOutputPDF P_X σ₁ B :=
    (le_abs_self _).trans (hP.abs_integral_mul_gaussianPDF_sub_le hσ₁ B)
  have hfy_pos : 0 < wiretapOutputPDF P_X σ₁ B := wiretapOutputPDF_pos P_X hσ₁ B
  have h_lin_nn := modulusLowerLinear_nonneg hσ₁ hσ₁₂ hB
  rw [complexAuxFunctionH_ofReal P_X hσ₁ hσ₁₂ B, Complex.norm_real, Real.norm_eq_abs]
  change _ ≤
    |(σ₁ ^ 2 / σ₂ ^ 2) * wiretapOutputPDF P_X σ₁ B * (∫ n : ℝ, posteriorMeanX P_X σ₂ (B + n) ∂ν) +
      (1 - σ₁ ^ 2 / σ₂ ^ 2) * B * wiretapOutputPDF P_X σ₁ B -
      ∫ x : ℝ, x * gaussianPDF σ₁ (B - x) ∂P_X|
  have h_real_ge :
      (modulusLowerCoeffC1 σ₁ σ₂ * B - modulusLowerCoeffC2 σ₁ σ₂ * A) *
          wiretapOutputPDF P_X σ₁ B ≤
        (σ₁ ^ 2 / σ₂ ^ 2) * wiretapOutputPDF P_X σ₁ B *
            (∫ n : ℝ, posteriorMeanX P_X σ₂ (B + n) ∂ν) +
          (1 - σ₁ ^ 2 / σ₂ ^ 2) * B * wiretapOutputPDF P_X σ₁ B -
          ∫ x : ℝ, x * gaussianPDF σ₁ (B - x) ∂P_X := by
    rw [modulusLowerCoeffC1_def, modulusLowerCoeffC2_def]
    have h_t1 :
        -(σ₁ ^ 2 / σ₂ ^ 2) * A * wiretapOutputPDF P_X σ₁ B ≤
          (σ₁ ^ 2 / σ₂ ^ 2) * wiretapOutputPDF P_X σ₁ B *
            (∫ n : ℝ, posteriorMeanX P_X σ₂ (B + n) ∂ν) := by
      have := mul_le_mul_of_nonneg_left h_exp_ge
        (mul_nonneg (by positivity : 0 ≤ σ₁ ^ 2 / σ₂ ^ 2) hfy_pos.le)
      linarith
    linarith
  exact (mul_le_mul_of_nonneg_left (wiretapOutputPDF_ge_of_nonneg hP hσ₁ hB_nn) h_lin_nn).trans
    (h_real_ge.trans (le_abs_self _))

/-- **Lemma 5 (Disk Modulus Lower Bound)**: for any amplitude-constrained input distribution $P_X$
($|X| \le A$), $0 < \sigma_1 < \sigma_2$, and
$B \ge A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$,
$$\sup_{|z| \le B} |\breve{h}(z)| \ge
(c_1 B - c_2 A) \frac{\exp(-(B + A)^2 / (2\sigma_1^2))}{\sqrt{2\pi\sigma_1^2}}.$$ -/
theorem lemma5_modulus_lower_bound {P_X : Measure ℝ} {A B σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hB : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) ≤ B) :
    (modulusLowerCoeffC1 σ₁ σ₂ * B - modulusLowerCoeffC2 σ₁ σ₂ * A) *
        ((Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-(B + A) ^ 2 / (2 * σ₁ ^ 2))) ≤
      sSup ((fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖) '' Metric.closedBall (0 : ℂ) B) := by
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hA : 0 ≤ A := hP.nonneg
  have hB_nn : 0 ≤ B := (by positivity : 0 ≤ A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2))).trans hB
  have hB_mem : (B : ℂ) ∈ Metric.closedBall (0 : ℂ) B := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hB_nn]
  have hcont : ContinuousOn (fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖)
      (Metric.closedBall (0 : ℂ) B) :=
    (differentiable_complexAuxFunctionH hP hσ₁ hσ₁₂).continuous.norm.continuousOn
  have hbdd : BddAbove
      ((fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖) '' Metric.closedBall (0 : ℂ) B) :=
    ((isCompact_closedBall (0 : ℂ) B).image_of_continuousOn hcont).bddAbove
  exact (norm_complexAuxFunctionH_ofReal_ge hP hσ₁ hσ₁₂ hB).trans
    (le_csSup hbdd ⟨(B : ℂ), hB_mem, rfl⟩)

/-- Strict positivity of the Lemma 5 lower bound whenever
$B > A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$. -/
theorem lemma5_modulus_lower_bound_pos {A B σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hB : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) < B) :
    0 < (modulusLowerCoeffC1 σ₁ σ₂ * B - modulusLowerCoeffC2 σ₁ σ₂ * A) *
      ((Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-(B + A) ^ 2 / (2 * σ₁ ^ 2))) :=
  mul_pos (modulusLowerLinear_pos hσ₁ hσ₁₂ hB) (by positivity)

/-- For $B > A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$, the complex extension
$\breve{h}$ does not vanish identically on the closed disk $\mathcal{D}_B$. -/
theorem exists_complexAuxFunctionH_ne_zero_on_closedBall {P_X : Measure ℝ} {A B σ₁ σ₂ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hB : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) < B) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) B, complexAuxFunctionH P_X σ₁ σ₂ z ≠ 0 := by
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hA : 0 ≤ A := hP.nonneg
  have hB_nn : 0 ≤ B :=
    (by positivity : 0 ≤ A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2))).trans hB.le
  refine ⟨(B : ℂ), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hB_nn]
  · refine norm_ne_zero_iff.mp ((lemma5_modulus_lower_bound_pos hσ₁ hσ₁₂ hB).trans_le
      (norm_complexAuxFunctionH_ofReal_ge hP hσ₁ hσ₁₂ hB.le)).ne'

/-- At the boundary equality
$B = A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$ of `\label{eq:Condition_on_B}`,
the Lemma 5 lower bound equals $0$. -/
theorem lemma5_lower_bound_eq_zero_at_threshold {A B σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hB : B = A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2))) :
    (modulusLowerCoeffC1 σ₁ σ₂ * B - modulusLowerCoeffC2 σ₁ σ₂ * A) *
      ((Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-(B + A) ^ 2 / (2 * σ₁ ^ 2))) = 0 := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : σ₂ ^ 2 - σ₁ ^ 2 ≠ 0 := (sq_sub_sq_pos hσ₁ hσ₁₂).ne'
  rw [hB, modulusLowerCoeffC1_def, modulusLowerCoeffC2_def]
  field_simp [hσ₂.ne', hdiff]; ring

end ModulusLowerBound

end Papers.arxiv_2109_01566
