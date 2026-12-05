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

public import Papers.arxiv_2109_01566.ZeroConcentration

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Tweedie's Formula, Stein Integration by Parts, Auxiliary Function $h$, and Support Bounds

This module formalizes Tweedie's posterior-mean score formula, the Gaussian integration-by-parts
(Stein) identity, the auxiliary function $h(y) = \sigma_1^2 f_{Y_1}(y) g'(y)$, and the implicit
support-size upper bounds via Karlin's Oscillation Theorem and Rolle's inequality from Section III-A
(lines 420–435) and Section III-B (Unlabelled Lemma, lines 451–492) of Barletta and Dytso,
*Scalar Gaussian Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
Distribution* (`arXiv:2109.01566v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_01566.posteriorMeanX`,
  `Papers.arxiv_2109_01566.posteriorMeanX_eq_tiltedPosteriorMean`,
  `Papers.arxiv_2109_01566.posteriorMeanX_eq_add_sq_mul_deriv_log`,
  `Papers.arxiv_2109_01566.deriv_log_wiretapOutputPDF_eq`,
  `Papers.arxiv_2109_01566.continuous_posteriorMeanX`,
  `Papers.arxiv_2109_01566.abs_posteriorMeanX_le`,
  `Papers.arxiv_2109_01566.IsAmplitudeConstrained.abs_integral_mul_gaussianPDF_sub_le`:
  conditional expectation $\mathbb{E}[X | Y = y]$, Tweedie's formula, tilted posterior bridge,
  and amplitude bounds.
- `Papers.arxiv_2109_01566.hasDerivAt_auxFunctionG`,
  `Papers.arxiv_2109_01566.deriv_auxFunctionG_eq_tweedie`,
  `Papers.arxiv_2109_01566.integral_deriv_log_wiretapOutputPDF_eq_stein`,
  `Papers.arxiv_2109_01566.auxFunctionH`,
  `Papers.arxiv_2109_01566.auxFunctionH_div_eq_tweedie`,
  `Papers.arxiv_2109_01566.auxFunctionH_div_eq_stein`,
  `Papers.arxiv_2109_01566.auxFunctionH_eq_tweedie_form`,
  `Papers.arxiv_2109_01566.auxFunctionH_eq_stein_form`: derivative of $g$, Gaussian Stein
  identity, and Tweedie/Stein representations of $h(y) = \sigma_1^2 f_{Y_1}(y) g'(y)$.
- `Papers.arxiv_2109_01566.kktFunctionXi_sub_secrecyCapacity_eq_integral`,
  `Papers.arxiv_2109_01566.zeroCountOn_kktFunctionXi_le`,
  `Papers.arxiv_2109_01566.zeroCountOn_auxFunctionH_eq`,
  `Papers.arxiv_2109_01566.support_encard_le_zeroCountOn_auxFunctionG_add_kktThresholdKappa1`,
  `Papers.arxiv_2109_01566.zeroCountOn_auxFunctionG_le_auxFunctionH_add_one`,
  `Papers.arxiv_2109_01566.support_encard_le_zeroCountOn_auxFunctionH_add_one`:
  implicit support-size upper bounds $|\mathsf{supp}(P_{X^\star})| \le \mathrm{N}([-R, R], g +
  \kappa_1) \le \mathrm{N}([-R, R], h) + 1$ on canonical `Real.zeroCountOn`.

## Source correspondence

- `arxiv.tex`, Section III-A (lines 420–435) and Section III-B,
  Unlabelled Lemma (lines 451–492): `posteriorMeanX`, `posteriorMeanX_eq_add_sq_mul_deriv_log`
  (eq. (57), line 478), `deriv_auxFunctionG_eq_tweedie` (eq. `\label{eq:der1}`),
  `integral_deriv_log_wiretapOutputPDF_eq_stein` (eqs. (58)–(61), lines 482–487),
  `auxFunctionH` (eq. `\label{eq:productfy2}`),
  `auxFunctionH_div_eq_tweedie` (eq. `\label{eq:First_representation_h}`),
  `auxFunctionH_div_eq_stein` (line 460),
  `support_encard_le_zeroCountOn_auxFunctionG_add_kktThresholdKappa1`
  (eqs. `\label{eq:Implicit_Upper_BOund}`, `\label{eq:Zeros_Inclusion_Bound}`–
  `\label{eq:Lemmaboundedsupport}`),
  `support_encard_le_zeroCountOn_auxFunctionH_add_one` (eq. `\label{eq:productfy1}`).

## Formalization Notes

None in the scope of this module.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology BigOperators

namespace Papers.arxiv_2109_01566

/-! ### 1. Tweedie's Formula and Posterior-Mean Bounds -/

section TweedieAndStein

/-- Conditional expectation (posterior mean) $\mathbb{E}[X | Y_\sigma = y] = \frac{\int x
\phi_\sigma(y - x)\,\mathrm{d}P_X(x)}{f_{Y_\sigma}(y)}$ under additive Gaussian noise of standard
deviation $\sigma$. -/
@[expose] noncomputable def posteriorMeanX (P_X : Measure ℝ) (σ y : ℝ) : ℝ :=
  (∫ x, x * gaussianPDF σ (y - x) ∂P_X) / wiretapOutputPDF P_X σ y

/-- Definitional unfolding of `posteriorMeanX`. -/
lemma posteriorMeanX_def (P_X : Measure ℝ) (σ y : ℝ) :
    posteriorMeanX P_X σ y =
      (∫ x, x * gaussianPDF σ (y - x) ∂P_X) / wiretapOutputPDF P_X σ y := rfl

/-- For any probability measure $P_X$, $\sigma > 0$, and $y \in \mathbb{R}$, $x \mapsto x
\phi_\sigma(y - x)$ is $P_X$-integrable. -/
theorem integrable_mul_gaussianPDF_sub (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Integrable (fun x ↦ x * gaussianPDF σ (y - x)) P_X := by
  have h1 := (ProbabilityTheory.integrable_score_mul_gaussianPDFReal P_X (sq_pos_of_pos hσ) y)
    |>.const_mul (σ ^ 2)
  have h2 := (ProbabilityTheory.integrable_gaussianPDFReal_left P_X (sq_pos_of_pos hσ) y)
    |>.const_mul y
  refine (h1.add h2).congr (ae_of_all P_X fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [gaussianPDFReal_eq_gaussianPDF_sub]; field_simp [hσ.ne']; ring

/-- For an amplitude-constrained input distribution $P_X$ and $\sigma > 0$, $x \mapsto x
\phi_\sigma(u - x)$ is $P_X$-integrable. -/
lemma IsAmplitudeConstrained.integrable_mul_gaussianPDF_sub {P_X : Measure ℝ} {A σ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) (u : ℝ) :
    Integrable (fun x : ℝ ↦ x * gaussianPDF σ (u - x)) P_X := by
  have := hP.1
  exact Papers.arxiv_2109_01566.integrable_mul_gaussianPDF_sub P_X hσ u

/-- For an amplitude-constrained input distribution $P_X$ and $\sigma > 0$,
$|\int x \phi_\sigma(u - x)\,\mathrm{d}P_X(x)| \le A f_Y(u)$. -/
theorem IsAmplitudeConstrained.abs_integral_mul_gaussianPDF_sub_le {P_X : Measure ℝ} {A σ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) (u : ℝ) :
    |∫ x : ℝ, x * gaussianPDF σ (u - x) ∂P_X| ≤ A * wiretapOutputPDF P_X σ u := by
  have := hP.1
  have hint_g : Integrable (fun x : ℝ ↦ gaussianPDF σ (u - x)) P_X :=
    (ProbabilityTheory.integrable_gaussianPDFReal_left P_X (sq_pos_of_pos hσ) u).congr
      (ae_of_all _ fun x ↦ gaussianPDFReal_eq_gaussianPDF_sub x σ u)
  rw [← Real.norm_eq_abs, wiretapOutputPDF_eq_integral, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hP.integrable_mul_gaussianPDF_sub hσ u).norm (hint_g.const_mul A)
    (hP.ae_abs_le.mono fun x hx ↦ ?_))
  dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right hx (gaussianPDF_nonneg _ _)

/-- Identification `posteriorMeanX P_X σ y = tiltedPosteriorMean P_X (σ ^ 2)⁻¹ (y / σ ^ 2)`
for $\sigma > 0$. -/
theorem posteriorMeanX_eq_tiltedPosteriorMean (P_X : Measure ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    posteriorMeanX P_X σ y =
      ProbabilityTheory.tiltedPosteriorMean P_X (σ ^ 2)⁻¹ (y / σ ^ 2) := by
  have hτ : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal y :=
    ProbabilityTheory.gaussianPDFReal_pos 0 (σ ^ 2).toNNReal y (Real.toNNReal_pos.mpr hτ).ne'
  have hnum : ∫ x, x * gaussianPDF σ (y - x) ∂P_X =
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal y *
        ∫ x, x * Real.exp ((y / σ ^ 2) * x - (σ ^ 2)⁻¹ * x ^ 2 / 2) ∂P_X := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all P_X fun x ↦ by
      dsimp only
      rw [← gaussianPDFReal_eq_gaussianPDF_sub, ProbabilityTheory.gaussianPDFReal_def,
        ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal _ hτ.le]
      simp only [sub_zero]
      have hexp : Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) =
          Real.exp (-y ^ 2 / (2 * σ ^ 2)) *
            Real.exp ((y / σ ^ 2) * x - (σ ^ 2)⁻¹ * x ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1; field_simp [hτ.ne']; ring
      rw [hexp]; ring)
  have hden : wiretapOutputPDF P_X σ y =
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal y *
        ProbabilityTheory.tiltedPartitionZ P_X (σ ^ 2)⁻¹ (y / σ ^ 2) :=
    ProbabilityTheory.gaussianSmoothedPDF_eq_mul_tiltedPartitionZ P_X hτ y
  rw [posteriorMeanX_def, hnum, hden, ProbabilityTheory.tiltedPosteriorMean_def,
    mul_div_mul_left _ _ hφ_pos.ne']

/-- `HasDerivAt` form of Tweedie's logarithmic derivative identity $\frac{\mathrm{d}}{\mathrm{d}y}
\log f_Y(y) = \frac{\mathbb{E}[X | Y = y] - y}{\sigma^2}$. -/
theorem hasDerivAt_log_wiretapOutputPDF (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    HasDerivAt (fun u ↦ Real.log (wiretapOutputPDF P_X σ u))
      ((posteriorMeanX P_X σ y - y) / σ ^ 2) y := by
  have hf_pos : 0 < wiretapOutputPDF P_X σ y := wiretapOutputPDF_pos P_X hσ y
  have hfun : wiretapOutputPDF P_X σ = ProbabilityTheory.gaussianSmoothedPDF P_X (σ ^ 2) :=
    funext (wiretapOutputPDF_def P_X σ)
  have hd : HasDerivAt (wiretapOutputPDF P_X σ) (deriv (wiretapOutputPDF P_X σ) y) y :=
    (ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF P_X (sq_pos_of_pos hσ) y).congr_deriv
      (ProbabilityTheory.deriv_gaussianSmoothedPDF P_X (sq_pos_of_pos hσ) y).symm
  refine (hd.log hf_pos.ne').congr_deriv ?_
  rw [hfun,
    ProbabilityTheory.deriv_gaussianSmoothedPDF_div_eq P_X (sq_pos_of_pos hσ) y,
    posteriorMeanX_eq_tiltedPosteriorMean P_X hσ y]

/-- Tweedie's score formula: $\frac{\mathrm{d}}{\mathrm{d}y}\log f_Y(y) = \frac{\mathbb{E}[X | Y =
y] - y}{\sigma^2}$. -/
theorem deriv_log_wiretapOutputPDF_eq (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ u)) y =
      (posteriorMeanX P_X σ y - y) / σ ^ 2 :=
  (hasDerivAt_log_wiretapOutputPDF P_X hσ y).deriv

/-- **Tweedie's formula** for the posterior mean: $\mathbb{E}[X | Y = y] = y + \sigma^2
\frac{\mathrm{d}}{\mathrm{d}y}\log f_Y(y)$. -/
theorem posteriorMeanX_eq_add_sq_mul_deriv_log (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    posteriorMeanX P_X σ y =
      y + σ ^ 2 * deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ u)) y := by
  rw [deriv_log_wiretapOutputPDF_eq P_X hσ y]; field_simp [hσ.ne']; ring

/-- Continuity of $y \mapsto \mathrm{posteriorMeanX}\ P_X\ \sigma\ y$ for $\sigma > 0$. -/
theorem continuous_posteriorMeanX (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) : Continuous (posteriorMeanX P_X σ) := by
  have hfun : wiretapOutputPDF P_X σ = ProbabilityTheory.gaussianSmoothedPDF P_X (σ ^ 2) :=
    funext (wiretapOutputPDF_def P_X σ)
  have h_eq : posteriorMeanX P_X σ = fun y ↦
      y + σ ^ 2 * (deriv (wiretapOutputPDF P_X σ) y / wiretapOutputPDF P_X σ y) := by
    ext y
    rw [posteriorMeanX_eq_tiltedPosteriorMean P_X hσ y, hfun,
      ProbabilityTheory.deriv_gaussianSmoothedPDF_div_eq P_X (sq_pos_of_pos hσ) y]
    field_simp [hσ.ne']; ring
  rw [h_eq]
  have hd_cont : Continuous (deriv (wiretapOutputPDF P_X σ)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (ProbabilityTheory.hasDerivAt_deriv_gaussianSmoothedPDF
        P_X (sq_pos_of_pos hσ) y).continuousAt
  exact continuous_id.add (continuous_const.mul
    (hd_cont.div (continuous_wiretapOutputPDF P_X hσ) fun y ↦
      (wiretapOutputPDF_pos P_X hσ y).ne'))

/-- Amplitude bound $|\mathbb{E}[X | Y = y]| \le A$ on the posterior mean when $P_X$ is
amplitude-constrained by $A$ and $\sigma > 0$. -/
theorem abs_posteriorMeanX_le {P_X : Measure ℝ} {σ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) (y : ℝ) :
    |posteriorMeanX P_X σ y| ≤ A := by
  have := hP.1
  have hf_pos : 0 < wiretapOutputPDF P_X σ y := wiretapOutputPDF_pos P_X hσ y
  rw [posteriorMeanX_def, abs_div, abs_of_pos hf_pos, div_le_iff₀ hf_pos]
  exact hP.abs_integral_mul_gaussianPDF_sub_le hσ y

/-- Under an amplitude-constrained input distribution $P_X$ and $\sigma_2 > 0$, the shifted
posterior mean $n \mapsto \mathbb{E}[X | Y_2 = y + n]$ is integrable under any Gaussian measure
$\mathcal{N}(0, v)$. -/
lemma integrable_posteriorMeanX_add_gaussianReal {P_X : Measure ℝ} {σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₂ : 0 < σ₂) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun n ↦ posteriorMeanX P_X σ₂ (y + n)) (ProbabilityTheory.gaussianReal 0 v) := by
  have := hP.1
  exact Integrable.of_bound
    ((continuous_posteriorMeanX P_X hσ₂).comp
      (continuous_const.add continuous_id)).measurable.aestronglyMeasurable A
    (ae_of_all _ fun n ↦ (Real.norm_eq_abs _).trans_le (abs_posteriorMeanX_le hP hσ₂ (y + n)))

/-- Under an amplitude-constrained input distribution $P_X$ and $\sigma_2 > 0$, the shifted score
$n \mapsto \frac{\mathrm{d}}{\mathrm{d}y}\log f_{Y_2}(y + n)$ is integrable under
$\mathcal{N}(0, v)$. -/
lemma integrable_deriv_log_wiretapOutputPDF_add_gaussianReal {P_X : Measure ℝ} {σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₂ : 0 < σ₂) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun n ↦ deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ₂ u)) (y + n))
      (ProbabilityTheory.gaussianReal 0 v) := by
  have := hP.1
  simp_rw [deriv_log_wiretapOutputPDF_eq P_X hσ₂]
  have hn : Integrable (fun n : ℝ ↦ y + n) (ProbabilityTheory.gaussianReal 0 v) :=
    (integrable_const y).add ((memLp_id_gaussianReal 1).integrable le_rfl)
  exact ((integrable_posteriorMeanX_add_gaussianReal hP hσ₂ v y).sub hn).div_const (σ₂ ^ 2)

end TweedieAndStein

/-! ### 2. Derivative of $g$, Stein Identity, and Auxiliary Function $h$ -/

section AuxFunctionH

/-- Differentiation under the expectation for $y \mapsto \mathbb{E}[\log f_{Y_2}(y + N)]$. -/
private lemma hasDerivAt_integral_log_wiretapOutputPDF {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    HasDerivAt
      (fun u ↦ ∫ n, Real.log (wiretapOutputPDF P_X σ₂ (u + n))
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal))
      (∫ n, deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ₂ u)) (y + n)
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) y := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  set v := (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  set ν := ProbabilityTheory.gaussianReal 0 v
  set F : ℝ → ℝ → ℝ := fun u n ↦ Real.log (wiretapOutputPDF P_X σ₂ (u + n))
  set F' : ℝ → ℝ → ℝ := fun u n ↦ deriv (fun w ↦ Real.log (wiretapOutputPDF P_X σ₂ w)) (u + n)
  set bound : ℝ → ℝ := fun n ↦ (A + |y| + 1 + |n|) / σ₂ ^ 2
  have hF_int : ∀ u : ℝ, Integrable (F u) ν :=
    fun u ↦ integrable_log_wiretapOutputPDF_add_gaussianReal P_X hX hσ₂ v u
  have hbound_int : Integrable bound ν :=
    ((integrable_const (A + |y| + 1)).add
      ((memLp_id_gaussianReal 1).integrable le_rfl).abs).div_const (σ₂ ^ 2)
  have hF'_meas : AEStronglyMeasurable (F' y) ν :=
    (integrable_deriv_log_wiretapOutputPDF_add_gaussianReal hP hσ₂ v y).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (Metric.closedBall_mem_nhds y zero_lt_one)
    (Eventually.of_forall fun u ↦ (hF_int u).aestronglyMeasurable)
    (hF_int y) hF'_meas
    (ae_of_all ν fun n u hu ↦ ?_) hbound_int
    (ae_of_all ν fun n u _ ↦ ?_)).2
  · rw [Metric.mem_closedBall, Real.dist_eq] at hu
    have hu_abs : |u| ≤ |y| + 1 := by linarith [abs_sub_abs_le_abs_sub u y]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, deriv_log_wiretapOutputPDF_eq P_X hσ₂ (u + n),
      abs_div, abs_of_pos (sq_pos_of_pos hσ₂)]
    refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hσ₂).le
    have hpm := abs_posteriorMeanX_le hP hσ₂ (u + n)
    have htri1 := abs_sub (posteriorMeanX P_X σ₂ (u + n)) (u + n)
    have htri2 := abs_add_le u n
    linarith
  · dsimp only [F, F']
    have h1 := (hasDerivAt_id u).add_const n
    have h2 := ((hasDerivAt_log_wiretapOutputPDF P_X hσ₂ (u + n)).congr_deriv
      (deriv_log_wiretapOutputPDF_eq P_X hσ₂ (u + n)).symm).comp u h1
    exact h2.congr_deriv (mul_one _)

/-- `HasDerivAt` for `auxFunctionG` in Tweedie posterior-mean form. -/
theorem hasDerivAt_auxFunctionG {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    HasDerivAt (auxFunctionG P_X σ₁ σ₂)
      (((∫ n, posteriorMeanX P_X σ₂ (y + n)
          ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) - y) / σ₂ ^ 2 -
        (posteriorMeanX P_X σ₁ y - y) / σ₁ ^ 2) y := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  set ν := ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  have hd1 := hasDerivAt_integral_log_wiretapOutputPDF hP hσ₁ hσ₁₂ y
  have hd2 := hasDerivAt_log_wiretapOutputPDF P_X hσ₁ y
  have h_eq : auxFunctionG P_X σ₁ σ₂ = fun u ↦
      (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (u + n)) ∂ν) -
        Real.log (wiretapOutputPDF P_X σ₁ u) :=
    funext (auxFunctionG_eq_integral_sub_log P_X hX hσ₁ hσ₂)
  rw [h_eq]; refine (hd1.sub hd2).congr_deriv ?_; congr 1
  simp_rw [deriv_log_wiretapOutputPDF_eq P_X hσ₂]
  have hpm_int := integrable_posteriorMeanX_add_gaussianReal hP hσ₂ (σ₂ ^ 2 - σ₁ ^ 2).toNNReal y
  have hn_int : Integrable (fun n : ℝ ↦ n) ν := (memLp_id_gaussianReal 1).integrable le_rfl
  have hyn_int : Integrable (fun n : ℝ ↦ y + n) ν := (integrable_const y).add hn_int
  rw [integral_div, integral_sub hpm_int hyn_int,
    integral_add (integrable_const y) hn_int, integral_const, probReal_univ, one_smul,
    show ∫ n : ℝ, n ∂ν = 0 by simp [ν], add_zero]

/-- Differentiability of `auxFunctionG P_X σ₁ σ₂` on $\mathbb{R}$. -/
theorem differentiable_auxFunctionG {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Differentiable ℝ (auxFunctionG P_X σ₁ σ₂) :=
  fun y ↦ (hasDerivAt_auxFunctionG hP hσ₁ hσ₁₂ y).differentiableAt

/-- Continuity of `auxFunctionG P_X σ₁ σ₂` on $\mathbb{R}$. -/
theorem continuous_auxFunctionG {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Continuous (auxFunctionG P_X σ₁ σ₂) :=
  (differentiable_auxFunctionG hP hσ₁ hσ₁₂).continuous

/-- Score-expectation formula for `deriv (auxFunctionG P_X σ₁ σ₂) y`:
$g'(y) = \mathbb{E}\left[\frac{\mathrm{d}}{\mathrm{d}y}\log f_{Y_2}(y + N)\right] -
\frac{\mathrm{d}}{\mathrm{d}y}\log f_{Y_1}(y)$. -/
theorem deriv_auxFunctionG_eq_expectation_sub {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    deriv (auxFunctionG P_X σ₁ σ₂) y =
      (∫ n, deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ₂ u)) (y + n)
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) -
      deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ₁ u)) y := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have h_eq : auxFunctionG P_X σ₁ σ₂ = fun u ↦
      (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (u + n))
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) -
        Real.log (wiretapOutputPDF P_X σ₁ u) :=
    funext (auxFunctionG_eq_integral_sub_log P_X hX hσ₁ hσ₂)
  rw [h_eq]
  exact ((hasDerivAt_integral_log_wiretapOutputPDF hP hσ₁ hσ₁₂ y).sub
    ((hasDerivAt_log_wiretapOutputPDF P_X hσ₁ y).congr_deriv
      (deriv_log_wiretapOutputPDF_eq P_X hσ₁ y).symm)).deriv

/-- Tweedie posterior-mean formula for `deriv (auxFunctionG P_X σ₁ σ₂) y`:
$g'(y) = \frac{\mathbb{E}_N[\mathbb{E}[X | Y_2 = y + N]] - y}{\sigma_2^2} -
\frac{\mathbb{E}[X | Y_1 = y] - y}{\sigma_1^2}$. -/
theorem deriv_auxFunctionG_eq_tweedie {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    deriv (auxFunctionG P_X σ₁ σ₂) y =
      (((∫ n, posteriorMeanX P_X σ₂ (y + n)
          ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) - y) / σ₂ ^ 2) -
        (posteriorMeanX P_X σ₁ y - y) / σ₁ ^ 2 :=
  (hasDerivAt_auxFunctionG hP hσ₁ hσ₁₂ y).deriv

/-- Under an amplitude-constrained input distribution $P_X$ and $\sigma_2 > 0$,
$n \mapsto n \log f_{Y_2}(y + n)$ is integrable under $\mathcal{N}(0, v)$. -/
lemma integrable_mul_log_wiretapOutputPDF_add_gaussianReal {P_X : Measure ℝ} {σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₂ : 0 < σ₂) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun n ↦ n * Real.log (wiretapOutputPDF P_X σ₂ (y + n)))
      (ProbabilityTheory.gaussianReal 0 v) := by
  have := hP.1; have hX := hP.memLp_id_two
  set ν := ProbabilityTheory.gaussianReal 0 v
  set C := smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1
  have hC : 0 ≤ C := smoothedLogDomConst_add_one_nonneg P_X hX hσ₂
  have hn2 : Integrable (fun n : ℝ ↦ n ^ 2) ν := (memLp_id_gaussianReal 2).integrable_sq
  have hn4 : Integrable (fun n : ℝ ↦ n ^ 4) ν :=
    ((memLp_id_gaussianReal' (μ := 0) (v := v) 4 ENNReal.ofNat_ne_top).integrable_norm_rpow
      four_ne_zero ENNReal.ofNat_ne_top).congr (ae_of_all ν fun n ↦ by
        dsimp only [id_eq]; rw [Real.norm_eq_abs, ENNReal.toReal_ofNat,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by rfl, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
  have hdom : Integrable (fun n : ℝ ↦ C * ((1 + 2 * y ^ 2) * (1 + n ^ 2) + (n ^ 2 + n ^ 4))) ν :=
    (((integrable_const (1 : ℝ)).add hn2).const_mul (1 + 2 * y ^ 2)
      |>.add (hn2.add hn4)).const_mul C
  have hcont : Continuous (fun n ↦ n * Real.log (wiretapOutputPDF P_X σ₂ (y + n))) :=
    continuous_id.mul
      (((continuous_wiretapOutputPDF P_X hσ₂).comp (continuous_const.add continuous_id)).log
        fun n ↦ (wiretapOutputPDF_pos P_X hσ₂ (y + n)).ne')
  refine hdom.mono' hcont.measurable.aestronglyMeasurable (ae_of_all ν fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hb2 : |Real.log (wiretapOutputPDF P_X σ₂ (y + n))| ≤ C * (1 + 2 * y ^ 2 + 2 * n ^ 2) :=
    (abs_log_wiretapOutputPDF_le P_X hX hσ₂ (y + n)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - n)]) hC)
  have hn_le1 : |n| ≤ 1 + n ^ 2 := by nlinarith [sq_nonneg (|n| - 1), sq_abs n]
  have hn_le2 : 2 * |n| * n ^ 2 ≤ n ^ 2 + n ^ 4 := by
    have hsq : (|n| - n ^ 2) ^ 2 = n ^ 2 - 2 * |n| * n ^ 2 + n ^ 4 := by
      calc (|n| - n ^ 2) ^ 2 = |n| ^ 2 - 2 * |n| * n ^ 2 + (n ^ 2) ^ 2 := by ring
        _ = n ^ 2 - 2 * |n| * n ^ 2 + n ^ 4 := by rw [sq_abs]; ring
    linarith [sq_nonneg (|n| - n ^ 2)]
  have hpoly : |n| * (1 + 2 * y ^ 2 + 2 * n ^ 2) ≤
      (1 + 2 * y ^ 2) * (1 + n ^ 2) + (n ^ 2 + n ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left hn_le1 (by positivity : 0 ≤ 1 + 2 * y ^ 2)
    linarith
  calc |n| * |Real.log (wiretapOutputPDF P_X σ₂ (y + n))|
      ≤ |n| * (C * (1 + 2 * y ^ 2 + 2 * n ^ 2)) :=
        mul_le_mul_of_nonneg_left hb2 (abs_nonneg n)
    _ = C * (|n| * (1 + 2 * y ^ 2 + 2 * n ^ 2)) := by ring
    _ ≤ C * ((1 + 2 * y ^ 2) * (1 + n ^ 2) + (n ^ 2 + n ^ 4)) :=
        mul_le_mul_of_nonneg_left hpoly hC

/-- Gaussian integration-by-parts (Stein) identity:
$\mathbb{E}\left[\frac{\mathrm{d}}{\mathrm{d}y}\log f_{Y_2}(y + N)\right] =
\frac{1}{\sigma_2^2 - \sigma_1^2} \mathbb{E}[N \log f_{Y_2}(y + N)]$ for $N \sim \mathcal{N}(0,
\sigma_2^2 - \sigma_1^2)$. -/
theorem integral_deriv_log_wiretapOutputPDF_eq_stein {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    ∫ n, deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ₂ u)) (y + n)
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) =
      (1 / (σ₂ ^ 2 - σ₁ ^ 2)) *
        ∫ n, n * Real.log (wiretapOutputPDF P_X σ₂ (y + n))
          ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  set v := σ₂ ^ 2 - σ₁ ^ 2
  have hv_pos : 0 < v := sq_sub_sq_pos hσ₁ hσ₁₂
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  set ν := ProbabilityTheory.gaussianReal 0 v.toNNReal
  set φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 v.toNNReal
  set L : ℝ → ℝ := fun n ↦ Real.log (wiretapOutputPDF P_X σ₂ (y + n))
  set L' : ℝ → ℝ := fun n ↦ deriv (fun u ↦ Real.log (wiretapOutputPDF P_X σ₂ u)) (y + n)
  have hB_deriv : ∀ n : ℝ,
      HasDerivAt (fun u ↦ φ u * L u) (φ n * L' n - (n / v) * (φ n * L n)) n := fun n ↦ by
    have hdφ : HasDerivAt φ (-(n / v) * φ n) n :=
      (hasDerivAt_gaussianPDFReal 0 v.toNNReal n).congr_deriv
        (by rw [Real.coe_toNNReal _ hv_pos.le]; ring)
    have hdL : HasDerivAt L (L' n) n := by
      have h1 := (hasDerivAt_id n).const_add y
      have h2 := ((hasDerivAt_log_wiretapOutputPDF P_X hσ₂ (y + n)).congr_deriv
        (deriv_log_wiretapOutputPDF_eq P_X hσ₂ (y + n)).symm).comp n h1
      exact h2.congr_deriv (mul_one _)
    exact (hdφ.mul hdL).congr_deriv (by ring)
  have hL'_int : Integrable (fun n ↦ φ n * L' n) volume := by
    have h := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne).mp
      (integrable_deriv_log_wiretapOutputPDF_add_gaussianReal hP hσ₂ v.toNNReal y)
    exact h.congr (ae_of_all _ fun _ ↦ rfl)
  have hnL_int : Integrable (fun n ↦ (n / v) * (φ n * L n)) volume := by
    have h := ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne).mp
      (integrable_mul_log_wiretapOutputPDF_add_gaussianReal hP hσ₂ v.toNNReal y)).div_const v
    exact h.congr (ae_of_all _ fun n ↦ by dsimp only [smul_eq_mul]; ring)
  set C := (smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1) * (2 + 2 * y ^ 2)
  have hφ_eq : ∀ n : ℝ, φ n = ProbabilityTheory.gaussianSmoothedPDF (Measure.dirac 0) v n :=
    fun n ↦ by simp [φ, ProbabilityTheory.gaussianSmoothedPDF_def]
  have hδ0 : MemLp id 2 (Measure.dirac (0 : ℝ)) :=
    (isAmplitudeConstrained_dirac_zero le_rfl).memLp_id_two
  have h_bound : ∀ n : ℝ, ‖φ n * L n‖ ≤
      C * ((1 + n ^ 2) * ProbabilityTheory.gaussianSmoothedPDF (Measure.dirac 0) v n) := fun n ↦ by
    rw [← hφ_eq n, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 v.toNNReal n)]
    have hC0 : 0 ≤ smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1 :=
      smoothedLogDomConst_add_one_nonneg P_X hX hσ₂
    have hb2 : |L n| ≤ (smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1) * (1 + (y + n) ^ 2) :=
      abs_log_wiretapOutputPDF_le P_X hX hσ₂ (y + n)
    have hquad : 1 + (y + n) ^ 2 ≤ (2 + 2 * y ^ 2) * (1 + n ^ 2) := by
      nlinarith [sq_nonneg (y - n), sq_nonneg (y * n)]
    exact (mul_le_mul_of_nonneg_left (hb2.trans (mul_le_mul_of_nonneg_left hquad hC0))
      (ProbabilityTheory.gaussianPDFReal_nonneg 0 v.toNNReal n)).trans_eq (by dsimp [C]; ring)
  have hlim_top : Tendsto (fun n ↦ φ n * L n) atTop (nhds 0) :=
    squeeze_zero_norm h_bound (by
      simpa using (ProbabilityTheory.tendsto_one_add_sq_mul_gaussianSmoothedPDF_atTop
        (Measure.dirac 0) hδ0 hv_pos).const_mul C)
  have hlim_bot : Tendsto (fun n ↦ φ n * L n) atBot (nhds 0) :=
    squeeze_zero_norm h_bound (by
      simpa using (ProbabilityTheory.tendsto_one_add_sq_mul_gaussianSmoothedPDF_atBot
        (Measure.dirac 0) hδ0 hv_pos).const_mul C)
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hB_deriv
    (hL'_int.sub hnL_int) hlim_bot hlim_top
  rw [integral_sub hL'_int hnL_int, sub_zero] at hibp
  rw [integral_gaussianReal_eq_integral_smul hv_ne,
    integral_gaussianReal_eq_integral_smul hv_ne]
  have h_eq1 : (∫ x, φ x • L' x) = ∫ n, φ n * L' n := rfl
  have h_eq2 : (1 / v) * (∫ x, φ x • (x * L x)) = ∫ n, (n / v) * (φ n * L n) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun n ↦ by dsimp only [smul_eq_mul]; ring)
  change (∫ x, φ x • L' x) = (1 / v) * (∫ x, φ x • (x * L x))
  linarith

/-- Auxiliary function $h(y) = \sigma_1^2 f_{Y_1}(y) g'(y)$ obtained by multiplying $g'(y)$ by the
strictly positive factor $\sigma_1^2 f_{Y_1}(y)$. -/
@[expose] noncomputable def auxFunctionH (P_X : Measure ℝ) (σ₁ σ₂ y : ℝ) : ℝ :=
  σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y * deriv (auxFunctionG P_X σ₁ σ₂) y

/-- Definitional unfolding of `auxFunctionH`. -/
lemma auxFunctionH_def (P_X : Measure ℝ) (σ₁ σ₂ y : ℝ) :
    auxFunctionH P_X σ₁ σ₂ y =
      σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y * deriv (auxFunctionG P_X σ₁ σ₂) y := rfl

/-- First representation of $\frac{h(y)}{\sigma_1^2 f_{Y_1}(y)}$ via Tweedie's formula:
$\frac{h(y)}{\sigma_1^2 f_{Y_1}(y)} = \frac{\mathbb{E}_N[\mathbb{E}[X | Y_2 = y + N]] -
y}{\sigma_2^2} - \frac{\mathbb{E}[X | Y_1 = y] - y}{\sigma_1^2}$. -/
theorem auxFunctionH_div_eq_tweedie {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    auxFunctionH P_X σ₁ σ₂ y / (σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y) =
      (((∫ n, posteriorMeanX P_X σ₂ (y + n)
          ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) - y) / σ₂ ^ 2) -
        (posteriorMeanX P_X σ₁ y - y) / σ₁ ^ 2 := by
  have := hP.1
  have hpos : 0 < σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y :=
    mul_pos (sq_pos_of_pos hσ₁) (wiretapOutputPDF_pos P_X hσ₁ y)
  rw [auxFunctionH_def, mul_div_cancel_left₀ _ hpos.ne',
    deriv_auxFunctionG_eq_tweedie hP hσ₁ hσ₁₂ y]

/-- Second representation of $\frac{h(y)}{\sigma_1^2 f_{Y_1}(y)}$ via Stein's Gaussian
integration-by-parts identity:
$\frac{h(y)}{\sigma_1^2 f_{Y_1}(y)} = \frac{\mathbb{E}[N \log f_{Y_2}(y + N)]}{\sigma_2^2 -
\sigma_1^2} - \frac{\mathbb{E}[X | Y_1 = y] - y}{\sigma_1^2}$. -/
theorem auxFunctionH_div_eq_stein {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    auxFunctionH P_X σ₁ σ₂ y / (σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y) =
      (∫ n, n * Real.log (wiretapOutputPDF P_X σ₂ (y + n))
          ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) /
        (σ₂ ^ 2 - σ₁ ^ 2) -
      (posteriorMeanX P_X σ₁ y - y) / σ₁ ^ 2 := by
  have := hP.1
  have hpos : 0 < σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y :=
    mul_pos (sq_pos_of_pos hσ₁) (wiretapOutputPDF_pos P_X hσ₁ y)
  rw [auxFunctionH_def, mul_div_cancel_left₀ _ hpos.ne',
    deriv_auxFunctionG_eq_expectation_sub hP hσ₁ hσ₁₂ y,
    integral_deriv_log_wiretapOutputPDF_eq_stein hP hσ₁ hσ₁₂ y,
    deriv_log_wiretapOutputPDF_eq P_X hσ₁ y, one_div_mul_eq_div]

/-- Expanded Tweedie representation of `auxFunctionH P_X σ₁ σ₂ y`. -/
theorem auxFunctionH_eq_tweedie_form {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    auxFunctionH P_X σ₁ σ₂ y =
      (σ₁ ^ 2 / σ₂ ^ 2) * wiretapOutputPDF P_X σ₁ y *
        (∫ n, posteriorMeanX P_X σ₂ (y + n)
          ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) +
      (1 - σ₁ ^ 2 / σ₂ ^ 2) * y * wiretapOutputPDF P_X σ₁ y -
      ∫ x, x * gaussianPDF σ₁ (y - x) ∂P_X := by
  have := hP.1; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hf_pos : 0 < wiretapOutputPDF P_X σ₁ y := wiretapOutputPDF_pos P_X hσ₁ y
  rw [auxFunctionH_def, deriv_auxFunctionG_eq_tweedie hP hσ₁ hσ₁₂ y, posteriorMeanX_def]
  field_simp [hσ₁.ne', hσ₂.ne', hf_pos.ne']; ring

/-- Expanded Stein representation of `auxFunctionH P_X σ₁ σ₂ y`. -/
theorem auxFunctionH_eq_stein_form {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    auxFunctionH P_X σ₁ σ₂ y =
      (σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y / (σ₂ ^ 2 - σ₁ ^ 2)) *
        (∫ n, n * Real.log (wiretapOutputPDF P_X σ₂ (y + n))
          ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal)) -
      (∫ x, x * gaussianPDF σ₁ (y - x) ∂P_X) +
      y * wiretapOutputPDF P_X σ₁ y := by
  have := hP.1
  have hf_pos : 0 < wiretapOutputPDF P_X σ₁ y := wiretapOutputPDF_pos P_X hσ₁ y
  have hdiv := auxFunctionH_div_eq_stein hP hσ₁ hσ₁₂ y
  have hpos : 0 < σ₁ ^ 2 * wiretapOutputPDF P_X σ₁ y :=
    mul_pos (sq_pos_of_pos hσ₁) hf_pos
  rw [div_eq_iff hpos.ne'] at hdiv; rw [hdiv, posteriorMeanX_def]
  field_simp [hσ₁.ne', hf_pos.ne']; ring

/-- The zero count of `auxFunctionH P_X σ₁ σ₂` on any domain $I \subseteq \mathbb{R}$ coincides
with the zero count of `deriv (auxFunctionG P_X σ₁ σ₂)` on $I$. -/
theorem zeroCountOn_auxFunctionH_eq (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (σ₂ : ℝ) (I : Set ℝ) :
    Real.zeroCountOn I (auxFunctionH P_X σ₁ σ₂) =
      Real.zeroCountOn I (deriv (auxFunctionG P_X σ₁ σ₂)) :=
  Real.zeroCountOn_mul_of_ne_zero
    (fun y _ ↦ (mul_pos (sq_pos_of_pos hσ₁) (wiretapOutputPDF_pos P_X hσ₁ y)).ne')

end AuxFunctionH

/-! ### 3. Karlin Oscillation and Rolle Implicit Support-Size Bounds -/

section ImplicitSupportBounds

private lemma integrable_auxFunctionG_mul_gaussianPDF {P_X : Measure ℝ}
    {σ₁ σ₂ A : ℝ} (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (x : ℝ) :
    Integrable (fun y ↦ auxFunctionG P_X σ₁ σ₂ y * gaussianPDF σ₁ (y - x)) volume := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hv : (σ₁ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ₁)).ne'
  set ν := ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  set C₁ := smoothedLogDomConst P_X (σ₁ ^ 2) (σ₁ ^ 2) + 1
  set C₂ := smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1
  have hC₂_0 : 0 ≤ C₂ := smoothedLogDomConst_add_one_nonneg P_X hX hσ₂
  have hdom : Integrable (fun y : ℝ ↦
      (C₂ * (1 + 2 * y ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2)) + C₁ * (1 + y ^ 2)) *
        gaussianPDF σ₁ (y - x)) volume := by
    have hg_y : Integrable (fun y : ℝ ↦
        C₂ * (1 + 2 * y ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2)) + C₁ * (1 + y ^ 2))
        (ProbabilityTheory.gaussianReal x (σ₁ ^ 2).toNNReal) := by
      have hy2 : Integrable (fun y : ℝ ↦ y ^ 2)
          (ProbabilityTheory.gaussianReal x (σ₁ ^ 2).toNNReal) :=
        (memLp_id_gaussianReal 2).integrable_sq
      exact ((((integrable_const (1 : ℝ)).add (hy2.const_mul 2)).add
        (integrable_const (2 * (σ₂ ^ 2 - σ₁ ^ 2)))).const_mul C₂).add
        (((integrable_const (1 : ℝ)).add hy2).const_mul C₁)
    exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp hg_y).congr
      (ae_of_all _ fun y ↦ by
        dsimp only; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul, mul_comm])
  have hcont : Continuous (fun y ↦ auxFunctionG P_X σ₁ σ₂ y * gaussianPDF σ₁ (y - x)) := by
    have hc2 : Continuous (fun y ↦ gaussianPDF σ₁ (y - x)) := by
      simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
    exact (continuous_auxFunctionG hP hσ₁ hσ₁₂).mul hc2
  refine hdom.mono' hcont.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianPDF_nonneg _ _)
  rw [auxFunctionG_eq_integral_sub_log P_X hX hσ₁ hσ₂ y]
  have h_log1 : |Real.log (wiretapOutputPDF P_X σ₁ y)| ≤ C₁ * (1 + y ^ 2) :=
    abs_log_wiretapOutputPDF_le P_X hX hσ₁ y
  have h_log2 : |∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν| ≤
      C₂ * (1 + 2 * y ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2)) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hn2 : Integrable (fun n : ℝ ↦ 2 * n ^ 2) ν :=
      (memLp_id_gaussianReal 2).integrable_sq.const_mul 2
    have h_sum_n : Integrable (fun n : ℝ ↦ (1 + 2 * y ^ 2) + 2 * n ^ 2) ν :=
      (integrable_const (1 + 2 * y ^ 2)).add hn2
    have h_n_int : Integrable (fun n : ℝ ↦ C₂ * ((1 + 2 * y ^ 2) + 2 * n ^ 2)) ν :=
      h_sum_n.const_mul C₂
    have h_pt : ∀ n : ℝ, |Real.log (wiretapOutputPDF P_X σ₂ (y + n))| ≤
        C₂ * ((1 + 2 * y ^ 2) + 2 * n ^ 2) := fun n ↦
      (abs_log_wiretapOutputPDF_le P_X hX hσ₂ (y + n)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - n)]) hC₂_0)
    have h_abs_int : Integrable (fun n ↦ |Real.log (wiretapOutputPDF P_X σ₂ (y + n))|) ν :=
      (integrable_log_wiretapOutputPDF_add_gaussianReal P_X hX hσ₂ _ y).abs
    refine (integral_mono h_abs_int h_n_int h_pt).trans_eq ?_
    rw [integral_const_mul, integral_add (integrable_const (1 + 2 * y ^ 2)) hn2,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      show ∫ n : ℝ, n ^ 2 ∂ν = σ₂ ^ 2 - σ₁ ^ 2 by
        dsimp only [ν]; rw [integral_sq_gaussianReal, Real.coe_toNNReal _ hdiff.le]; ring]
  have htri := abs_sub
    (∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n)) ∂ν)
    (Real.log (wiretapOutputPDF P_X σ₁ y))
  linarith

/-- Integrability of $y \mapsto (g(y) + \kappa_1) \phi_{\sigma_1}(y - x)$ over $\mathbb{R}$. -/
lemma integrable_auxFunctionG_add_kktThresholdKappa1_mul_gaussianPDF {P_X : Measure ℝ}
    {σ₁ σ₂ A : ℝ} (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (x : ℝ) :
    Integrable
      (fun y ↦ (auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) * gaussianPDF σ₁ (y - x))
      volume :=
  ((integrable_auxFunctionG_mul_gaussianPDF hP hσ₁ hσ₁₂ x).add
    ((integrable_gaussianPDF_sub hσ₁ x).const_mul (kktThresholdKappa1 σ₁ σ₂ A))).congr
    (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-- Integral transform representation of the shifted KKT potential:
$\Xi(x) - C_s = \int (g(y) + \kappa_1) \phi_{\sigma_1}(y - x)\,\mathrm{d}y$. -/
theorem kktFunctionXi_sub_secrecyCapacity_eq_integral {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (x : ℝ) :
    kktFunctionXi P_X σ₁ σ₂ x - secrecyCapacity σ₁ σ₂ A =
      ∫ y, (auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) * gaussianPDF σ₁ (y - x) := by
  have hφ_int := integrable_gaussianPDF_sub hσ₁ x
  have hg_int := integrable_auxFunctionG_mul_gaussianPDF hP hσ₁ hσ₁₂ x
  rw [kktFunctionXi_eq_expectation_auxFunctionG P_X hP hσ₁ hσ₁₂ x,
    show (fun y ↦ (auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) *
        gaussianPDF σ₁ (y - x)) =
      fun y ↦ auxFunctionG P_X σ₁ σ₂ y * gaussianPDF σ₁ (y - x) +
        kktThresholdKappa1 σ₁ σ₂ A * gaussianPDF σ₁ (y - x) by ext y; ring,
    integral_add hg_int (hφ_int.const_mul _), integral_const_mul,
    integral_gaussianPDF_sub_eq_one hσ₁ x, mul_one, kktThresholdKappa1_def]
  ring

/-- Non-vanishing of the shifted KKT potential $x \mapsto \Xi(x) - C_s$ on $\mathbb{R}$: for
sufficiently large $x$, $\Xi(x) - C_s > 0$. -/
theorem exists_kktFunctionXi_sub_secrecyCapacity_ne_zero {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    ∃ x : ℝ, kktFunctionXi P_X σ₁ σ₂ x - secrecyCapacity σ₁ σ₂ A ≠ 0 := by
  have := hP.1; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  set α := 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2
  set β := 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2
  have hα : 0 < α := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  set C₀ := A ^ 2 * β ^ 2 / α + A ^ 2 / (2 * σ₂ ^ 2) +
    (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) + secrecyCapacity σ₁ σ₂ A
  have h_pt : ∀ y : ℝ, (α / 4) * y ^ 2 - C₀ ≤
      auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A := fun y ↦ by
    refine (?_ : (α / 4) * y ^ 2 - C₀ ≤
        ((|y| - A) ^ 2 - A ^ 2) / (2 * σ₁ ^ 2) - (|y| + A) ^ 2 / (2 * σ₂ ^ 2) -
          (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) - secrecyCapacity σ₁ σ₂ A).trans
      (auxFunctionG_add_kktThresholdKappa1_ge_global hP hσ₁ hσ₁₂ y)
    have h1 : ((|y| - A) ^ 2 - A ^ 2) / (2 * σ₁ ^ 2) - (|y| + A) ^ 2 / (2 * σ₂ ^ 2) =
        (α / 2) * |y| ^ 2 - A * β * |y| - A ^ 2 / (2 * σ₂ ^ 2) := by
      dsimp only [α, β]; field_simp [hσ₁.ne', hσ₂.ne']; ring
    have h_id : ((|y| - A) ^ 2 - A ^ 2) / (2 * σ₁ ^ 2) - (|y| + A) ^ 2 / (2 * σ₂ ^ 2) -
        (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) - secrecyCapacity σ₁ σ₂ A -
        ((α / 4) * |y| ^ 2 - C₀) =
        (α / 4) * (|y| - 2 * A * β / α) ^ 2 := by
      rw [h1]; dsimp only [C₀]; field_simp [hα.ne']; ring
    rw [sq_abs y] at h_id
    have h_nn : 0 ≤ (α / 4) * (|y| - 2 * A * β / α) ^ 2 := by positivity
    linarith
  set x₀ := max 1 (4 * |C₀| / α + 1)
  refine ⟨x₀, ?_⟩
  have hv : (σ₁ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ₁)).ne'
  have hφ_int : Integrable (fun y ↦ gaussianPDF σ₁ (y - x₀)) volume :=
    integrable_gaussianPDF_sub hσ₁ x₀
  have hy2_int : Integrable (fun y ↦ y ^ 2 * gaussianPDF σ₁ (y - x₀)) volume :=
    ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
      (memLp_id_gaussianReal (μ := x₀) (v := (σ₁ ^ 2).toNNReal) 2).integrable_sq).congr
      (ae_of_all _ fun y ↦ by
        dsimp only [id_eq]; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul, mul_comm])
  have hy2_val : ∫ y, y ^ 2 * gaussianPDF σ₁ (y - x₀) = x₀ ^ 2 + σ₁ ^ 2 := by
    have h_eq := integral_sq_gaussianReal x₀ (σ₁ ^ 2).toNNReal
    rw [integral_gaussianReal_eq_integral_smul hv, Real.coe_toNNReal _ (sq_nonneg σ₁),
      add_comm] at h_eq
    rw [← h_eq]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul, mul_comm])
  have h_lhs_int : Integrable (fun y ↦ ((α / 4) * y ^ 2 - C₀) * gaussianPDF σ₁ (y - x₀)) volume :=
    ((hy2_int.const_mul (α / 4)).sub (hφ_int.const_mul C₀)).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have h_mono := integral_mono h_lhs_int
    (integrable_auxFunctionG_add_kktThresholdKappa1_mul_gaussianPDF hP hσ₁ hσ₁₂ x₀)
    fun y ↦ mul_le_mul_of_nonneg_right (h_pt y) (gaussianPDF_nonneg _ _)
  rw [← kktFunctionXi_sub_secrecyCapacity_eq_integral hP hσ₁ hσ₁₂ x₀,
    show (fun y ↦ ((α / 4) * y ^ 2 - C₀) * gaussianPDF σ₁ (y - x₀)) =
      fun y ↦ (α / 4) * (y ^ 2 * gaussianPDF σ₁ (y - x₀)) - C₀ * gaussianPDF σ₁ (y - x₀) by
      ext y; ring,
    integral_sub (hy2_int.const_mul (α / 4)) (hφ_int.const_mul C₀),
    integral_const_mul, integral_const_mul, hy2_val,
    integral_gaussianPDF_sub_eq_one hσ₁ x₀, mul_one] at h_mono
  have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
  have hx₀_ge2 : 4 * |C₀| / α + 1 ≤ x₀ := le_max_right _ _
  have hx₀_sq : x₀ ≤ x₀ ^ 2 := by nlinarith
  have h_mul : 4 * |C₀| + α ≤ α * x₀ := by
    have h1 := mul_le_mul_of_nonneg_left hx₀_ge2 hα.le
    have h2 : α * (4 * |C₀| / α + 1) = 4 * |C₀| + α := by field_simp [hα.ne']
    linarith
  have h_pos : 0 < (α / 4) * (x₀ ^ 2 + σ₁ ^ 2) - C₀ := by
    nlinarith [sq_pos_of_pos hσ₁, le_abs_self C₀]
  exact (h_pos.trans_le h_mono).ne'

/-- Karlin Oscillation Theorem bound on the zeros of $\Xi(x) - C_s$ on $[-A, A]$:
$\mathrm{N}([-A, A], \Xi - C_s) \le \mathrm{N}([-R, R], g + \kappa_1)$. -/
theorem zeroCountOn_kktFunctionXi_le {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.zeroCountOn (Set.Icc (-A) A)
        (fun x ↦ kktFunctionXi P_X σ₁ σ₂ x - secrecyCapacity σ₁ σ₂ A) ≤
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) := by
  set ξ : ℝ → ℝ := fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A
  have hcont_ξ : Continuous ξ := (continuous_auxFunctionG hP hσ₁ hσ₁₂).add continuous_const
  have h_int_eq :
      (fun x ↦ ∫ y, ξ y * ProbabilityTheory.gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (y - x)) =
        fun x ↦ kktFunctionXi P_X σ₁ σ₂ x - secrecyCapacity σ₁ σ₂ A :=
    funext fun x ↦ (kktFunctionXi_sub_secrecyCapacity_eq_integral hP hσ₁ hσ₁₂ x).symm
  obtain ⟨x₀, hx₀⟩ := exists_kktFunctionXi_sub_secrecyCapacity_ne_zero hP hσ₁ hσ₁₂
  have h_karlin := zeroCountOn_integral_gaussianPDFReal_le_signChanges hσ₁ Set.univ (ξ := ξ)
    (fun x _ ↦ integrable_auxFunctionG_add_kktThresholdKappa1_mul_gaussianPDF hP hσ₁ hσ₁₂ x)
    ⟨x₀, Set.mem_univ x₀, by rw [congrFun h_int_eq x₀]; exact hx₀⟩
  rw [h_int_eq] at h_karlin
  exact (Real.zeroCountOn_mono (Set.subset_univ _) _).trans
    (h_karlin.trans ((signChanges_le_zeroCountOn_univ hcont_ξ).trans_eq
      (zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_eq_Icc hP hσ₁ hσ₁₂)))

/-- **Implicit Support-Size Upper Bound via $g + \kappa_1$**: for any secrecy-capacity-achieving
distribution $P_X$ ($0 < \sigma_1 < \sigma_2$),
`P_X.support.encard ≤ Real.zeroCountOn (Set.Icc (-R) R) (g + κ₁)`. -/
theorem support_encard_le_zeroCountOn_auxFunctionG_add_kktThresholdKappa1
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    P_X.support.encard ≤
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) := by
  have hkkt := (kkt_of_isSecrecyCapacityAchieving hP hσ₁ hσ₁₂).1
  have hsub := support_subset_kkt_zero_set hP.1 hkkt
  exact (Set.encard_le_encard hsub).trans (zeroCountOn_kktFunctionXi_le hP.1 hσ₁ hσ₁₂)

/-- Rolle's inequality and nonvanishing-factor reduction relating the zeros of $g + \kappa_1$ on
$[-R, R]$ to the zeros of $h = \sigma_1^2 f_{Y_1} g'$ on $[-R, R]$. -/
theorem zeroCountOn_auxFunctionG_le_auxFunctionH_add_one
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) ≤
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (auxFunctionH P_X σ₁ σ₂) + 1 := by
  have := hP.1
  set R := zeroConcentrationRadius σ₁ σ₂ A
  have hdiff : Differentiable ℝ (auxFunctionG P_X σ₁ σ₂) :=
    differentiable_auxFunctionG hP hσ₁ hσ₁₂
  have hle := zeroCountOn_add_const_Icc_le_deriv_add_one (a := -R) (b := R)
    (kktThresholdKappa1 σ₁ σ₂ A) hdiff.continuous.continuousOn hdiff.differentiableOn
  rwa [← zeroCountOn_auxFunctionH_eq P_X hσ₁ σ₂ (Set.Icc (-R) R)] at hle

/-- **Support-Size Upper Bound via Auxiliary Function $h$**: for any secrecy-capacity-achieving
distribution $P_X$ ($0 < \sigma_1 < \sigma_2$),
`P_X.support.encard ≤ Real.zeroCountOn (Set.Icc (-R) R) h + 1`. -/
theorem support_encard_le_zeroCountOn_auxFunctionH_add_one
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    P_X.support.encard ≤
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (auxFunctionH P_X σ₁ σ₂) + 1 :=
  (support_encard_le_zeroCountOn_auxFunctionG_add_kktThresholdKappa1 hP hσ₁ hσ₁₂).trans
    (zeroCountOn_auxFunctionG_le_auxFunctionH_add_one hP.1 hσ₁ hσ₁₂)

end ImplicitSupportBounds

end Papers.arxiv_2109_01566
