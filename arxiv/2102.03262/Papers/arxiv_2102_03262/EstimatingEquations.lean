module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2102_03262.DistortedLikelihood
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.GeneralizedNormal.Gamma
public import TauCeti.Probability.Distributions.GeneralizedNormal.Relations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Estimating Equations and Score Functions for the Exponential Power Distribution

This module formalizes the exponential power (generalized normal) random-variable generation,
maximum likelihood, Huber, piecewise-combined, $q$-deformed, and distorted log-likelihood
estimating equations and score functions of Mehmet Niyazi Çankaya, *On the estimating equations and
objective functions for parameters of exponential power distribution: Application for disorder*
(`arXiv:2102.03262v1`, Sections 4.1–4.4, Section 7, and Appendices A.1 and A.3).

## Main declarations

* `Papers.«arxiv-2102.03262».epGenerator`, `Papers.«arxiv-2102.03262».hasLaw_epGenerator`,
  `Papers.«arxiv-2102.03262».pdf_epGenerator`,
  `Papers.«arxiv-2102.03262».distortedLogLikelihood_zero_generalizedNormalPDFReal`,
  `Papers.«arxiv-2102.03262».epMLEWeight`,
  `Papers.«arxiv-2102.03262».hasDerivAt_log_generalizedNormalPDFReal_loc`,
  `Papers.«arxiv-2102.03262».hasDerivAt_log_generalizedNormalPDFReal_scale`,
  `Papers.«arxiv-2102.03262».hasDerivAt_log_generalizedNormalPDFReal_shape`,
  `Papers.«arxiv-2102.03262».deriv_sampleLogLikelihood_loc_eq_zero_iff`,
  `Papers.«arxiv-2102.03262».deriv_sampleLogLikelihood_scale_eq_zero_iff`,
  `Papers.«arxiv-2102.03262».deriv_sampleLogLikelihood_shape_eq_zero_iff`,
  `Papers.«arxiv-2102.03262».deriv_sampleLogLikelihood_shape_eq_zero_iff_inv`.
* `Papers.«arxiv-2102.03262».epScoreMag`, `Papers.«arxiv-2102.03262».epSignedScore`,
  `Papers.«arxiv-2102.03262».huberObjective`, `Papers.«arxiv-2102.03262».huberScore`,
  `Papers.«arxiv-2102.03262».hasDerivAt_huberObjective`,
  `Papers.«arxiv-2102.03262».convexOn_huberObjective`.
* `Papers.«arxiv-2102.03262».epRegion`, `Papers.«arxiv-2102.03262».combinedEPScore`,
  `Papers.«arxiv-2102.03262».combinedHuberEPScore`,
  `Papers.«arxiv-2102.03262».combinedEPScore_loc_eq_iff`,
  `Papers.«arxiv-2102.03262».combinedEPScore_scale_eq_iff`,
  `Papers.«arxiv-2102.03262».tendsto_combinedEPScore_atTop`,
  `Papers.«arxiv-2102.03262».tendsto_combinedHuberEPScore_atTop`.
* `Papers.«arxiv-2102.03262».epParamModel`, `Papers.«arxiv-2102.03262».epQWeight`,
  `Papers.«arxiv-2102.03262».epQScoreMag`, `Papers.«arxiv-2102.03262».epDistortedWeight`,
  `Papers.«arxiv-2102.03262».epDistortedScoreMag`,
  `Papers.«arxiv-2102.03262».isEstimatingEquationRoot_epQLog_iff`,
  `Papers.«arxiv-2102.03262».isEstimatingEquationRoot_epDistortedLog_iff`,
  `Papers.«arxiv-2102.03262».tendsto_epQScoreMag_cocompact`,
  `Papers.«arxiv-2102.03262».tendsto_epDistortedScoreMag_cocompact`.

## Source correspondence

All references are to `EEq.tex` (`arXiv:2102.03262v1`):
* Section 4.1 (`\label{introEEs}`) & Appendix A.1 (`\label{simdesigns}`): `epGenerator`,
  `hasLaw_epGenerator`, `pdf_epGenerator`, `hasLaw_epGenerator_one`, `hasLaw_epGenerator_two`,
  `generalizedNormalPDFReal_one`, `generalizedNormalPDFReal_two`, `log_generalizedNormalPDFReal`,
  `distortedLogLikelihood_zero_generalizedNormalPDFReal`, `epMLEWeight`, `epMLEWeight_two`,
  `hasDerivAt_log_generalizedNormalPDFReal_loc`, `hasDerivAt_log_generalizedNormalPDFReal_scale`,
  `hasDerivAt_log_generalizedNormalPDFReal_shape`, `deriv_sampleLogLikelihood_loc_eq_zero_iff`,
  `deriv_sampleLogLikelihood_scale_eq_zero_iff`, `deriv_sampleLogLikelihood_shape_eq_zero_iff`,
  `deriv_sampleLogLikelihood_shape_eq_zero_iff_inv`,
  `deriv_sampleLogLikelihood_loc_two_eq_zero_iff`,
  `deriv_sampleLogLikelihood_scale_two_eq_zero_iff`.
* Section 4.2 (`\label{scorelogf}`, `\label{Huberrho}`, `\label{Huberpsi}`): `epScoreMag`,
  `epScoreMag_eq_epMLEWeight_mul_abs`, `epScoreMag_standardized_eq_epMLEWeight`, `epSignedScore`,
  `hasDerivAt_abs_rpow_ne_zero`, `huberObjective`, `huberScore`, `hasDerivAt_huberObjective`,
  `convexOn_huberObjective`, `abs_huberScore_le`, `huberScore_neg`,
  `two_mul_huberScore_eq_epSignedScore_two`, `two_mul_huberScore_eq_epSignedScore_one`.
* Section 4.3 (`\label{Riemannintegration}`), Section 7 (line 326), Appendix A.3 (line 389):
  `epRegion`, `sum_epRegion`, `sum_card_epRegion`, `combinedEPScore`, `combinedHuberEPScore`,
  `combinedEPScore_loc_eq_iff`, `combinedEPScore_scale_eq_iff`, `combinedEPScore_const_loc_eq_iff`,
  `combinedEPScore_const_scale_eq_iff`, `tendsto_combinedEPScore_atTop`,
  `tendsto_combinedEPScore_atBot`, `tendsto_combinedHuberEPScore_atTop`,
  `tendsto_combinedHuberEPScore_atBot`.
* Section 4.4 (`\label{Lqlocscale}`, `\label{qMLEmn}`–`\label{qMLEmnalpha}`): `epParamModel`,
  `epQWeight`, `epQScoreMag`, `epDistortedWeight`, `epDistortedScoreMag`,
  `weighted_epScore_loc_eq_zero_iff`, `weighted_epScore_scale_eq_zero_iff`,
  `weighted_epScore_shape_eq_zero_iff`, `isEstimatingEquationRoot_epQLog_iff`,
  `isEstimatingEquationRoot_epDistortedLog_iff`, `epQScoreMag_one`, `epDistortedScoreMag_zero`,
  `tendsto_epQScoreMag_cocompact`, `tendsto_epQScoreMag_atTop`, `tendsto_epQScoreMag_atBot`,
  `tendsto_epDistortedScoreMag_cocompact`, `tendsto_epDistortedScoreMag_atTop`,
  `tendsto_epDistortedScoreMag_atBot`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2102_03262

private lemma abs_mul_real_sign (u : ℝ) : |u| * Real.sign u = u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [abs_of_neg hu, Real.sign_of_neg hu]; ring
  · simp
  · rw [abs_of_pos hu, Real.sign_of_pos hu, mul_one]

private lemma hasDerivAt_abs_ne_zero {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t|) (Real.sign u) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [Real.sign_of_neg hlt]; exact hasDerivAt_abs_neg hlt
  · rw [Real.sign_of_pos hgt]; exact hasDerivAt_abs_pos hgt

private lemma weighted_mean_eq_iff {n : ℕ} {μ : ℝ} {M x : Fin n → ℝ} (hM : 0 < ∑ i, M i) :
    ∑ i : Fin n, M i * (x i - μ) = 0 ↔ μ = (∑ i, M i * x i) / ∑ i, M i := by
  have hlin : (∑ i, M i * (x i - μ)) = (∑ i, M i * x i) - μ * ∑ i, M i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin, sub_eq_zero, eq_div_iff hM.ne', eq_comm]

private lemma weighted_sq_eq_iff {n : ℕ} {μ σ W : ℝ} {M x : Fin n → ℝ}
    (hσ : 0 < σ) (hW : 0 < W) (hM : ∀ i, 0 ≤ M i) :
    -W + (∑ i : Fin n, M i * (x i - μ) ^ 2) / σ ^ 2 = 0 ↔
      σ = √((1 / W) * ∑ i : Fin n, M i * (x i - μ) ^ 2) := by
  set S := ∑ i : Fin n, M i * (x i - μ) ^ 2
  have hS_nn : 0 ≤ (1 / W) * S :=
    mul_nonneg (one_div_nonneg.mpr hW.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hM i) (sq_nonneg _))
  constructor
  · intro h0
    have hsq : σ ^ 2 = (1 / W) * S := by field_simp [hσ.ne', hW.ne'] at h0 ⊢; linarith
    rw [← hsq, Real.sqrt_sq hσ.le]
  · intro hsqrt
    have hsq : σ ^ 2 = (1 / W) * S := by rw [hsqrt, Real.sq_sqrt hS_nn]
    field_simp [hσ.ne', hW.ne'] at hsq ⊢; linarith

/-! ### 1. Rademacher–Gamma generation and exponential power log-likelihood -/

section GenerationAndMLE

/-- Generative transformation $X = \mu + \sigma z y^{1/\alpha}$ mapping a Rademacher sign $z$ and
unit-scale Gamma draw $y \sim \mathrm{Gamma}(1/\alpha, 1)$ to an exponential power variate. -/
noncomputable def epGenerator (μ σ α z y : ℝ) : ℝ := μ + σ * z * y ^ α⁻¹

/-- Definitional unfolding of `epGenerator`. -/
theorem epGenerator_def : epGenerator = fun μ σ α z y : ℝ ↦ μ + σ * z * y ^ α⁻¹ := by rfl

@[simp, grind =]
theorem epGenerator_apply (μ σ α z y : ℝ) : epGenerator μ σ α z y = μ + σ * z * y ^ α⁻¹ := by rfl

/-- Independent Rademacher $Z$ and $Y \sim \mathrm{Gamma}(\alpha^{-1}, 1)$ variables generate
`generalizedNormalMeasure μ σ α` via `epGenerator` for $\sigma > 0$, $\alpha > 0$. -/
theorem hasLaw_epGenerator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z Y : Ω → ℝ}
    {μ σ α : ℝ} (hindep : IndepFun Z Y P) (hσ : 0 < σ) (hα : 0 < α)
    (hZ : HasLaw Z rademacherMeasure P) (hY : HasLaw Y (gammaMeasure α⁻¹ 1) P) :
    HasLaw (fun ω ↦ epGenerator μ σ α (Z ω) (Y ω)) (generalizedNormalMeasure μ σ α) P :=
  hindep.hasLaw_generalizedNormalMeasure hσ hα hZ hY

/-- Lebesgue PDF existence and a.e. identification with `generalizedNormalPDFReal μ σ α` for
`epGenerator` ($\sigma > 0$, $\alpha > 0$). -/
theorem pdf_epGenerator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z Y : Ω → ℝ}
    {μ σ α : ℝ} (hindep : IndepFun Z Y P) (hσ : 0 < σ) (hα : 0 < α)
    (hZ : HasLaw Z rademacherMeasure P) (hY : HasLaw Y (gammaMeasure α⁻¹ 1) P) :
    HasPDF (fun ω ↦ epGenerator μ σ α (Z ω) (Y ω)) P volume ∧
      (pdf (fun ω ↦ epGenerator μ σ α (Z ω) (Y ω)) P volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (generalizedNormalPDFReal μ σ α x)) := by
  have hlaw := hasLaw_epGenerator (μ := μ) hindep hσ hα hZ hY
  refine ⟨hasPDF_of_hasLaw_generalizedNormalMeasure hlaw, ?_⟩
  filter_upwards [pdf_eq_generalizedNormalPDF_of_hasLaw_generalizedNormalMeasure hlaw] with x hx
  rw [hx, generalizedNormalPDF_eq_ofReal]

/-- Laplace ($\alpha = 1$) law specialization of `epGenerator` for $\sigma > 0$. -/
theorem hasLaw_epGenerator_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z Y : Ω → ℝ}
    {μ σ : ℝ} (hindep : IndepFun Z Y P) (hσ : 0 < σ)
    (hZ : HasLaw Z rademacherMeasure P) (hY : HasLaw Y (gammaMeasure 1⁻¹ 1) P) :
    HasLaw (fun ω ↦ epGenerator μ σ 1 (Z ω) (Y ω)) (laplaceMeasure μ σ) P := by
  rw [← generalizedNormalMeasure_one]; exact hasLaw_epGenerator hindep hσ one_pos hZ hY

/-- Gaussian ($\alpha = 2$) law specialization of `epGenerator` for $\sigma > 0$. -/
theorem hasLaw_epGenerator_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z Y : Ω → ℝ}
    {μ σ : ℝ} (hindep : IndepFun Z Y P) (hσ : 0 < σ)
    (hZ : HasLaw Z rademacherMeasure P) (hY : HasLaw Y (gammaMeasure 2⁻¹ 1) P) :
    HasLaw (fun ω ↦ epGenerator μ σ 2 (Z ω) (Y ω)) (gaussianReal μ (σ ^ 2 / 2).toNNReal) P := by
  rw [← generalizedNormalMeasure_two hσ]; exact hasLaw_epGenerator hindep hσ two_pos hZ hY

/-- Explicit Laplace density formula for `generalizedNormalPDFReal μ σ 1` when $\sigma > 0$. -/
theorem generalizedNormalPDFReal_one {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    generalizedNormalPDFReal μ σ 1 x = (2 * σ)⁻¹ * Real.exp (-|x - μ| / σ) := by
  rw [generalizedNormalPDFReal_of_pos hσ one_pos]
  simp [abs_div, abs_of_pos hσ, neg_div, one_div]

/-- Explicit Gaussian density specialization for `generalizedNormalPDFReal μ σ 2` ($\sigma > 0$). -/
theorem generalizedNormalPDFReal_two {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    generalizedNormalPDFReal μ σ 2 x = gaussianPDFReal μ (σ ^ 2 / 2).toNNReal x := by
  have hv : ((σ ^ 2 / 2).toNNReal : ℝ) = σ ^ 2 / 2 := Real.coe_toNNReal _ (by positivity)
  rw [generalizedNormalPDFReal_of_pos hσ two_pos, gaussianPDFReal_def, hv]
  have hsqrt : √(2 * Real.pi * (σ ^ 2 / 2)) = σ * √Real.pi := by
    rw [show 2 * Real.pi * (σ ^ 2 / 2) = σ ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hexp : -|(x - μ) / σ| ^ (2 : ℝ) = -(x - μ) ^ 2 / (2 * (σ ^ 2 / 2)) := by
    rw [Real.rpow_two, sq_abs]; field_simp
  rw [← one_div, Real.Gamma_one_half_eq, hsqrt, hexp]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

/-- Single-observation log-density identity for the exponential power distribution. -/
theorem log_generalizedNormalPDFReal {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    Real.log (generalizedNormalPDFReal μ σ α x) =
      Real.log (α / (2 * σ * Real.Gamma α⁻¹)) - (|x - μ| / σ) ^ α := by
  have hΓ : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  have hcoef : 0 < α / (2 * σ * Real.Gamma α⁻¹) := by positivity
  rw [generalizedNormalPDFReal_of_pos hσ hα,
    Real.log_mul hcoef.ne' (Real.exp_pos _).ne', Real.log_exp, abs_div, abs_of_pos hσ,
    ← sub_eq_add_neg]

/-- Sample log-likelihood identity for `generalizedNormalPDFReal μ σ α` ($\sigma > 0$,
$\alpha > 0$). -/
theorem distortedLogLikelihood_zero_generalizedNormalPDFReal {n : ℕ} {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) (x : Fin n → ℝ) :
    distortedLogLikelihood 0 (generalizedNormalPDFReal μ σ α) x =
      (n : ℝ) * Real.log (α / (2 * σ * Real.Gamma α⁻¹)) -
        ∑ i : Fin n, (|x i - μ| / σ) ^ α := by
  rw [distortedLogLikelihood_zero]
  simp_rw [log_generalizedNormalPDFReal hσ hα μ, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Common MLE weight function $m(\alpha, \mu, \sigma, x) = \alpha (|x - \mu| / \sigma)^{\alpha-2}$.
-/
noncomputable def epMLEWeight (α μ σ x : ℝ) : ℝ := α * (|x - μ| / σ) ^ (α - 2)

/-- Definitional unfolding of `epMLEWeight`. -/
theorem epMLEWeight_def : epMLEWeight = fun α μ σ x : ℝ ↦ α * (|x - μ| / σ) ^ (α - 2) := by rfl

@[simp, grind =]
theorem epMLEWeight_apply (α μ σ x : ℝ) : epMLEWeight α μ σ x = α * (|x - μ| / σ) ^ (α - 2) := by
  rfl

/-- Strict positivity of `epMLEWeight α μ σ x` for $\sigma > 0$, $\alpha > 0$, and $x \ne \mu$. -/
theorem epMLEWeight_pos {α μ σ x : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) :
    0 < epMLEWeight α μ σ x :=
  mul_pos hα (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hσ) _)

/-- At Gaussian shape $\alpha = 2$, `epMLEWeight 2 μ σ x = 2`. -/
theorem epMLEWeight_two (μ σ x : ℝ) : epMLEWeight 2 μ σ x = 2 := by simp [epMLEWeight_apply]

/-- Derivative of `Real.log (generalizedNormalPDFReal · σ α x)` with respect to $\mu$ ($\sigma > 0$,
$\alpha > 0$, $x \ne \mu$). -/
theorem hasDerivAt_log_generalizedNormalPDFReal_loc {μ σ α x : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) :
    HasDerivAt (fun m ↦ Real.log (generalizedNormalPDFReal m σ α x))
      ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) μ := by
  have hsub : x - μ ≠ 0 := sub_ne_zero.mpr hx
  have hpos : 0 < |x - μ| / σ := div_pos (abs_pos.mpr hsub) hσ
  have h1 : HasDerivAt (fun m : ℝ ↦ |x - m| / σ) (Real.sign (x - μ) * (-1) / σ) μ :=
    ((hasDerivAt_abs_ne_zero hsub).comp μ (by simpa using (hasDerivAt_id μ).const_sub x)).div_const
      σ
  have h2 := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')).comp μ h1).const_sub
    (Real.log (α / (2 * σ * Real.Gamma α⁻¹)))
  rw [show -(α * (|x - μ| / σ) ^ (α - 1) * (Real.sign (x - μ) * (-1) / σ)) =
      (α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) by ring] at h2
  exact h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun m ↦ log_generalizedNormalPDFReal hσ hα m x)

/-- Weight-factorized form of the location log-score for $\sigma > 0$ and $x \ne \mu$. -/
theorem loc_logScore_eq_epMLEWeight {μ σ α x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    (α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) =
      epMLEWeight α μ σ x * (x - μ) / σ ^ 2 := by
  have hpos : 0 < |x - μ| / σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hσ
  have hrpow : (|x - μ| / σ) ^ (α - 1) = (|x - μ| / σ) ^ (α - 2) * (|x - μ| / σ) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  rw [epMLEWeight_apply, hrpow]
  calc
    (α / σ) * ((|x - μ| / σ) ^ (α - 2) * (|x - μ| / σ)) * Real.sign (x - μ) =
        α * (|x - μ| / σ) ^ (α - 2) * (|x - μ| * Real.sign (x - μ)) / σ ^ 2 := by ring
    _ = α * (|x - μ| / σ) ^ (α - 2) * (x - μ) / σ ^ 2 := by rw [abs_mul_real_sign]

/-- Derivative of `Real.log (generalizedNormalPDFReal μ · α x)` with respect to $\sigma > 0$ for
$\alpha > 0$ and all $x \in \mathbb{R}$ (including $x = \mu$). -/
theorem hasDerivAt_log_generalizedNormalPDFReal_scale {μ σ α x : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) :
    HasDerivAt (fun s ↦ Real.log (generalizedNormalPDFReal μ s α x))
      (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α) σ := by
  have hΓ : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  have h := ((Real.hasDerivAt_log hσ.ne').const_sub (Real.log (α / (2 * Real.Gamma α⁻¹)))).sub
    ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hσ.ne')).const_mul (|x - μ| ^ α))
  have hval : -σ⁻¹ - |x - μ| ^ α * (-α * σ ^ (-α - 1)) =
      -1 / σ + (α / σ) * (|x - μ| / σ) ^ α := by
    have hpow : σ ^ (-α - 1) = (σ ^ α)⁻¹ / σ := by
      rw [sub_eq_add_neg, Real.rpow_add hσ, Real.rpow_neg hσ.le, Real.rpow_neg_one, div_eq_mul_inv]
    rw [Real.div_rpow (abs_nonneg _) hσ.le, hpow]; ring
  rw [hval] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with s hs
  have hcoef : 0 < α / (2 * Real.Gamma α⁻¹) := by positivity
  change Real.log (generalizedNormalPDFReal μ s α x) =
    Real.log (α / (2 * Real.Gamma α⁻¹)) - Real.log s - |x - μ| ^ α * s ^ (-α)
  rw [log_generalizedNormalPDFReal hs hα μ x,
    show α / (2 * s * Real.Gamma α⁻¹) = (α / (2 * Real.Gamma α⁻¹)) / s by ring,
    Real.log_div hcoef.ne' hs.ne', Real.div_rpow (abs_nonneg _) hs.le,
    Real.rpow_neg hs.le]; ring

/-- Weight-factorized form of the scale log-score for $\sigma > 0$ and $x \ne \mu$. -/
theorem scale_logScore_eq_epMLEWeight {μ σ α x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    -1 / σ + (α / σ) * (|x - μ| / σ) ^ α =
      (-1 + epMLEWeight α μ σ x * (x - μ) ^ 2 / σ ^ 2) / σ := by
  have hpos : 0 < |x - μ| / σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hσ
  have hrpow : (|x - μ| / σ) ^ α = (|x - μ| / σ) ^ (α - 2) * ((x - μ) / σ) ^ 2 := by
    conv_lhs => rw [show α = (α - 2) + 2 by ring]
    rw [Real.rpow_add hpos, Real.rpow_two, div_pow, sq_abs, div_pow]
  rw [epMLEWeight_apply, hrpow]; field_simp [hσ.ne']

/-- Derivative of `Real.log (generalizedNormalPDFReal μ σ · x)` with respect to $\alpha > 0$ for
$\sigma > 0$ and $x \ne \mu$. -/
theorem hasDerivAt_log_generalizedNormalPDFReal_shape {μ σ α x : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) :
    HasDerivAt (fun a ↦ Real.log (generalizedNormalPDFReal μ σ a x))
      (1 / α + Real.digamma α⁻¹ / α ^ 2 -
        (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ)) α := by
  have hpos : 0 < |x - μ| / σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hσ
  have hpoles : ∀ m : ℕ, α⁻¹ ≠ -(m : ℝ) := fun m _ ↦ by
    linarith [inv_pos.mpr hα, neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)]
  have hΓd : HasDerivAt (fun a : ℝ ↦ Real.log (Real.Gamma a⁻¹))
      (Real.digamma α⁻¹ * -(α ^ 2)⁻¹) α :=
    (Real.hasDerivAt_log_Gamma hpoles).comp α (hasDerivAt_inv hα.ne')
  have h := (((Real.hasDerivAt_log hα.ne').sub_const (Real.log (2 * σ))).sub hΓd).sub
    (Real.hasStrictDerivAt_const_rpow hpos α).hasDerivAt
  rw [show α⁻¹ - Real.digamma α⁻¹ * -(α ^ 2)⁻¹ - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ) =
      1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ) by ring] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hα] with a ha
  have hΓ : 0 < Real.Gamma a⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr ha)
  have h2σ : 0 < 2 * σ := by positivity
  change Real.log (generalizedNormalPDFReal μ σ a x) =
    Real.log a - Real.log (2 * σ) - Real.log (Real.Gamma a⁻¹) - (|x - μ| / σ) ^ a
  rw [log_generalizedNormalPDFReal hσ ha μ x,
    Real.log_div ha.ne' (mul_pos h2σ hΓ).ne', Real.log_mul h2σ.ne' hΓ.ne']; ring

/-- Weight-factorized form of the shape log-score ($\sigma > 0$, $\alpha > 0$, $x \ne \mu$). -/
theorem shape_logScore_eq_epMLEWeight {μ σ α x : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) :
    1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ) =
      (1 + Real.digamma α⁻¹ / α) / α -
        (epMLEWeight α μ σ x / α) * ((x - μ) / σ) ^ 2 * Real.log (|x - μ| / σ) := by
  have hpos : 0 < |x - μ| / σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hσ
  have hrpow : (|x - μ| / σ) ^ α = (|x - μ| / σ) ^ (α - 2) * ((x - μ) / σ) ^ 2 := by
    conv_lhs => rw [show α = (α - 2) + 2 by ring]
    rw [Real.rpow_add hpos, Real.rpow_two, div_pow, sq_abs, div_pow]
  rw [epMLEWeight_apply, hrpow]; field_simp [hα.ne']

/-- Exact equivalence between vanishing of the sample location log-likelihood derivative and the
MLE fixed-point location equation ($n \ge 1$, $\sigma > 0$, $\alpha > 0$, $\forall i, x_i \ne \mu$).
-/
theorem deriv_sampleLogLikelihood_loc_eq_zero_iff {n : ℕ} {μ σ α : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hx : ∀ i, x i ≠ μ) :
    deriv (fun m ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal m σ α) x) μ = 0 ↔
      μ = (∑ i : Fin n, epMLEWeight α μ σ (x i) * x i) /
        ∑ i : Fin n, epMLEWeight α μ σ (x i) := by
  have hd : HasDerivAt (fun m ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal m σ α) x)
      (∑ i : Fin n, epMLEWeight α μ σ (x i) * (x i - μ) / σ ^ 2) μ := by
    simp only [distortedLogLikelihood_zero]
    exact HasDerivAt.fun_sum fun i _ ↦ by
      rw [← loc_logScore_eq_epMLEWeight hσ (hx i)]
      exact hasDerivAt_log_generalizedNormalPDFReal_loc hσ hα (hx i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; Finset.univ_nonempty
  have hden : 0 < ∑ i : Fin n, epMLEWeight α μ σ (x i) :=
    Finset.sum_pos (fun i _ ↦ epMLEWeight_pos hσ hα (hx i)) hne
  rw [hd.deriv, ← Finset.sum_div, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hσ.ne'),
    weighted_mean_eq_iff hden]

/-- Exact equivalence between vanishing of the sample scale log-likelihood derivative and the MLE
fixed-point scale equation ($n \ge 1$, $\sigma > 0$, $\alpha > 0$, $\forall i, x_i \ne \mu$). -/
theorem deriv_sampleLogLikelihood_scale_eq_zero_iff {n : ℕ} {μ σ α : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hx : ∀ i, x i ≠ μ) :
    deriv (fun s ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal μ s α) x) σ = 0 ↔
      σ = √((1 / (n : ℝ)) * ∑ i : Fin n, epMLEWeight α μ σ (x i) * (x i - μ) ^ 2) := by
  have hd : HasDerivAt (fun s ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal μ s α) x)
      (∑ i : Fin n, (-1 + epMLEWeight α μ σ (x i) * (x i - μ) ^ 2 / σ ^ 2) / σ) σ := by
    simp only [distortedLogLikelihood_zero]
    exact HasDerivAt.fun_sum fun i _ ↦ by
      rw [← scale_logScore_eq_epMLEWeight hσ (hx i)]
      exact hasDerivAt_log_generalizedNormalPDFReal_scale hσ hα
  rw [hd.deriv, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one, ← Finset.sum_div, div_eq_zero_iff,
    or_iff_left hσ.ne',
    weighted_sq_eq_iff hσ (Nat.cast_pos.mpr hn) fun i ↦ (epMLEWeight_pos hσ hα (hx i)).le]

/-- Unconditional digamma-linear equivalence for vanishing of the sample shape log-likelihood
derivative ($n \ge 1$, $\sigma > 0$, $\alpha > 0$, $\forall i, x_i \ne \mu$). -/
theorem deriv_sampleLogLikelihood_shape_eq_zero_iff {n : ℕ} {μ σ α : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hx : ∀ i, x i ≠ μ) :
    deriv (fun a ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal μ σ a) x) α = 0 ↔
      (1 + Real.digamma α⁻¹ / α) / α =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          (epMLEWeight α μ σ (x i) / α) * ((x i - μ) / σ) ^ 2 * Real.log (|x i - μ| / σ) := by
  have hd : HasDerivAt (fun a ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal μ σ a) x)
      (∑ i : Fin n, ((1 + Real.digamma α⁻¹ / α) / α -
        (epMLEWeight α μ σ (x i) / α) * ((x i - μ) / σ) ^ 2 * Real.log (|x i - μ| / σ))) α := by
    simp only [distortedLogLikelihood_zero]
    exact HasDerivAt.fun_sum fun i _ ↦ by
      rw [← shape_logScore_eq_epMLEWeight hσ hα (hx i)]
      exact hasDerivAt_log_generalizedNormalPDFReal_shape hσ hα (hx i)
  rw [hd.deriv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_eq_zero]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  set L := ∑ i : Fin n,
    (epMLEWeight α μ σ (x i) / α) * ((x i - μ) / σ) ^ 2 * Real.log (|x i - μ| / σ)
  generalize Real.digamma α⁻¹ = d
  constructor <;> intro h <;> (field_simp [hn_ne, hα.ne'] at h ⊢; linarith)

/-- Reciprocal fixed-point form of the MLE shape estimating equation under guarded non-vanishing
denominators `1 + Real.digamma α⁻¹ / α ≠ 0` and non-vanishing weighted log-moment sum. -/
theorem deriv_sampleLogLikelihood_shape_eq_zero_iff_inv {n : ℕ} {μ σ α : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hx : ∀ i, x i ≠ μ)
    (hψ : 1 + Real.digamma α⁻¹ / α ≠ 0)
    (hsum : ∑ i : Fin n,
      (epMLEWeight α μ σ (x i) / α) * ((x i - μ) / σ) ^ 2 * Real.log (|x i - μ| / σ) ≠ 0) :
    deriv (fun a ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal μ σ a) x) α = 0 ↔
      α = (∑ i : Fin n,
        ((n : ℝ) * (1 + Real.digamma α⁻¹ / α))⁻¹ *
          ((epMLEWeight α μ σ (x i) / α) * ((x i - μ) / σ) ^ 2 *
            Real.log (|x i - μ| / σ)))⁻¹ := by
  rw [deriv_sampleLogLikelihood_shape_eq_zero_iff hn hσ hα hx, ← Finset.mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  set L := ∑ i : Fin n,
    (epMLEWeight α μ σ (x i) / α) * ((x i - μ) / σ) ^ 2 * Real.log (|x i - μ| / σ)
  have hprod_ne : ((n : ℝ) * (1 + Real.digamma α⁻¹ / α))⁻¹ * L ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero hn_ne hψ)) hsum
  conv_rhs => rw [inv_eq_one_div]
  rw [eq_div_iff hprod_ne]
  generalize hψ_val : Real.digamma α⁻¹ = d at hψ ⊢
  have hαd : α + d ≠ 0 := fun h0 ↦ hψ (by field_simp [hα.ne']; linarith)
  constructor <;> intro h <;> (field_simp [hn_ne, hψ, hαd, hα.ne', hsum] at h ⊢; linarith)

/-- Gaussian ($\alpha = 2$) specialization of the location MLE equation to the sample mean. -/
theorem deriv_sampleLogLikelihood_loc_two_eq_zero_iff {n : ℕ} {μ σ : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hx : ∀ i, x i ≠ μ) :
    deriv (fun m ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal m σ 2) x) μ = 0 ↔
      μ = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [deriv_sampleLogLikelihood_loc_eq_zero_iff hn hσ two_pos hx]
  simp only [epMLEWeight_two, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  constructor <;> intro h <;> (rw [h]; field_simp [hn_ne])

/-- Gaussian ($\alpha = 2$) specialization of the scale MLE equation to
$\hat{\sigma} = \sqrt{\frac{2}{n}\sum_i (x_i - \hat{\mu})^2}$. -/
theorem deriv_sampleLogLikelihood_scale_two_eq_zero_iff {n : ℕ} {μ σ : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hx : ∀ i, x i ≠ μ) :
    deriv (fun s ↦ distortedLogLikelihood 0 (generalizedNormalPDFReal μ s 2) x) σ = 0 ↔
      σ = √((2 / (n : ℝ)) * ∑ i : Fin n, (x i - μ) ^ 2) := by
  rw [deriv_sampleLogLikelihood_scale_eq_zero_iff hn hσ two_pos hx]
  simp only [epMLEWeight_two, ← Finset.mul_sum]
  rw [show (1 / (n : ℝ)) * (2 * ∑ i : Fin n, (x i - μ) ^ 2) =
      (2 / (n : ℝ)) * ∑ i : Fin n, (x i - μ) ^ 2 by ring]

end GenerationAndMLE

/-! ### 2. Exponential power score functions and Huber's M-functions -/

section HuberAndEPScores

/-- Magnitude score function $S(\alpha, y) = \alpha |y|^{\alpha - 1}$. -/
noncomputable def epScoreMag (α y : ℝ) : ℝ := α * |y| ^ (α - 1)

/-- Definitional unfolding of `epScoreMag`. -/
theorem epScoreMag_def : epScoreMag = fun α y : ℝ ↦ α * |y| ^ (α - 1) := by rfl

@[simp, grind =]
theorem epScoreMag_apply (α y : ℝ) : epScoreMag α y = α * |y| ^ (α - 1) := by rfl

/-- Nonnegativity of `epScoreMag α y` when $\alpha \ge 0$. -/
theorem epScoreMag_nonneg {α : ℝ} (hα : 0 ≤ α) (y : ℝ) : 0 ≤ epScoreMag α y :=
  mul_nonneg hα (Real.rpow_nonneg (abs_nonneg y) _)

/-- Strict positivity of `epScoreMag α y` when $\alpha > 0$ and $y \ne 0$. -/
theorem epScoreMag_pos {α y : ℝ} (hα : 0 < α) (hy : y ≠ 0) : 0 < epScoreMag α y :=
  mul_pos hα (Real.rpow_pos_of_pos (abs_pos.mpr hy) _)

/-- Factorization $S(\alpha, y) = m(\alpha, 0, 1, y) |y|$ for $y \ne 0$. -/
theorem epScoreMag_eq_epMLEWeight_mul_abs {α y : ℝ} (hy : y ≠ 0) :
    epScoreMag α y = epMLEWeight α 0 1 y * |y| := by
  rw [epScoreMag_apply, epMLEWeight_apply, sub_zero, div_one, mul_assoc,
    ← Real.rpow_add_one (abs_ne_zero.mpr hy)]
  congr 2; ring

/-- Standardized residual factorization $S(\alpha, (x - \mu)/\sigma) = m(\alpha, \mu, \sigma, x)
\cdot |(x - \mu)/\sigma|$ for $\sigma > 0$ and $x \ne \mu$. -/
theorem epScoreMag_standardized_eq_epMLEWeight {α μ σ x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    epScoreMag α ((x - μ) / σ) = epMLEWeight α μ σ x * |(x - μ) / σ| := by
  have hy : (x - μ) / σ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx) hσ.ne'
  rw [epScoreMag_eq_epMLEWeight_mul_abs hy, epMLEWeight_apply, epMLEWeight_apply, sub_zero,
    div_one, abs_div, abs_of_pos hσ]

/-- Signed exponential power score $S_{\pm}(\alpha, y) = \alpha |y|^{\alpha - 1} \mathrm{sign}(y)$.
-/
noncomputable def epSignedScore (α y : ℝ) : ℝ := α * |y| ^ (α - 1) * Real.sign y

/-- Definitional unfolding of `epSignedScore`. -/
theorem epSignedScore_def : epSignedScore = fun α y : ℝ ↦ α * |y| ^ (α - 1) * Real.sign y := by rfl

@[simp, grind =]
theorem epSignedScore_apply (α y : ℝ) : epSignedScore α y = α * |y| ^ (α - 1) * Real.sign y := by
  rfl

/-- Oddness of `epSignedScore α`. -/
theorem epSignedScore_neg (α y : ℝ) : epSignedScore α (-y) = -epSignedScore α y := by
  rw [epSignedScore_apply, epSignedScore_apply, abs_neg, Real.sign_neg]; ring

/-- Derivative of $y \mapsto |y|^\alpha$ away from $y = 0$ equals `epSignedScore α y`. -/
theorem hasDerivAt_abs_rpow_ne_zero {α y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ α) (epSignedScore α y) y := by
  rw [epSignedScore_apply]
  exact (Real.hasDerivAt_rpow_const (p := α) (Or.inl (abs_ne_zero.mpr hy))).comp y
    (hasDerivAt_abs_ne_zero hy)

/-- Huber's M-objective $\rho_r(y) = y^2$ for $|y| \le r$ and $2 r |y| - r^2$ for $|y| > r$. -/
noncomputable def huberObjective (r y : ℝ) : ℝ :=
  if |y| ≤ r then y ^ 2 else 2 * r * |y| - r ^ 2

/-- Definitional unfolding of `huberObjective`. -/
theorem huberObjective_def :
    huberObjective = fun r y : ℝ ↦ if |y| ≤ r then y ^ 2 else 2 * r * |y| - r ^ 2 := by rfl

@[simp, grind =]
theorem huberObjective_apply (r y : ℝ) :
    huberObjective r y = if |y| ≤ r then y ^ 2 else 2 * r * |y| - r ^ 2 := by rfl

/-- Evenness of `huberObjective r`. -/
theorem huberObjective_neg (r y : ℝ) : huberObjective r (-y) = huberObjective r y := by
  simp [huberObjective_apply]

/-- Huber's score function $S^H_r(y) = y$ for $|y| \le r$ and $\mathrm{sign}(y) r$ for $|y| > r$. -/
noncomputable def huberScore (r y : ℝ) : ℝ := if |y| ≤ r then y else Real.sign y * r

/-- Definitional unfolding of `huberScore`. -/
theorem huberScore_def :
    huberScore = fun r y : ℝ ↦ if |y| ≤ r then y else Real.sign y * r := by rfl

@[simp, grind =]
theorem huberScore_apply (r y : ℝ) :
    huberScore r y = if |y| ≤ r then y else Real.sign y * r := by rfl

/-- Oddness of `huberScore r`. -/
theorem huberScore_neg (r y : ℝ) : huberScore r (-y) = -huberScore r y := by
  rw [huberScore_apply, huberScore_apply, abs_neg]
  split_ifs
  · rfl
  · rw [Real.sign_neg, neg_mul]

/-- Boundedness $|S^H_r(y)| \le r$ for all $y \in \mathbb{R}$ when $r \ge 0$. -/
theorem abs_huberScore_le {r : ℝ} (hr : 0 ≤ r) (y : ℝ) : |huberScore r y| ≤ r := by
  rw [huberScore_apply]
  split_ifs with h
  · exact h
  · have hy : y ≠ 0 := fun hy0 ↦ h (by simp [hy0, hr])
    rw [abs_mul, abs_of_nonneg hr]
    rcases Real.sign_apply_eq_of_ne_zero y hy with hs | hs <;> simp [hs]

/-- Monotonicity of `huberScore r` on $\mathbb{R}$ when $r \ge 0$. -/
theorem monotone_huberScore {r : ℝ} (hr : 0 ≤ r) : Monotone (huberScore r) := by
  intro x y hxy
  simp only [huberScore_apply]
  split_ifs with hx hy hy
  · exact hxy
  · have hy_gt : r < y := lt_of_not_ge fun hle ↦
      hy (abs_le.mpr ⟨by linarith [(abs_le.mp hx).1], hle⟩)
    rw [Real.sign_of_pos (by linarith), one_mul]; exact (abs_le.mp hx).2
  · have hx_lt : x < -r := lt_of_not_ge fun hge ↦
      hx (abs_le.mpr ⟨hge, by linarith [(abs_le.mp hy).2]⟩)
    rw [Real.sign_of_neg (by linarith), neg_one_mul]; exact (abs_le.mp hy).1
  · rcases lt_or_ge x 0 with hx0 | hx0
    · rw [Real.sign_of_neg hx0, neg_one_mul]
      rcases lt_trichotomy y 0 with hy0 | rfl | hy0
      · rw [Real.sign_of_neg hy0, neg_one_mul]
      · exact False.elim (hy (by simp [hr]))
      · rw [Real.sign_of_pos hy0, one_mul]; linarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx0 fun h0 ↦ hx (by simp [← h0, hr])
      rw [Real.sign_of_pos hx_pos, Real.sign_of_pos (lt_of_lt_of_le hx_pos hxy)]

private lemma hasDerivAt_huberObjective_at_r {r : ℝ} (hr : 0 < r) :
    HasDerivAt (huberObjective r) (2 * r) r := by
  have hleft : HasDerivWithinAt (huberObjective r) (2 * r) (Iic r) r := by
    have hquad : HasDerivWithinAt (fun z : ℝ ↦ z ^ 2) (2 * r) (Iic r) r := by
      simpa using ((hasDerivAt_pow 2 r).hasDerivWithinAt (s := Iic r))
    refine hquad.congr_of_eventuallyEq ?_ (by simp [huberObjective_apply, abs_of_pos hr])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : -r < r)),
      self_mem_nhdsWithin] with z hz1 hz2
    rw [huberObjective_apply, ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨hz1.le, hz2⟩) h]
  have hright : HasDerivWithinAt (huberObjective r) (2 * r) (Ici r) r := by
    have hlin : HasDerivWithinAt (fun z : ℝ ↦ 2 * r * z - r ^ 2) (2 * r) (Ici r) r := by
      simpa using (((hasDerivAt_id' r).const_mul (2 * r)).sub_const (r ^ 2)).hasDerivWithinAt
    refine hlin.congr (fun z hz ↦ ?_) (by simp [huberObjective_apply, abs_of_pos hr]; ring)
    rcases eq_or_lt_of_le hz with rfl | hgt
    · simp [huberObjective_apply, abs_of_pos hr]; ring
    · have hz_pos : 0 < z := lt_trans hr hgt
      have habs : ¬ |z| ≤ r := not_le.mpr (by rwa [abs_of_pos hz_pos])
      rw [huberObjective_apply, ite_eq_right_iff.mpr fun h ↦ absurd h habs, abs_of_pos hz_pos]
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- Exact derivative $\frac{\mathrm{d}}{\mathrm{d}y} \rho_r(y) = 2 S^H_r(y)$ for all
$y \in \mathbb{R}$ (including the breakpoints $y = \pm r$) when $r > 0$. -/
theorem hasDerivAt_huberObjective {r : ℝ} (hr : 0 < r) (y : ℝ) :
    HasDerivAt (huberObjective r) (2 * huberScore r y) y := by
  rcases lt_trichotomy (|y|) r with hlt | heq | hgt
  · rw [huberScore_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    have hquad : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    refine hquad.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2] with z hz
    rw [huberObjective_apply, ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨hz.1.le, hz.2.le⟩) h]
  · rcases (abs_eq hr.le).mp heq with rfl | rfl
    · simp only [huberScore_apply, abs_of_pos hr, le_refl, ite_true]
      exact hasDerivAt_huberObjective_at_r hr
    · simp only [huberScore_apply, abs_neg, abs_of_pos hr, le_refl, ite_true, mul_neg]
      have hr_at : HasDerivAt (huberObjective r) (2 * r) (- -r) := by
        simpa using hasDerivAt_huberObjective_at_r hr
      have hcomp := hr_at.comp (-r) (hasDerivAt_neg (-r))
      simp only [mul_neg, mul_one] at hcomp
      rwa [show huberObjective r ∘ Neg.neg = huberObjective r by
        ext z; exact huberObjective_neg r z] at hcomp
  · rw [huberScore_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
    rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans hr hgt)) with hy_neg | hy_pos
    · have hy_lt : y < -r := by rw [abs_of_neg hy_neg] at hgt; linarith
      rw [Real.sign_of_neg hy_neg]
      have hlin : HasDerivAt (fun z : ℝ ↦ -2 * r * z - r ^ 2) (2 * (-1 * r)) y := by
        simpa [show -2 * r * 1 = 2 * (-1 * r) by ring] using
          ((hasDerivAt_id' y).const_mul (-2 * r)).sub_const (r ^ 2)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hy_lt] with z (hz : z < -r)
      have hz_neg : z < 0 := by linarith
      have hz_abs : ¬ |z| ≤ r := not_le.mpr (by rw [abs_of_neg hz_neg]; linarith)
      rw [huberObjective_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hz_abs, abs_of_neg hz_neg]
      ring
    · have hy_gt : r < y := by rwa [abs_of_pos hy_pos] at hgt
      rw [Real.sign_of_pos hy_pos]
      have hlin : HasDerivAt (fun z : ℝ ↦ 2 * r * z - r ^ 2) (2 * (1 * r)) y := by
        simpa using ((hasDerivAt_id' y).const_mul (2 * r)).sub_const (r ^ 2)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hy_gt] with z (hz : r < z)
      have hz_pos : 0 < z := lt_trans hr hz
      have hz_abs : ¬ |z| ≤ r := not_le.mpr (by rwa [abs_of_pos hz_pos])
      rw [huberObjective_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hz_abs, abs_of_pos hz_pos]

/-- Global convexity of `huberObjective r` on $\mathbb{R}$ for $r \ge 0$. -/
theorem convexOn_huberObjective {r : ℝ} (hr : 0 ≤ r) : ConvexOn ℝ univ (huberObjective r) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · have hzero : huberObjective 0 = fun _ ↦ 0 := by
      ext y; rw [huberObjective_apply]; split_ifs with h
      · simp [abs_nonpos_iff.mp h]
      · ring
    rw [hzero]; exact convexOn_const 0 convex_univ
  · refine Monotone.convexOn_univ_of_deriv
      (fun y ↦ (hasDerivAt_huberObjective hpos y).differentiableAt) ?_
    rw [show deriv (huberObjective r) = fun y ↦ 2 * huberScore r y by
      ext y; exact (hasDerivAt_huberObjective hpos y).deriv]
    exact fun x y hxy ↦ mul_le_mul_of_nonneg_left (monotone_huberScore hr hxy) (by norm_num)

/-- On $|y| \le r$, `2 * huberScore r y` coincides with the Gaussian signed score
`epSignedScore 2 y`. -/
theorem two_mul_huberScore_eq_epSignedScore_two {r y : ℝ} (hy : |y| ≤ r) :
    2 * huberScore r y = epSignedScore 2 y := by
  rw [huberScore_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h, epSignedScore_apply]
  norm_num [Real.rpow_one]; rw [mul_assoc, abs_mul_real_sign]

/-- On $|y| > r$, `2 * huberScore r y` coincides with the scaled Laplace signed score
`2 * r * epSignedScore 1 y`. -/
theorem two_mul_huberScore_eq_epSignedScore_one {r y : ℝ} (hy : r < |y|) :
    2 * huberScore r y = 2 * r * epSignedScore 1 y := by
  rw [huberScore_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy.not_ge, epSignedScore_apply]
  norm_num; ring

end HuberAndEPScores

/-! ### 3. Piecewise three-region combined scores and estimating equations -/

section CombinedScores

/-- Three-region sample index partition of `Fin n` across $(-\infty, -k)$, $[-k, t]$, $(t, \infty)$.
-/
noncomputable def epRegion {n : ℕ} (k t μ σ : ℝ) (x : Fin n → ℝ) : Fin 3 → Finset (Fin n)
  | ⟨0, _⟩ => Finset.univ.filter fun i ↦ (x i - μ) / σ < -k
  | ⟨1, _⟩ => Finset.univ.filter fun i ↦ -k ≤ (x i - μ) / σ ∧ (x i - μ) / σ ≤ t
  | ⟨2, _⟩ => Finset.univ.filter fun i ↦ t < (x i - μ) / σ

/-- Definitional unfolding of `epRegion`. -/
theorem epRegion_def {n : ℕ} (k t μ σ : ℝ) (x : Fin n → ℝ) :
    epRegion k t μ σ x 0 = (Finset.univ.filter fun i ↦ (x i - μ) / σ < -k) ∧
      epRegion k t μ σ x 1 =
        (Finset.univ.filter fun i ↦ -k ≤ (x i - μ) / σ ∧ (x i - μ) / σ ≤ t) ∧
      epRegion k t μ σ x 2 = (Finset.univ.filter fun i ↦ t < (x i - μ) / σ) := by
  exact ⟨rfl, rfl, rfl⟩

@[simp, grind =]
theorem epRegion_zero {n : ℕ} (k t μ σ : ℝ) (x : Fin n → ℝ) :
    epRegion k t μ σ x 0 = Finset.univ.filter fun i ↦ (x i - μ) / σ < -k := by rfl

@[simp, grind =]
theorem epRegion_one {n : ℕ} (k t μ σ : ℝ) (x : Fin n → ℝ) :
    epRegion k t μ σ x 1 =
      Finset.univ.filter fun i ↦ -k ≤ (x i - μ) / σ ∧ (x i - μ) / σ ≤ t := by rfl

@[simp, grind =]
theorem epRegion_two {n : ℕ} (k t μ σ : ℝ) (x : Fin n → ℝ) :
    epRegion k t μ σ x 2 = Finset.univ.filter fun i ↦ t < (x i - μ) / σ := by rfl

/-- Partition sum identity across `epRegion` whenever $-k \le t$. -/
theorem sum_epRegion {n : ℕ} {k t : ℝ} (hkt : -k ≤ t) (μ σ : ℝ) (x : Fin n → ℝ) (F : Fin n → ℝ) :
    ∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j, F i = ∑ i : Fin n, F i := by
  rw [Fin.sum_univ_three]
  have h01 : Disjoint (epRegion k t μ σ x 0) (epRegion k t μ σ x 1) :=
    Finset.disjoint_left.mpr fun i h0 h1 ↦ by
      simp only [epRegion_zero, epRegion_one, Finset.mem_filter] at h0 h1; linarith
  have h012 : Disjoint (epRegion k t μ σ x 0 ∪ epRegion k t μ σ x 1) (epRegion k t μ σ x 2) :=
    Finset.disjoint_left.mpr fun i h01 h2 ↦ by
      simp only [epRegion_zero, epRegion_one, epRegion_two, Finset.mem_union,
        Finset.mem_filter] at h01 h2
      rcases h01 with h0 | h1 <;> linarith
  rw [← Finset.sum_union h01, ← Finset.sum_union h012]
  congr 1; ext i
  simp only [epRegion_zero, epRegion_one, epRegion_two, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  rcases lt_or_ge ((x i - μ) / σ) (-k) with hlt | hge
  · exact Or.inl (Or.inl hlt)
  · exact (le_or_gt ((x i - μ) / σ) t).imp (Or.inr ⟨hge, ·⟩) id

/-- Sample-size conservation $\sum_{j = 1}^3 n_j = n$ across `epRegion` whenever $-k \le t$. -/
theorem sum_card_epRegion {n : ℕ} {k t : ℝ} (hkt : -k ≤ t) (μ σ : ℝ) (x : Fin n → ℝ) :
    ∑ j : Fin 3, (epRegion k t μ σ x j).card = n := by
  have h := sum_epRegion hkt μ σ x fun _ ↦ (1 : ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-- Piecewise three-region exponential power score $S^*(y)$. -/
noncomputable def combinedEPScore (k t α₁ α₂ α₃ y : ℝ) : ℝ :=
  if y < -k then epScoreMag α₁ y else if y ≤ t then epScoreMag α₂ y else epScoreMag α₃ y

/-- Definitional unfolding of `combinedEPScore`. -/
theorem combinedEPScore_def :
    combinedEPScore = fun k t α₁ α₂ α₃ y : ℝ ↦
      if y < -k then epScoreMag α₁ y else if y ≤ t then epScoreMag α₂ y else epScoreMag α₃ y := by
  rfl

@[simp, grind =]
theorem combinedEPScore_apply (k t α₁ α₂ α₃ y : ℝ) :
    combinedEPScore k t α₁ α₂ α₃ y =
      if y < -k then epScoreMag α₁ y else if y ≤ t then epScoreMag α₂ y else epScoreMag α₃ y := by
  rfl

/-- Homogeneous shape reduction `combinedEPScore k t α α α y = epScoreMag α y`. -/
theorem combinedEPScore_const (k t α y : ℝ) : combinedEPScore k t α α α y = epScoreMag α y := by
  rw [combinedEPScore_apply]; split_ifs <;> rfl

/-- Strict positivity of `combinedEPScore` for $\alpha_1, \alpha_2, \alpha_3 > 0$ and $y \ne 0$. -/
theorem combinedEPScore_pos {k t α₁ α₂ α₃ y : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hy : y ≠ 0) :
    0 < combinedEPScore k t α₁ α₂ α₃ y := by
  rw [combinedEPScore_apply]; split_ifs
  · exact epScoreMag_pos hα₁ hy
  · exact epScoreMag_pos hα₂ hy
  · exact epScoreMag_pos hα₃ hy

/-- Partitioned double-sum identity rewriting $\sum_i S^*(y_i) g_i$ across `epRegion`. -/
theorem sum_combinedEPScore_eq_sum_epRegion {n : ℕ} {k t : ℝ} (hkt : -k ≤ t)
    (μ σ α₁ α₂ α₃ : ℝ) (x : Fin n → ℝ) (g : Fin n → ℝ) :
    ∑ i : Fin n, combinedEPScore k t α₁ α₂ α₃ ((x i - μ) / σ) * g i =
      ∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
        epScoreMag (![α₁, α₂, α₃] j) ((x i - μ) / σ) * g i := by
  rw [← sum_epRegion hkt μ σ x (fun i ↦ combinedEPScore k t α₁ α₂ α₃ ((x i - μ) / σ) * g i),
    Fin.sum_univ_three, Fin.sum_univ_three]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [epRegion_zero, Finset.mem_filter] at hi; simp [combinedEPScore_apply, hi.2]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [epRegion_one, Finset.mem_filter] at hi
    simp [combinedEPScore_apply, not_lt.mpr hi.2.1, hi.2.2]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [epRegion_two, Finset.mem_filter] at hi
    simp [combinedEPScore_apply, not_lt.mpr (by linarith [hi.2] : -k ≤ (x i - μ) / σ),
      not_le.mpr hi.2]

/-- Partitioned three-region fixed-point location estimating equation for `combinedEPScore`. -/
theorem combinedEPScore_loc_eq_iff {n : ℕ} {k t μ σ α₁ α₂ α₃ : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hkt : -k ≤ t)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hx : ∀ i, x i ≠ μ) :
    ∑ i : Fin n,
        combinedEPScore k t α₁ α₂ α₃ ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ * (x i - μ) = 0 ↔
      μ = (∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
            epScoreMag (![α₁, α₂, α₃] j) ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ * x i) /
          ∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
            epScoreMag (![α₁, α₂, α₃] j) ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; Finset.univ_nonempty
  have hden : 0 < ∑ i : Fin n,
      combinedEPScore k t α₁ α₂ α₃ ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ :=
    Finset.sum_pos (fun i _ ↦ by
      have hy : (x i - μ) / σ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hx i)) hσ.ne'
      exact mul_pos (combinedEPScore_pos hα₁ hα₂ hα₃ hy) (inv_pos.mpr (abs_pos.mpr hy))) hne
  have hnum := sum_combinedEPScore_eq_sum_epRegion hkt μ σ α₁ α₂ α₃ x
    (fun i ↦ |(x i - μ) / σ|⁻¹ * x i)
  simp only [← mul_assoc] at hnum
  rw [weighted_mean_eq_iff hden, hnum,
    sum_combinedEPScore_eq_sum_epRegion hkt μ σ α₁ α₂ α₃ x (fun i ↦ |(x i - μ) / σ|⁻¹)]

/-- Partitioned three-region fixed-point scale estimating equation for `combinedEPScore`. -/
theorem combinedEPScore_scale_eq_iff {n : ℕ} {k t μ σ α₁ α₂ α₃ : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hkt : -k ≤ t)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hx : ∀ i, x i ≠ μ) :
    ∑ i : Fin n,
        (-1 + combinedEPScore k t α₁ α₂ α₃ ((x i - μ) / σ) *
          |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2 / σ ^ 2) = 0 ↔
      σ = √((1 / ∑ j : Fin 3, ((epRegion k t μ σ x j).card : ℝ)) *
        ∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
          epScoreMag (![α₁, α₂, α₃] j) ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2) := by
  have hcard : ∑ j : Fin 3, ((epRegion k t μ σ x j).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_epRegion hkt μ σ x
  have hS := sum_combinedEPScore_eq_sum_epRegion hkt μ σ α₁ α₂ α₃ x
    (fun i ↦ |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2)
  simp only [← mul_assoc] at hS
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_neg, mul_one, ← Finset.sum_div, hcard, ← hS]
  exact weighted_sq_eq_iff hσ (Nat.cast_pos.mpr hn) fun i ↦ by
    have hy : (x i - μ) / σ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hx i)) hσ.ne'
    exact (mul_pos (combinedEPScore_pos hα₁ hα₂ hα₃ hy) (inv_pos.mpr (abs_pos.mpr hy))).le

/-- Homogeneous reduction ($\alpha_1 = \alpha_2 = \alpha_3 = \alpha$) of the three-region location
equation to the MLE location formula. -/
theorem combinedEPScore_const_loc_eq_iff {n : ℕ} {k t μ σ α : ℝ} {x : Fin n → ℝ}
    (hσ : 0 < σ) (hkt : -k ≤ t) (hx : ∀ i, x i ≠ μ) :
    (∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
        epScoreMag (![α, α, α] j) ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ * x i) /
      (∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
        epScoreMag (![α, α, α] j) ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹) =
      (∑ i : Fin n, epMLEWeight α μ σ (x i) * x i) /
        ∑ i : Fin n, epMLEWeight α μ σ (x i) := by
  have hnum := (sum_combinedEPScore_eq_sum_epRegion hkt μ σ α α α x
    (fun i ↦ |(x i - μ) / σ|⁻¹ * x i)).symm
  have hden := (sum_combinedEPScore_eq_sum_epRegion hkt μ σ α α α x
    (fun i ↦ |(x i - μ) / σ|⁻¹)).symm
  simp only [combinedEPScore_const, ← mul_assoc] at hnum hden
  have hw : ∀ i : Fin n,
      epScoreMag α ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ = epMLEWeight α μ σ (x i) := fun i ↦ by
    have hy : |(x i - μ) / σ| ≠ 0 := abs_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr (hx i)) hσ.ne')
    rw [epScoreMag_standardized_eq_epMLEWeight hσ (hx i), mul_inv_cancel_right₀ hy]
  rw [hnum, hden]
  exact congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hw i])
    (Finset.sum_congr rfl fun i _ ↦ hw i)

/-- Homogeneous reduction ($\alpha_1 = \alpha_2 = \alpha_3 = \alpha$) of the three-region scale
equation to the MLE scale formula. -/
theorem combinedEPScore_const_scale_eq_iff {n : ℕ} {k t μ σ α : ℝ} {x : Fin n → ℝ}
    (hσ : 0 < σ) (hkt : -k ≤ t) (hx : ∀ i, x i ≠ μ) :
    √((1 / ∑ j : Fin 3, ((epRegion k t μ σ x j).card : ℝ)) *
        ∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
          epScoreMag (![α, α, α] j) ((x i - μ) / σ) * |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2) =
      √((1 / (n : ℝ)) * ∑ i : Fin n, epMLEWeight α μ σ (x i) * (x i - μ) ^ 2) := by
  have hcard : ∑ j : Fin 3, ((epRegion k t μ σ x j).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_epRegion hkt μ σ x
  have hS := (sum_combinedEPScore_eq_sum_epRegion hkt μ σ α α α x
    (fun i ↦ |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2)).symm
  simp only [combinedEPScore_const, ← mul_assoc] at hS
  rw [hcard, hS]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hy : |(x i - μ) / σ| ≠ 0 := abs_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr (hx i)) hσ.ne')
  rw [epScoreMag_standardized_eq_epMLEWeight hσ (hx i), mul_inv_cancel_right₀ hy]

/-- Huber-scaled three-region combined score $S^{*H}(y)$. -/
noncomputable def combinedHuberEPScore (k t α₁ α₂ α₃ y : ℝ) : ℝ :=
  if y < -k then -k * epScoreMag α₁ y
  else if y ≤ t then epScoreMag α₂ y
  else t * epScoreMag α₃ y

/-- Definitional unfolding of `combinedHuberEPScore`. -/
theorem combinedHuberEPScore_def :
    combinedHuberEPScore = fun k t α₁ α₂ α₃ y : ℝ ↦
      if y < -k then -k * epScoreMag α₁ y
      else if y ≤ t then epScoreMag α₂ y
      else t * epScoreMag α₃ y := by rfl

@[simp, grind =]
theorem combinedHuberEPScore_apply (k t α₁ α₂ α₃ y : ℝ) :
    combinedHuberEPScore k t α₁ α₂ α₃ y =
      if y < -k then -k * epScoreMag α₁ y
      else if y ≤ t then epScoreMag α₂ y
      else t * epScoreMag α₃ y := by rfl

/-- Positive-tail divergence of `combinedEPScore` when $\alpha_3 > 1$. -/
theorem tendsto_combinedEPScore_atTop {α₃ : ℝ} (k t α₁ α₂ : ℝ) (hα₃ : 1 < α₃) :
    Tendsto (combinedEPScore k t α₁ α₂ α₃) atTop atTop := by
  refine ((tendsto_rpow_atTop (sub_pos.mpr hα₃)).const_mul_atTop
    (lt_trans zero_lt_one hα₃)).congr' ?_
  filter_upwards [eventually_gt_atTop (max (max (-k) t) 0)] with y hy
  have hy_negk : -k < y := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy_t : t < y := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy_pos : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy
  simp [combinedEPScore_apply, not_lt.mpr hy_negk.le, not_le.mpr hy_t,
    epScoreMag_apply, abs_of_pos hy_pos]

/-- Positive-tail divergence of `combinedHuberEPScore` when $t > 0$ and $\alpha_3 > 1$. -/
theorem tendsto_combinedHuberEPScore_atTop {t α₃ : ℝ} (k α₁ α₂ : ℝ)
    (ht : 0 < t) (hα₃ : 1 < α₃) :
    Tendsto (combinedHuberEPScore k t α₁ α₂ α₃) atTop atTop := by
  refine ((tendsto_rpow_atTop (sub_pos.mpr hα₃)).const_mul_atTop
    (mul_pos ht (lt_trans zero_lt_one hα₃))).congr' ?_
  filter_upwards [eventually_gt_atTop (max (-k) t)] with y hy
  have hy_negk : -k < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hy_t : t < y := lt_of_le_of_lt (le_max_right _ _) hy
  simp [combinedHuberEPScore_apply, not_lt.mpr hy_negk.le, not_le.mpr hy_t,
    epScoreMag_apply, abs_of_pos (lt_trans ht hy_t), mul_assoc]

/-- Negative-tail divergence of `combinedEPScore` to $+\infty$ when $\alpha_1 > 1$. -/
theorem tendsto_combinedEPScore_atBot {α₁ : ℝ} (k t α₂ α₃ : ℝ) (hα₁ : 1 < α₁) :
    Tendsto (combinedEPScore k t α₁ α₂ α₃) atBot atTop := by
  refine (((tendsto_rpow_atTop (sub_pos.mpr hα₁)).comp tendsto_neg_atBot_atTop).const_mul_atTop
    (lt_trans zero_lt_one hα₁)).congr' ?_
  filter_upwards [eventually_lt_atBot (min (-k) 0)] with y hy
  simp [combinedEPScore_apply, lt_of_lt_of_le hy (min_le_left _ _), epScoreMag_apply,
    abs_of_neg (lt_of_lt_of_le hy (min_le_right _ _))]

/-- Negative-tail divergence of `combinedHuberEPScore` to $-\infty$ when $k > 0$ and
$\alpha_1 > 1$. -/
theorem tendsto_combinedHuberEPScore_atBot {k α₁ : ℝ} (t α₂ α₃ : ℝ)
    (hk : 0 < k) (hα₁ : 1 < α₁) :
    Tendsto (combinedHuberEPScore k t α₁ α₂ α₃) atBot atBot := by
  refine (((tendsto_rpow_atTop (sub_pos.mpr hα₁)).comp
    tendsto_neg_atBot_atTop).const_mul_atTop_of_neg
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (lt_trans zero_lt_one hα₁))).congr' ?_
  filter_upwards [eventually_lt_atBot (-k)] with y hy
  simp [combinedHuberEPScore_apply, hy, epScoreMag_apply,
    abs_of_neg (lt_trans hy (neg_lt_zero.mpr hk)), mul_assoc]

end CombinedScores

/-! ### 4. Weighted MqLE and MDLE score functions, estimating equations, and redescending tails -/

section WeightedScoreEEs

/-- Three-parameter exponential power density model $(\mu, \sigma, \alpha) \in \mathbb{R}^3
\mapsto f(x; \mu, \sigma, \alpha)$ indexed by `Fin 3 → ℝ`. -/
noncomputable def epParamModel (x : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  generalizedNormalPDFReal (θ 0) (θ 1) (θ 2) x

/-- Definitional unfolding of `epParamModel`. -/
theorem epParamModel_def :
    epParamModel = fun x (θ : Fin 3 → ℝ) ↦ generalizedNormalPDFReal (θ 0) (θ 1) (θ 2) x := by rfl

@[simp, grind =]
theorem epParamModel_apply (x : ℝ) (θ : Fin 3 → ℝ) :
    epParamModel x θ = generalizedNormalPDFReal (θ 0) (θ 1) (θ 2) x := by rfl

/-- Escort / $q$-log weight $w_q(x; \mu, \sigma, \alpha) = f(x; \mu, \sigma, \alpha)^{1 - q}$. -/
noncomputable def epQWeight (q μ σ α x : ℝ) : ℝ := (generalizedNormalPDFReal μ σ α x) ^ (1 - q)

/-- Definitional unfolding of `epQWeight`. -/
theorem epQWeight_def :
    epQWeight = fun q μ σ α x : ℝ ↦ (generalizedNormalPDFReal μ σ α x) ^ (1 - q) := by rfl

@[simp, grind =]
theorem epQWeight_apply (q μ σ α x : ℝ) :
    epQWeight q μ σ α x = (generalizedNormalPDFReal μ σ α x) ^ (1 - q) := by rfl

/-- Strict positivity of `epQWeight q μ σ α x` when $\sigma > 0$ and $\alpha > 0$. -/
theorem epQWeight_pos (q : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    0 < epQWeight q μ σ α x :=
  Real.rpow_pos_of_pos (generalizedNormalPDFReal_pos hσ hα μ x) (1 - q)

/-- At $q = 1$, `epQWeight 1 μ σ α x = 1`. -/
theorem epQWeight_one (μ σ α x : ℝ) : epQWeight 1 μ σ α x = 1 := by simp [epQWeight_apply]

/-- Weighted $q$-log score magnitude $S_q(x; \mu, \sigma, \alpha) = w_q \cdot S(\alpha,
(x - \mu)/\sigma)$. -/
noncomputable def epQScoreMag (q μ σ α x : ℝ) : ℝ :=
  epQWeight q μ σ α x * epScoreMag α ((x - μ) / σ)

/-- Definitional unfolding of `epQScoreMag`. -/
theorem epQScoreMag_def :
    epQScoreMag = fun q μ σ α x : ℝ ↦ epQWeight q μ σ α x * epScoreMag α ((x - μ) / σ) := by rfl

@[simp, grind =]
theorem epQScoreMag_apply (q μ σ α x : ℝ) :
    epQScoreMag q μ σ α x = epQWeight q μ σ α x * epScoreMag α ((x - μ) / σ) := by rfl

/-- At $q = 1$, `epQScoreMag` reduces to `epScoreMag α ((x - μ) / σ)`. -/
theorem epQScoreMag_one (μ σ α x : ℝ) :
    epQScoreMag 1 μ σ α x = epScoreMag α ((x - μ) / σ) := by simp [epQScoreMag_apply]

/-- Distorted log-likelihood weight $w^D_\beta(x; \mu, \sigma, \alpha) = f / (\beta + f)$. -/
noncomputable def epDistortedWeight (β μ σ α x : ℝ) : ℝ :=
  generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)

/-- Definitional unfolding of `epDistortedWeight`. -/
theorem epDistortedWeight_def :
    epDistortedWeight = fun β μ σ α x : ℝ ↦
      generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x) := by rfl

@[simp, grind =]
theorem epDistortedWeight_apply (β μ σ α x : ℝ) :
    epDistortedWeight β μ σ α x =
      generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x) := by rfl

/-- Strict positivity of `epDistortedWeight β μ σ α x` when $\beta \ge 0$, $\sigma > 0$,
$\alpha > 0$. -/
theorem epDistortedWeight_pos {β σ α : ℝ} (hβ : 0 ≤ β) (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    0 < epDistortedWeight β μ σ α x :=
  let hf := generalizedNormalPDFReal_pos hσ hα μ x; div_pos hf (add_pos_of_nonneg_of_pos hβ hf)

/-- At $\beta = 0$, `epDistortedWeight 0 μ σ α x = 1` for $\sigma > 0$ and $\alpha > 0$. -/
theorem epDistortedWeight_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    epDistortedWeight 0 μ σ α x = 1 := by
  rw [epDistortedWeight_apply, zero_add, div_self (generalizedNormalPDFReal_pos hσ hα μ x).ne']

/-- Weighted distorted log-score magnitude $S^D_\beta(x; \mu, \sigma, \alpha) = w^D_\beta \cdot
S(\alpha, (x - \mu)/\sigma)$. -/
noncomputable def epDistortedScoreMag (β μ σ α x : ℝ) : ℝ :=
  epDistortedWeight β μ σ α x * epScoreMag α ((x - μ) / σ)

/-- Definitional unfolding of `epDistortedScoreMag`. -/
theorem epDistortedScoreMag_def :
    epDistortedScoreMag = fun β μ σ α x : ℝ ↦
      epDistortedWeight β μ σ α x * epScoreMag α ((x - μ) / σ) := by rfl

@[simp, grind =]
theorem epDistortedScoreMag_apply (β μ σ α x : ℝ) :
    epDistortedScoreMag β μ σ α x =
      epDistortedWeight β μ σ α x * epScoreMag α ((x - μ) / σ) := by rfl

/-- At $\beta = 0$, `epDistortedScoreMag` reduces to `epScoreMag α ((x - μ) / σ)` ($\sigma > 0$,
$\alpha > 0$). -/
theorem epDistortedScoreMag_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    epDistortedScoreMag 0 μ σ α x = epScoreMag α ((x - μ) / σ) := by
  rw [epDistortedScoreMag_apply, epDistortedWeight_zero hσ hα, one_mul]

/-- Unified positive-weight location fixed-point equivalence ($n \ge 1$, $\sigma > 0$,
$\alpha > 0$, $\forall i, w_i > 0$, $\forall i, x_i \ne \mu$). -/
theorem weighted_epScore_loc_eq_zero_iff {n : ℕ} {μ σ α : ℝ} {w x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hw : ∀ i, 0 < w i) (hx : ∀ i, x i ≠ μ) :
    ∑ i : Fin n,
        w i * ((α / σ) * (|x i - μ| / σ) ^ (α - 1) * Real.sign (x i - μ)) = 0 ↔
      μ = (∑ i : Fin n,
            (w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹ * x i) /
          ∑ i : Fin n,
            (w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; Finset.univ_nonempty
  have hM_eq : ∀ i : Fin n,
      (w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹ =
        w i * epMLEWeight α μ σ (x i) := fun i ↦ by
    have hy : |(x i - μ) / σ| ≠ 0 := abs_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr (hx i)) hσ.ne')
    rw [epScoreMag_standardized_eq_epMLEWeight hσ (hx i), mul_assoc, mul_inv_cancel_right₀ hy]
  have hden : 0 < ∑ i : Fin n, (w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹ :=
    Finset.sum_pos (fun i _ ↦ by
      rw [hM_eq i]; exact mul_pos (hw i) (epMLEWeight_pos hσ hα (hx i))) hne
  have hlhs : (∑ i : Fin n,
      w i * ((α / σ) * (|x i - μ| / σ) ^ (α - 1) * Real.sign (x i - μ))) =
      (∑ i : Fin n,
        ((w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹) * (x i - μ)) / σ ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [loc_logScore_eq_epMLEWeight hσ (hx i), hM_eq i]; ring
  rw [hlhs, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hσ.ne'), weighted_mean_eq_iff hden]

/-- Unified positive-weight scale fixed-point equivalence ($n \ge 1$, $\sigma > 0$, $\alpha > 0$,
$\forall i, w_i > 0$, $\forall i, x_i \ne \mu$). -/
theorem weighted_epScore_scale_eq_zero_iff {n : ℕ} {μ σ α : ℝ} {w x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hw : ∀ i, 0 < w i) (hx : ∀ i, x i ≠ μ) :
    ∑ i : Fin n, w i * (-1 / σ + (α / σ) * (|x i - μ| / σ) ^ α) = 0 ↔
      σ = √((1 / ∑ i : Fin n, w i) *
        ∑ i : Fin n,
          (w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; Finset.univ_nonempty
  have hM_eq : ∀ i : Fin n,
      (w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹ =
        w i * epMLEWeight α μ σ (x i) := fun i ↦ by
    have hy : |(x i - μ) / σ| ≠ 0 := abs_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr (hx i)) hσ.ne')
    rw [epScoreMag_standardized_eq_epMLEWeight hσ (hx i), mul_assoc, mul_inv_cancel_right₀ hy]
  have hlhs : (∑ i : Fin n, w i * (-1 / σ + (α / σ) * (|x i - μ| / σ) ^ α)) =
      (-(∑ i : Fin n, w i) +
        (∑ i : Fin n,
          ((w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹) *
            (x i - μ) ^ 2) / σ ^ 2) / σ := by
    have hstep : ∀ i : Fin n, w i * (-1 / σ + (α / σ) * (|x i - μ| / σ) ^ α) =
        (-w i + ((w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ|⁻¹) *
          (x i - μ) ^ 2 / σ ^ 2) / σ := fun i ↦ by
      rw [scale_logScore_eq_epMLEWeight hσ (hx i), hM_eq i]; ring
    simp_rw [hstep, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_div]
  rw [hlhs, div_eq_zero_iff, or_iff_left hσ.ne',
    weighted_sq_eq_iff hσ (Finset.sum_pos (fun i _ ↦ hw i) hne) fun i ↦ by
      rw [hM_eq i]; exact (mul_pos (hw i) (epMLEWeight_pos hσ hα (hx i))).le]

/-- Unified positive-weight shape fixed-point equivalence ($n \ge 1$, $\sigma > 0$, $\alpha > 0$,
$\forall i, w_i > 0$, $\forall i, x_i \ne \mu$). -/
theorem weighted_epScore_shape_eq_zero_iff {n : ℕ} {μ σ α : ℝ} {w x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hw : ∀ i, 0 < w i) (hx : ∀ i, x i ≠ μ) :
    ∑ i : Fin n, w i * (1 / α + Real.digamma α⁻¹ / α ^ 2 -
        (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ)) = 0 ↔
      α = α * ((∑ i : Fin n,
          (w i * epScoreMag α ((x i - μ) / σ)) *
            |(x i - μ) / σ| * Real.log |(x i - μ) / σ|) / ∑ i : Fin n, w i) -
        Real.digamma α⁻¹ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; Finset.univ_nonempty
  have hW_pos : 0 < ∑ i : Fin n, w i := Finset.sum_pos (fun i _ ↦ hw i) hne
  have hterm : ∀ i : Fin n,
      (w i * epScoreMag α ((x i - μ) / σ)) * |(x i - μ) / σ| * Real.log |(x i - μ) / σ| =
        α * (w i * (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ)) := fun i ↦ by
    have hpos : 0 < |x i - μ| / σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr (hx i))) hσ
    rw [epScoreMag_apply, abs_div, abs_of_pos hσ]
    have hrpow : (|x i - μ| / σ) ^ (α - 1) * (|x i - μ| / σ) = (|x i - μ| / σ) ^ α := by
      rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    calc
      (w i * (α * (|x i - μ| / σ) ^ (α - 1))) * (|x i - μ| / σ) * Real.log (|x i - μ| / σ) =
          α * (w i * ((|x i - μ| / σ) ^ (α - 1) * (|x i - μ| / σ)) *
            Real.log (|x i - μ| / σ)) := by ring
      _ = α * (w i * (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ)) := by rw [hrpow]
  simp_rw [hterm, ← Finset.mul_sum]
  have hlhs : (∑ i : Fin n, w i * (1 / α + Real.digamma α⁻¹ / α ^ 2 -
      (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ))) =
      (∑ i : Fin n, w i) * (1 / α + Real.digamma α⁻¹ / α ^ 2) -
        ∑ i : Fin n, w i * (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ) := by
    have h1 : ∀ i : Fin n, w i * (1 / α + Real.digamma α⁻¹ / α ^ 2 -
        (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ)) =
        w i * (1 / α + Real.digamma α⁻¹ / α ^ 2) -
          w i * (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ) := fun i ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hlhs]
  constructor <;> intro h <;> (field_simp [hW_pos.ne', hα.ne'] at h ⊢; linarith)

private lemma hasDerivAt_pdf_of_log {g : ℝ → ℝ} {t₀ L' : ℝ}
    (hg_pos : ∀ᶠ t in 𝓝 t₀, 0 < g t) (hlog : HasDerivAt (fun t ↦ Real.log (g t)) L' t₀) :
    HasDerivAt g (g t₀ * L') t₀ := by
  have hexp := (Real.hasDerivAt_exp (Real.log (g t₀))).comp t₀ hlog
  rw [Real.exp_log hg_pos.self_of_nhds] at hexp
  exact hexp.congr_of_eventuallyEq (hg_pos.mono fun t ht ↦ (Real.exp_log ht).symm)

private lemma hasDerivAt_epParamModel_coords {μ σ α x : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) :
    let f0 := epParamModel x ![μ, σ, α]
    HasDerivAt (fun t ↦ epParamModel x (Function.update ![μ, σ, α] 0 t))
        (f0 * ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)))
        ((![μ, σ, α] : Fin 3 → ℝ) 0) ∧
      HasDerivAt (fun t ↦ epParamModel x (Function.update ![μ, σ, α] 1 t))
        (f0 * (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α)) ((![μ, σ, α] : Fin 3 → ℝ) 1) ∧
      HasDerivAt (fun t ↦ epParamModel x (Function.update ![μ, σ, α] 2 t))
        (f0 * (1 / α + Real.digamma α⁻¹ / α ^ 2 -
          (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ))) ((![μ, σ, α] : Fin 3 → ℝ) 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun t ↦ epParamModel x (Function.update ![μ, σ, α] 0 t)) =
        fun t ↦ generalizedNormalPDFReal t σ α x := by ext t; simp [epParamModel_apply]
    rw [heq]
    simp only [Matrix.cons_val_zero, epParamModel_apply]
    exact hasDerivAt_pdf_of_log
      (Filter.Eventually.of_forall fun t ↦ generalizedNormalPDFReal_pos hσ hα t x)
      (hasDerivAt_log_generalizedNormalPDFReal_loc hσ hα hx)
  · have heq : (fun t ↦ epParamModel x (Function.update ![μ, σ, α] 1 t)) =
        fun t ↦ generalizedNormalPDFReal μ t α x := by ext t; simp [epParamModel_apply]
    rw [heq]
    simp only [Matrix.cons_val_one, epParamModel_apply]
    exact hasDerivAt_pdf_of_log
      (Filter.Eventually.mono (Ioi_mem_nhds hσ) fun t ht ↦ generalizedNormalPDFReal_pos ht hα μ x)
      (hasDerivAt_log_generalizedNormalPDFReal_scale hσ hα)
  · have heq : (fun t ↦ epParamModel x (Function.update ![μ, σ, α] 2 t)) =
        fun t ↦ generalizedNormalPDFReal μ σ t x := by ext t; simp [epParamModel_apply]
    rw [heq]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, epParamModel_apply]
    exact hasDerivAt_pdf_of_log
      (Filter.Eventually.mono (Ioi_mem_nhds hα) fun t ht ↦ generalizedNormalPDFReal_pos hσ ht μ x)
      (hasDerivAt_log_generalizedNormalPDFReal_shape hσ hα hx)

/-- Exact characterization of the MqLE estimating-equation root condition for
$(\mu, \sigma, \alpha)$ by the three $S_q$-weighted fixed-point equations ($n \ge 1$, $\sigma > 0$,
$\alpha > 0$, $\forall i, x_i \ne \mu$). -/
theorem isEstimatingEquationRoot_epQLog_iff {n : ℕ} (q : ℝ) {μ σ α : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hx : ∀ i, x i ≠ μ) :
    IsEstimatingEquationRoot (mScoreVec (mObjective (realQLog q) epParamModel)) x ![μ, σ, α] ↔
      μ = (∑ i : Fin n, epQScoreMag q μ σ α (x i) * |(x i - μ) / σ|⁻¹ * x i) /
          (∑ i : Fin n, epQScoreMag q μ σ α (x i) * |(x i - μ) / σ|⁻¹) ∧
      σ = √((1 / ∑ i : Fin n, epQWeight q μ σ α (x i)) *
          ∑ i : Fin n, epQScoreMag q μ σ α (x i) * |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2) ∧
      α = α * ((∑ i : Fin n,
            epQScoreMag q μ σ α (x i) * |(x i - μ) / σ| * Real.log |(x i - μ) / σ|) /
          ∑ i : Fin n, epQWeight q μ σ α (x i)) - Real.digamma α⁻¹ := by
  rw [isEstimatingEquationRoot_iff_forall, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ]
  simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hf : ∀ i : Fin n, 0 < epParamModel (x i) ![μ, σ, α] := fun i ↦ by
    simpa [epParamModel_apply] using generalizedNormalPDFReal_pos hσ hα μ (x i)
  have hd := fun i ↦ hasDerivAt_epParamModel_coords hσ hα (hx i)
  have hc0 : ∀ i : Fin n,
      mScoreVec (mObjective (realQLog q) epParamModel) (x i) ![μ, σ, α] 0 =
        epQWeight q μ σ α (x i) *
          ((α / σ) * (|x i - μ| / σ) ^ (α - 1) * Real.sign (x i - μ)) := fun i ↦ by
    rw [mScoreVec_mObjective_realQLog_eq_rpow_one_sub_mul_div q (hf i) (hd i).1,
      mul_div_cancel_left₀ _ (hf i).ne']; rfl
  have hc1 : ∀ i : Fin n,
      mScoreVec (mObjective (realQLog q) epParamModel) (x i) ![μ, σ, α] 1 =
        epQWeight q μ σ α (x i) * (-1 / σ + (α / σ) * (|x i - μ| / σ) ^ α) := fun i ↦ by
    rw [mScoreVec_mObjective_realQLog_eq_rpow_one_sub_mul_div q (hf i) (hd i).2.1,
      mul_div_cancel_left₀ _ (hf i).ne']; rfl
  have hc2 : ∀ i : Fin n,
      mScoreVec (mObjective (realQLog q) epParamModel) (x i) ![μ, σ, α] 2 =
        epQWeight q μ σ α (x i) * (1 / α + Real.digamma α⁻¹ / α ^ 2 -
          (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ)) := fun i ↦ by
    rw [mScoreVec_mObjective_realQLog_eq_rpow_one_sub_mul_div q (hf i) (hd i).2.2,
      mul_div_cancel_left₀ _ (hf i).ne']; rfl
  have hw : ∀ i : Fin n, 0 < epQWeight q μ σ α (x i) := fun i ↦ epQWeight_pos q hσ hα μ (x i)
  simp_rw [hc0, hc1, hc2, weighted_epScore_loc_eq_zero_iff hn hσ hα hw hx,
    weighted_epScore_scale_eq_zero_iff hn hσ hα hw hx,
    weighted_epScore_shape_eq_zero_iff hn hσ hα hw hx, epQScoreMag_apply]

/-- Exact characterization of the MDLE estimating-equation root condition for
$(\mu, \sigma, \alpha)$ by the three $S^D_\beta$-weighted fixed-point equations ($\beta \ge 0$,
$n \ge 1$, $\sigma > 0$, $\alpha > 0$, $\forall i, x_i \ne \mu$). -/
theorem isEstimatingEquationRoot_epDistortedLog_iff {n : ℕ} {β μ σ α : ℝ} {x : Fin n → ℝ}
    (hβ : 0 ≤ β) (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) (hx : ∀ i, x i ≠ μ) :
    IsEstimatingEquationRoot
        (mScoreVec (mObjective (fun u ↦ Real.log (β + u)) epParamModel)) x ![μ, σ, α] ↔
      μ = (∑ i : Fin n, epDistortedScoreMag β μ σ α (x i) * |(x i - μ) / σ|⁻¹ * x i) /
          (∑ i : Fin n, epDistortedScoreMag β μ σ α (x i) * |(x i - μ) / σ|⁻¹) ∧
      σ = √((1 / ∑ i : Fin n, epDistortedWeight β μ σ α (x i)) *
          ∑ i : Fin n,
            epDistortedScoreMag β μ σ α (x i) * |(x i - μ) / σ|⁻¹ * (x i - μ) ^ 2) ∧
      α = α * ((∑ i : Fin n,
            epDistortedScoreMag β μ σ α (x i) *
              |(x i - μ) / σ| * Real.log |(x i - μ) / σ|) /
          ∑ i : Fin n, epDistortedWeight β μ σ α (x i)) - Real.digamma α⁻¹ := by
  rw [isEstimatingEquationRoot_iff_forall, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ]
  simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hf : ∀ i : Fin n, 0 < epParamModel (x i) ![μ, σ, α] := fun i ↦ by
    simpa [epParamModel_apply] using generalizedNormalPDFReal_pos hσ hα μ (x i)
  have hd := fun i ↦ hasDerivAt_epParamModel_coords hσ hα (hx i)
  have hc0 : ∀ i : Fin n,
      mScoreVec (mObjective (fun u ↦ Real.log (β + u)) epParamModel) (x i) ![μ, σ, α] 0 =
        epDistortedWeight β μ σ α (x i) *
          ((α / σ) * (|x i - μ| / σ) ^ (α - 1) * Real.sign (x i - μ)) := fun i ↦ by
    rw [mScoreVec_mObjective_log_add_eq_div_mul_div hβ (hf i) (hd i).1,
      mul_div_cancel_left₀ _ (hf i).ne']; rfl
  have hc1 : ∀ i : Fin n,
      mScoreVec (mObjective (fun u ↦ Real.log (β + u)) epParamModel) (x i) ![μ, σ, α] 1 =
        epDistortedWeight β μ σ α (x i) * (-1 / σ + (α / σ) * (|x i - μ| / σ) ^ α) := fun i ↦ by
    rw [mScoreVec_mObjective_log_add_eq_div_mul_div hβ (hf i) (hd i).2.1,
      mul_div_cancel_left₀ _ (hf i).ne']; rfl
  have hc2 : ∀ i : Fin n,
      mScoreVec (mObjective (fun u ↦ Real.log (β + u)) epParamModel) (x i) ![μ, σ, α] 2 =
        epDistortedWeight β μ σ α (x i) * (1 / α + Real.digamma α⁻¹ / α ^ 2 -
          (|x i - μ| / σ) ^ α * Real.log (|x i - μ| / σ)) := fun i ↦ by
    rw [mScoreVec_mObjective_log_add_eq_div_mul_div hβ (hf i) (hd i).2.2,
      mul_div_cancel_left₀ _ (hf i).ne']; rfl
  have hw : ∀ i : Fin n, 0 < epDistortedWeight β μ σ α (x i) := fun i ↦
    epDistortedWeight_pos hβ hσ hα μ (x i)
  simp_rw [hc0, hc1, hc2, weighted_epScore_loc_eq_zero_iff hn hσ hα hw hx,
    weighted_epScore_scale_eq_zero_iff hn hσ hα hw hx,
    weighted_epScore_shape_eq_zero_iff hn hσ hα hw hx, epDistortedScoreMag_apply]

private lemma tendsto_abs_standardized_rpow_cocompact {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Tendsto (fun x : ℝ ↦ |(x - μ) / σ| ^ α) (cocompact ℝ) atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ |x - μ|) (cocompact ℝ) atTop :=
    tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x μ)
      (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun x : ℝ ↦ |(x - μ) / σ|) (cocompact ℝ) atTop := by
    rw [show (fun x : ℝ ↦ |(x - μ) / σ|) = fun x ↦ σ⁻¹ * |x - μ| by
      ext x; rw [abs_div, abs_of_pos hσ, div_eq_inv_mul]]
    exact h1.const_mul_atTop (inv_pos.mpr hσ)
  exact (tendsto_rpow_atTop hα).comp h2

/-- Redescending tail limit $\lim_{|x| \to \infty} S_q(x; \mu, \sigma, \alpha) = 0$ for $q < 1$,
$\sigma > 0$, and $\alpha > 0$. -/
theorem tendsto_epQScoreMag_cocompact {q σ α : ℝ}
    (hq : q < 1) (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Tendsto (epQScoreMag q μ σ α) (cocompact ℝ) (𝓝 0) := by
  set C := α / (2 * σ * Real.Gamma α⁻¹)
  have hC : 0 < C := by
    have hΓ : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
    positivity
  have hcore : Tendsto (fun z : ℝ ↦ (C ^ (1 - q) * α) *
      (z ^ ((α - 1) / α) * Real.exp (-(1 - q) * z))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((α - 1) / α) (1 - q)
        (sub_pos.mpr hq)).const_mul (C ^ (1 - q) * α)
  refine (hcore.comp (tendsto_abs_standardized_rpow_cocompact hσ hα μ)).congr' ?_
  filter_upwards [(tendsto_abs_standardized_rpow_cocompact hσ hα μ).eventually_gt_atTop 0]
    with x hx_pos
  dsimp only [Function.comp_def] at hx_pos ⊢
  rw [epQScoreMag_apply, epQWeight_apply, generalizedNormalPDFReal_of_pos hσ hα,
    Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul, epScoreMag_apply,
    ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hα.ne']
  ring_nf

/-- Positive-tail redescending limit $\lim_{x \to +\infty} S_q(x; \mu, \sigma, \alpha) = 0$. -/
theorem tendsto_epQScoreMag_atTop {q σ α : ℝ}
    (hq : q < 1) (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Tendsto (epQScoreMag q μ σ α) atTop (𝓝 0) :=
  (tendsto_epQScoreMag_cocompact hq hσ hα μ).mono_left atTop_le_cocompact

/-- Negative-tail redescending limit $\lim_{x \to -\infty} S_q(x; \mu, \sigma, \alpha) = 0$. -/
theorem tendsto_epQScoreMag_atBot {q σ α : ℝ}
    (hq : q < 1) (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Tendsto (epQScoreMag q μ σ α) atBot (𝓝 0) :=
  (tendsto_epQScoreMag_cocompact hq hσ hα μ).mono_left atBot_le_cocompact

/-- Redescending tail limit $\lim_{|x| \to \infty} S^D_\beta(x; \mu, \sigma, \alpha) = 0$ for
$\beta > 0$, $\sigma > 0$, and $\alpha > 0$. -/
theorem tendsto_epDistortedScoreMag_cocompact {β σ α : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Tendsto (epDistortedScoreMag β μ σ α) (cocompact ℝ) (𝓝 0) := by
  have hmaj : Tendsto (fun x : ℝ ↦ β⁻¹ * epQScoreMag 0 μ σ α x) (cocompact ℝ) (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_epQScoreMag_cocompact zero_lt_one hσ hα μ).const_mul β⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun x ↦ ?_) (fun x ↦ ?_)
  · exact mul_nonneg (epDistortedWeight_pos hβ.le hσ hα μ x).le (epScoreMag_nonneg hα.le _)
  · rw [epDistortedScoreMag_apply, epQScoreMag_apply, epQWeight_apply, sub_zero, Real.rpow_one,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (epScoreMag_nonneg hα.le _)
    have hf := generalizedNormalPDFReal_pos hσ hα μ x
    rw [epDistortedWeight_apply, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hf.le hβ (by linarith)

/-- Positive-tail redescending limit $\lim_{x \to +\infty} S^D_\beta(x; \mu, \sigma, \alpha) = 0$.
-/
theorem tendsto_epDistortedScoreMag_atTop {β σ α : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Tendsto (epDistortedScoreMag β μ σ α) atTop (𝓝 0) :=
  (tendsto_epDistortedScoreMag_cocompact hβ hσ hα μ).mono_left atTop_le_cocompact

/-- Negative-tail redescending limit $\lim_{x \to -\infty} S^D_\beta(x; \mu, \sigma, \alpha) = 0$.
-/
theorem tendsto_epDistortedScoreMag_atBot {β σ α : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Tendsto (epDistortedScoreMag β μ σ α) atBot (𝓝 0) :=
  (tendsto_epDistortedScoreMag_cocompact hβ hσ hα μ).mono_left atBot_le_cocompact

end WeightedScoreEEs

end Papers.arxiv_2102_03262
