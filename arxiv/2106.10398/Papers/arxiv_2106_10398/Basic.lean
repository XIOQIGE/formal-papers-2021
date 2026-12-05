module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cira E. G. Otiniano, Roberto Vila, Pedro C.
   Brom, Marcelo Bourguignon, "On the bimodal Gumbel model with application to environmental
   data", arXiv:2106.10398 (v1), https://arxiv.org/abs/2106.10398. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.PDF

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# The Bimodal Gumbel (BG) Distribution: Core Definitions and CDF

This module defines the bimodal Gumbel (BG) probability distribution introduced in Section 2 of
`arXiv:2106.10398v1` ("On the bimodal Gumbel model with application to environmental data" by
Cira E. G. Otiniano, Roberto Vila, Pedro C. Brom, and Marcelo Bourguignon), establishes its
normalization, expectation reduction, truncated Gumbel moments, and closed-form CDF, and records
the sign discrepancy in the printed CDF formula.

## Main declarations

* `Papers.arxiv_2106_10398.partitionZ`: normalization constant $Z_\delta(\mu,\sigma,\delta)$.
* `Papers.arxiv_2106_10398.bgPDFReal`, `bgPDF`, `bgMeasure`: real-valued density, `ℝ≥0∞`-valued
  density, and Borel probability measure for the BG distribution.
* `Papers.arxiv_2106_10398.incompleteLogExpMoment`: incomplete logarithmic-exponential moment
  $I(k; a, b)$.
* `Papers.arxiv_2106_10398.integral_bgPDFReal_eq_one`,
  `Papers.arxiv_2106_10398.isProbabilityMeasure_bgMeasure`: normalization of the BG distribution.
* `Papers.arxiv_2106_10398.integrable_bgMeasure_iff`,
  `Papers.arxiv_2106_10398.integral_bgMeasure_eq_gumbel_poly`: expectation reduction to Gumbel
  expectations.
* `Papers.arxiv_2106_10398.setIntegral_Iic_pow_mul_gumbelPDFReal`: truncated Gumbel moment
  formula.
* `Papers.arxiv_2106_10398.cdf_bgMeasure_eq`: exact closed-form CDF of the BG distribution.
* `Papers.arxiv_2106_10398.bgCDFPrinted`: printed CDF expression and its counterexample.

## Source correspondence

* Section 2 (Eqs. (2.1)–(2.2)): `partitionZ`, `bgPDFReal`, `bgPDF`,
  `bgMeasure`, `bgPDFReal_delta_zero`, `integral_bgPDFReal_eq_one`,
  `isProbabilityMeasure_bgMeasure`.
* Section 2 (Eq. (2.4)): `incompleteLogExpMoment`, `incompleteLogExpMoment_zero_top`,
  `incompleteLogExpMoment_one_top`.
* Section 2 (Remark 1): `integrable_bgMeasure_iff`,
  `integral_bgMeasure_eq_gumbel_poly`, `integral_hasLaw_bgMeasure_eq_gumbel`.
* Section 2–3.1 (Eqs. (2.3), (3.1)–(3.2)):
  `setIntegral_Iic_pow_mul_gumbelPDFReal`, `cdf_bgMeasure_eq`, `cdf_bgMeasure_delta_zero`.

## Formalization notes

* In Eq. (2.3) (lines 260–287 and 375–381), the second numerator has
  `+ 2\delta(1-\delta\mu)` instead of `- 2\delta(1-\delta\mu)`; proved false at
  `(\mu,\sigma,\delta,x) = (0,1,1,0)` in `bgCDFPrinted_lt_cdf_bgMeasure_at_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_10398

/-! ### Normalization constant and density -/

/-- Normalization constant $Z_\delta(\mu,\sigma,\delta) = 1 + \delta^2\sigma^2\pi^2/6 +
(\delta\mu + \delta\sigma\gamma - 1)^2$ of the bimodal Gumbel distribution. -/
@[expose] def partitionZ (μ σ δ : ℝ) : ℝ :=
  1 + δ ^ 2 * σ ^ 2 * (Real.pi ^ 2 / 6) + (δ * μ + δ * σ * Real.eulerMascheroniConstant - 1) ^ 2

/-- Unfolding lemma for `partitionZ`. -/
theorem partitionZ_def (μ σ δ : ℝ) :
    partitionZ μ σ δ =
      1 + δ ^ 2 * σ ^ 2 * (Real.pi ^ 2 / 6) +
        (δ * μ + δ * σ * Real.eulerMascheroniConstant - 1) ^ 2 := rfl

/-- At `δ = 0`, the normalization constant evaluates to `2`. -/
@[simp, grind =]
theorem partitionZ_delta_zero (μ σ : ℝ) : partitionZ μ σ 0 = 2 := by
  rw [partitionZ_def]
  ring

/-- The normalization constant is always at least `1`. -/
theorem one_le_partitionZ (μ σ δ : ℝ) : 1 ≤ partitionZ μ σ δ := by
  rw [partitionZ_def]
  have h1 : 0 ≤ δ ^ 2 * σ ^ 2 * (Real.pi ^ 2 / 6) := by positivity
  have h2 : 0 ≤ (δ * μ + δ * σ * Real.eulerMascheroniConstant - 1) ^ 2 := sq_nonneg _
  linarith

/-- The normalization constant is strictly positive for all real parameters. -/
theorem partitionZ_pos (μ σ δ : ℝ) : 0 < partitionZ μ σ δ :=
  lt_of_lt_of_le zero_lt_one (one_le_partitionZ μ σ δ)

/-- The real-valued probability density function of the bimodal Gumbel distribution,
totalized to `0` for nonpositive scale `σ ≤ 0`. -/
@[expose] def bgPDFReal (μ σ δ x : ℝ) : ℝ :=
  if 0 < σ then ((1 - δ * x) ^ 2 + 1) * TauCeti.Probability.gumbelPDFReal μ σ x / partitionZ μ σ δ
  else 0

/-- Unfolding lemma for `bgPDFReal`. -/
theorem bgPDFReal_def (μ σ δ x : ℝ) :
    bgPDFReal μ σ δ x =
      if 0 < σ then
        ((1 - δ * x) ^ 2 + 1) * TauCeti.Probability.gumbelPDFReal μ σ x / partitionZ μ σ δ
      else 0 := rfl

/-- The `ℝ≥0∞`-valued probability density function of the bimodal Gumbel distribution. -/
@[expose] def bgPDF (μ σ δ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bgPDFReal μ σ δ x)

/-- The bimodal Gumbel measure on `ℝ`, defined as Lebesgue measure weighted by `bgPDF`. -/
@[expose] def bgMeasure (μ σ δ : ℝ) : Measure ℝ :=
  volume.withDensity (bgPDF μ σ δ)

/-- Unfolding lemma for `bgPDF`. -/
theorem bgPDF_eq_ofReal (μ σ δ x : ℝ) : bgPDF μ σ δ x = ENNReal.ofReal (bgPDFReal μ σ δ x) := rfl

/-- Unfolding lemma for `bgMeasure`. -/
theorem bgMeasure_def (μ σ δ : ℝ) : bgMeasure μ σ δ = volume.withDensity (bgPDF μ σ δ) := rfl

/-- For nonpositive scale `σ ≤ 0`, `bgPDFReal` vanishes everywhere. -/
@[simp]
theorem bgPDFReal_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) (μ δ x : ℝ) : bgPDFReal μ σ δ x = 0 := by
  rw [bgPDFReal_def, ite_eq_right (not_lt.mpr hσ)]

/-- For positive scale `0 < σ`, `bgPDFReal` equals its explicit formula. -/
@[simp]
theorem bgPDFReal_of_pos {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    bgPDFReal μ σ δ x =
      ((1 - δ * x) ^ 2 + 1) * TauCeti.Probability.gumbelPDFReal μ σ x / partitionZ μ σ δ := by
  rw [bgPDFReal_def, ite_eq_left hσ]

/-- At `δ = 0`, `bgPDFReal` reduces to the standard Gumbel density `gumbelPDFReal`. -/
@[simp, grind =]
theorem bgPDFReal_delta_zero (μ σ x : ℝ) :
    bgPDFReal μ σ 0 x = TauCeti.Probability.gumbelPDFReal μ σ x := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [bgPDFReal_of_nonpos hσ, TauCeti.Probability.gumbelPDFReal_of_nonpos hσ]
  · rw [bgPDFReal_of_pos hσ, partitionZ_delta_zero]
    ring

/-- The real BG density is everywhere nonnegative. -/
theorem bgPDFReal_nonneg (μ σ δ x : ℝ) : 0 ≤ bgPDFReal μ σ δ x := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [bgPDFReal_of_nonpos hσ]
  · rw [bgPDFReal_of_pos hσ]
    exact div_nonneg
      (mul_nonneg (by positivity) (TauCeti.Probability.gumbelPDFReal_nonneg μ σ x))
      (partitionZ_pos μ σ δ).le

/-- For positive scale `0 < σ`, `bgPDFReal` is strictly positive everywhere on `ℝ`. -/
theorem bgPDFReal_pos {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) : 0 < bgPDFReal μ σ δ x := by
  rw [bgPDFReal_of_pos hσ]
  exact div_pos
    (mul_pos (by positivity) (TauCeti.Probability.gumbelPDFReal_pos hσ μ x))
    (partitionZ_pos μ σ δ)

/-- Converting `bgPDF` to `ℝ` recovers `bgPDFReal`. -/
@[simp]
theorem toReal_bgPDF (μ σ δ x : ℝ) : (bgPDF μ σ δ x).toReal = bgPDFReal μ σ δ x := by
  rw [bgPDF_eq_ofReal, ENNReal.toReal_ofReal (bgPDFReal_nonneg μ σ δ x)]

/-- `bgPDF` is finite everywhere. -/
@[simp]
theorem bgPDF_ne_top (μ σ δ x : ℝ) : bgPDF μ σ δ x ≠ ⊤ := ENNReal.ofReal_ne_top

/-- `bgPDFReal` is Borel measurable in `x`. -/
@[fun_prop]
theorem measurable_bgPDFReal (μ σ δ : ℝ) : Measurable (bgPDFReal μ σ δ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · have hzero : bgPDFReal μ σ δ = fun _ ↦ 0 := funext (bgPDFReal_of_nonpos hσ μ δ)
    rw [hzero]
    exact measurable_const
  · have heq : bgPDFReal μ σ δ = fun x ↦
        ((1 - δ * x) ^ 2 + 1) * TauCeti.Probability.gumbelPDFReal μ σ x / partitionZ μ σ δ :=
      funext (bgPDFReal_of_pos hσ μ δ)
    rw [heq]
    fun_prop

/-- `bgPDF` is Borel measurable in `x`. -/
@[fun_prop]
theorem measurable_bgPDF (μ σ δ : ℝ) : Measurable (bgPDF μ σ δ) :=
  (measurable_bgPDFReal μ σ δ).ennreal_ofReal

/-- For nonpositive scale `σ ≤ 0`, `bgMeasure` is the zero measure. -/
@[simp]
theorem bgMeasure_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) (μ δ : ℝ) : bgMeasure μ σ δ = 0 := by
  have hpdf : bgPDF μ σ δ = 0 := funext fun x ↦ by
    rw [bgPDF_eq_ofReal, bgPDFReal_of_nonpos hσ, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [bgMeasure_def, hpdf, withDensity_zero]

/-- At `δ = 0`, `bgMeasure` reduces to `TauCeti.Probability.gumbelMeasure`. -/
@[simp, grind =]
theorem bgMeasure_delta_zero (μ σ : ℝ) :
    bgMeasure μ σ 0 = TauCeti.Probability.gumbelMeasure μ σ := by
  have hpdf : bgPDF μ σ 0 = TauCeti.Probability.gumbelPDF μ σ := funext fun x ↦ by
    rw [bgPDF_eq_ofReal, bgPDFReal_delta_zero, TauCeti.Probability.gumbelPDF_eq_ofReal]
  rw [bgMeasure_def, hpdf, TauCeti.Probability.gumbelMeasure_eq_withDensity]

/-- Every singleton has zero `bgMeasure`. -/
instance instNullSingletonClassBgMeasure (μ σ δ : ℝ) : NullSingletonClass (bgMeasure μ σ δ) := by
  rw [bgMeasure_def]
  infer_instance

/-! ### Normalization and expectation reduction -/

private lemma gumbel_second_moment {μ σ : ℝ} (hσ : 0 < σ) :
    ∫ y, y ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ =
      σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure μ σ) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  have hmem : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.gumbelMeasure μ σ) :=
    TauCeti.Probability.memLp_id_gumbelMeasure μ σ 2
  have hvar := variance_eq_sub hmem
  have hmean : (TauCeti.Probability.gumbelMeasure μ σ)[id] =
      μ + σ * Real.eulerMascheroniConstant :=
    TauCeti.Probability.integral_id_gumbelMeasure hσ μ
  rw [TauCeti.Probability.variance_id_gumbelMeasure hσ μ, hmean] at hvar
  have h1 : (∫ y, y ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ) =
      ∫ y, ((id : ℝ → ℝ) ^ 2) y ∂TauCeti.Probability.gumbelMeasure μ σ := rfl
  linarith

private lemma integrable_quad_mul_gumbelPDFReal (μ σ δ : ℝ) :
    Integrable (fun y ↦ ((1 - δ * y) ^ 2 + 1) * TauCeti.Probability.gumbelPDFReal μ σ y) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp only [TauCeti.Probability.gumbelPDFReal_of_nonpos hσ, mul_zero]
    exact integrable_zero ℝ ℝ volume
  · rw [show (fun y ↦ ((1 - δ * y) ^ 2 + 1) * TauCeti.Probability.gumbelPDFReal μ σ y) =
        fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • ((1 - δ * y) ^ 2 + 1) from
        funext fun y ↦ mul_comm _ _,
      ← TauCeti.Probability.integrable_gumbelMeasure_iff μ σ
        (g := fun y ↦ (1 - δ * y) ^ 2 + 1)]
    have hmem2 : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.gumbelMeasure μ σ) :=
      TauCeti.Probability.memLp_id_gumbelMeasure μ σ 2
    have hmem1 : MemLp (id : ℝ → ℝ) 1 (TauCeti.Probability.gumbelMeasure μ σ) :=
      TauCeti.Probability.memLp_id_gumbelMeasure μ σ 1
    have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) (TauCeti.Probability.gumbelMeasure μ σ) := by
      simpa only [Pi.pow_apply, id_eq] using
        (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).1 hmem2
    have hint1 : Integrable (fun y : ℝ ↦ y) (TauCeti.Probability.gumbelMeasure μ σ) :=
      memLp_one_iff_integrable.1 hmem1
    let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
    have hintc : Integrable (fun _ : ℝ ↦ (2 : ℝ)) (TauCeti.Probability.gumbelMeasure μ σ) :=
      integrable_const 2
    have hcomb := (hintc.sub (hint1.const_mul (2 * δ))).add (hint2.const_mul (δ ^ 2))
    refine hcomb.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- The quadratic expectation against the Gumbel law equals `partitionZ μ σ δ`. -/
theorem integral_quad_gumbelMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ y, ((1 - δ * y) ^ 2 + 1) ∂TauCeti.Probability.gumbelMeasure μ σ = partitionZ μ σ δ := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.gumbelMeasure μ σ) :=
    TauCeti.Probability.memLp_id_gumbelMeasure μ σ 2
  have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) (TauCeti.Probability.gumbelMeasure μ σ) := by
    simpa only [Pi.pow_apply, id_eq] using
      (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).1 hmem2
  have hint1 : Integrable (fun y : ℝ ↦ y) (TauCeti.Probability.gumbelMeasure μ σ) :=
    memLp_one_iff_integrable.1 (TauCeti.Probability.memLp_id_gumbelMeasure μ σ 1)
  have heq : (fun y : ℝ ↦ (1 - δ * y) ^ 2 + 1) =
      (fun y : ℝ ↦ ((2 : ℝ) - (2 * δ) * y) + δ ^ 2 * y ^ 2) := by
    ext y
    ring
  have hint_sub : Integrable (fun y : ℝ ↦ (2 : ℝ) - (2 * δ) * y)
      (TauCeti.Probability.gumbelMeasure μ σ) :=
    (integrable_const 2).sub (hint1.const_mul (2 * δ))
  have hint_sq : Integrable (fun y : ℝ ↦ δ ^ 2 * y ^ 2)
      (TauCeti.Probability.gumbelMeasure μ σ) :=
    hint2.const_mul (δ ^ 2)
  rw [heq, integral_add hint_sub hint_sq,
    integral_sub (integrable_const 2) (hint1.const_mul (2 * δ)),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul, TauCeti.Probability.integral_id_gumbelMeasure hσ μ,
    gumbel_second_moment hσ, partitionZ_def]
  ring

/-- The real-valued BG density integrates to `1` for every positive scale `0 < σ`. -/
theorem integral_bgPDFReal_eq_one {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x, bgPDFReal μ σ δ x = 1 := by
  have heq : bgPDFReal μ σ δ = fun x ↦
      (partitionZ μ σ δ)⁻¹ * (TauCeti.Probability.gumbelPDFReal μ σ x • ((1 - δ * x) ^ 2 + 1)) := by
    ext x
    rw [bgPDFReal_of_pos hσ, smul_eq_mul]
    ring
  rw [heq, integral_const_mul, ← TauCeti.Probability.integral_gumbelMeasure_eq μ σ
    (fun y ↦ (1 - δ * y) ^ 2 + 1), integral_quad_gumbelMeasure hσ μ δ,
    inv_mul_cancel₀ (partitionZ_pos μ σ δ).ne']

/-- The real-valued BG density is integrable for all parameters. -/
theorem integrable_bgPDFReal (μ σ δ : ℝ) : Integrable (bgPDFReal μ σ δ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · have hzero : bgPDFReal μ σ δ = 0 := funext (bgPDFReal_of_nonpos hσ μ δ)
    rw [hzero]
    exact integrable_zero ℝ ℝ volume
  · apply Integrable.of_integral_ne_zero
    rw [integral_bgPDFReal_eq_one hσ μ δ]
    exact one_ne_zero

/-- The `ℝ≥0∞`-valued BG density has Lebesgue integral `1` for positive scale. -/
theorem lintegral_bgPDF_eq_one {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) : ∫⁻ x, bgPDF μ σ δ x = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_bgPDFReal μ σ δ)
    (ae_of_all _ (bgPDFReal_nonneg μ σ δ))
  rw [integral_bgPDFReal_eq_one hσ μ δ, ENNReal.ofReal_one] at h
  simpa only [bgPDF_eq_ofReal] using h.symm

/-- For positive scale `0 < σ`, `bgMeasure μ σ δ` is a probability measure. -/
theorem isProbabilityMeasure_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    IsProbabilityMeasure (bgMeasure μ σ δ) := by
  constructor
  rw [bgMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_bgPDF_eq_one hσ μ δ]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `bgMeasure` is equivalent to integrability against `bgPDFReal`. -/
theorem integrable_bgMeasure_eq_iff (μ σ δ : ℝ) {g : ℝ → E} :
    Integrable g (bgMeasure μ σ δ) ↔ Integrable fun y ↦ bgPDFReal μ σ δ y • g y := by
  rw [bgMeasure_def, funext (bgPDF_eq_ofReal μ σ δ)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_bgPDFReal μ σ δ).aemeasurable (ae_of_all _ (bgPDFReal_nonneg μ σ δ))

/-- Integration against `bgMeasure` equals Lebesgue integration weighted by `bgPDFReal`. -/
theorem integral_bgMeasure_eq (μ σ δ : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂bgMeasure μ σ δ = ∫ y, bgPDFReal μ σ δ y • g y := by
  rw [bgMeasure_def, funext (bgPDF_eq_ofReal μ σ δ)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_bgPDFReal μ σ δ).aemeasurable (ae_of_all _ (bgPDFReal_nonneg μ σ δ)) g

private lemma quad_dominates_linear (δ y : ℝ) : |δ * y| ≤ 2 * ((1 - δ * y) ^ 2 + 1) := by
  rw [abs_le]
  constructor
  · have h : 0 ≤ (δ * y - 3 / 4) ^ 2 := sq_nonneg _
    nlinarith
  · have h : 0 ≤ (δ * y - 5 / 4) ^ 2 := sq_nonneg _
    nlinarith

private lemma quad_dominates_sq (δ y : ℝ) : (δ * y) ^ 2 ≤ 2 * ((1 - δ * y) ^ 2 + 1) := by
  have h : 0 ≤ (δ * y - 2) ^ 2 := sq_nonneg _
  linarith

/-- Equivalence for integrability against `bgMeasure μ σ δ`: `g` is integrable under
`bgMeasure μ σ δ` if and only if `g`, `y ↦ (δ * y) • g y`, and `y ↦ (δ ^ 2 * y ^ 2) • g y` are
all integrable under `gumbelMeasure μ σ`. In particular, no extra integrability assumptions are
required when `δ ≠ 0`, and when `δ = 0` the scaled terms vanish identically. -/
theorem integrable_bgMeasure_iff (μ σ δ : ℝ) {g : ℝ → E} :
    Integrable g (bgMeasure μ σ δ) ↔
      Integrable g (TauCeti.Probability.gumbelMeasure μ σ) ∧
      Integrable (fun y ↦ (δ * y) • g y) (TauCeti.Probability.gumbelMeasure μ σ) ∧
      Integrable (fun y ↦ (δ ^ 2 * y ^ 2) • g y) (TauCeti.Probability.gumbelMeasure μ σ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [bgMeasure_of_nonpos hσ, TauCeti.Probability.gumbelMeasure_of_nonpos hσ]
  · rw [integrable_bgMeasure_eq_iff, TauCeti.Probability.integrable_gumbelMeasure_iff μ σ,
      TauCeti.Probability.integrable_gumbelMeasure_iff μ σ,
      TauCeti.Probability.integrable_gumbelMeasure_iff μ σ]
    have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
    have hbg_eq : (fun y ↦ bgPDFReal μ σ δ y • g y) =
        (partitionZ μ σ δ)⁻¹ • fun y ↦
          (((1 - δ * y) ^ 2 + 1) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y)) := by
      ext y
      simp only [Pi.smul_apply]
      rw [bgPDFReal_of_pos hσ, div_eq_inv_mul, smul_smul, smul_smul]
      congr 1
      ring
    rw [hbg_eq, integrable_smul_iff (inv_ne_zero hZ.ne')]
    constructor
    · intro h
      have hg0 : Integrable (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • g y) := by
        refine h.mono ?_ ?_
        · have hm := h.aestronglyMeasurable
          have heq : (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • g y) =
              fun y ↦ ((1 - δ * y) ^ 2 + 1)⁻¹ •
                (((1 - δ * y) ^ 2 + 1) •
                  (TauCeti.Probability.gumbelPDFReal μ σ y • g y)) := by
            ext y
            rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
          rw [heq]
          exact AEStronglyMeasurable.smul (by fun_prop) hm
        · filter_upwards with y
          rw [norm_smul, norm_smul, norm_smul]
          have hpos : 0 < (1 - δ * y) ^ 2 + 1 := by positivity
          have hle1 : (1 : ℝ) ≤ (1 - δ * y) ^ 2 + 1 := by linarith [sq_nonneg (1 - δ * y)]
          rw [Real.norm_of_nonneg hpos.le]
          calc
            ‖TauCeti.Probability.gumbelPDFReal μ σ y‖ * ‖g y‖
              = 1 * (‖TauCeti.Probability.gumbelPDFReal μ σ y‖ * ‖g y‖) := (one_mul _).symm
            _ ≤ ((1 - δ * y) ^ 2 + 1) *
                (‖TauCeti.Probability.gumbelPDFReal μ σ y‖ * ‖g y‖) :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
      refine ⟨hg0, ?_, ?_⟩
      · refine (h.smul (2 : ℝ)).mono ?_ ?_
        · have hm : AEStronglyMeasurable
              (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • g y) :=
            hg0.aestronglyMeasurable
          have heq : (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y)) =
              fun y ↦ (δ * y) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y) := by
            ext y
            rw [smul_comm]
          rw [heq]
          exact (by fun_prop : Measurable fun y ↦ δ * y).aestronglyMeasurable.smul hm
        · filter_upwards with y
          have hpos : 0 ≤ (1 - δ * y) ^ 2 + 1 := by positivity
          have hnorm : ‖((2 : ℝ) • fun y ↦ ((1 - δ * y) ^ 2 + 1) •
              TauCeti.Probability.gumbelPDFReal μ σ y • g y) y‖ =
              2 * ((1 - δ * y) ^ 2 + 1) *
                (‖TauCeti.Probability.gumbelPDFReal μ σ y‖ * ‖g y‖) := by
            simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg zero_le_two,
              Real.norm_of_nonneg hpos]
            ring
          rw [hnorm, smul_comm, norm_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (quad_dominates_linear δ y) (by positivity)
      · refine (h.smul (2 : ℝ)).mono ?_ ?_
        · have hm : AEStronglyMeasurable
              (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • g y) :=
            hg0.aestronglyMeasurable
          have heq : (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y • ((δ ^ 2 * y ^ 2) • g y)) =
              fun y ↦ (δ ^ 2 * y ^ 2) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y) := by
            ext y
            rw [smul_comm]
          rw [heq]
          exact (by fun_prop : Measurable fun y ↦ δ ^ 2 * y ^ 2).aestronglyMeasurable.smul hm
        · filter_upwards with y
          have hpos : 0 ≤ (1 - δ * y) ^ 2 + 1 := by positivity
          have hnorm : ‖((2 : ℝ) • fun y ↦ ((1 - δ * y) ^ 2 + 1) •
              TauCeti.Probability.gumbelPDFReal μ σ y • g y) y‖ =
              2 * ((1 - δ * y) ^ 2 + 1) *
                (‖TauCeti.Probability.gumbelPDFReal μ σ y‖ * ‖g y‖) := by
            simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg zero_le_two,
              Real.norm_of_nonneg hpos]
            ring
          rw [hnorm, smul_comm, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            show δ ^ 2 * y ^ 2 = (δ * y) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (quad_dominates_sq δ y) (by positivity)
    · rintro ⟨h0, h1, h2⟩
      have hcomb := (h0.smul (2 : ℝ)).sub (h1.smul (2 : ℝ)) |>.add h2
      refine hcomb.congr (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_smul, ← sub_smul, ← add_smul]
      congr 1
      ring

/-- Expectation reduction formula: for every `bgMeasure μ σ δ`-integrable function `g`,
`∫ x, g x ∂bgMeasure μ σ δ` expands into a linear combination of Gumbel integrals of `g`,
`y ↦ y • g y`, and `y ↦ y ^ 2 • g y`. -/
theorem integral_bgMeasure_eq_gumbel_poly (μ σ δ : ℝ) {g : ℝ → E}
    (hg : Integrable g (bgMeasure μ σ δ)) :
    ∫ x, g x ∂bgMeasure μ σ δ =
      (partitionZ μ σ δ)⁻¹ •
        ((2 : ℝ) • ∫ y, g y ∂TauCeti.Probability.gumbelMeasure μ σ -
         (2 * δ) • ∫ y, y • g y ∂TauCeti.Probability.gumbelMeasure μ σ +
         (δ ^ 2) • ∫ y, y ^ 2 • g y ∂TauCeti.Probability.gumbelMeasure μ σ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [bgMeasure_of_nonpos hσ, TauCeti.Probability.gumbelMeasure_of_nonpos hσ]
  · obtain ⟨h0, h1, h2⟩ := (integrable_bgMeasure_iff μ σ δ).1 hg
    rw [integral_bgMeasure_eq, TauCeti.Probability.integral_gumbelMeasure_eq,
      TauCeti.Probability.integral_gumbelMeasure_eq, TauCeti.Probability.integral_gumbelMeasure_eq]
    have hsplit : (fun y : ℝ ↦ bgPDFReal μ σ δ y • g y) = fun y ↦
        (partitionZ μ σ δ)⁻¹ •
          ((2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y) -
           (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y)) +
           TauCeti.Probability.gumbelPDFReal μ σ y • ((δ ^ 2 * y ^ 2) • g y)) := by
      ext y
      rw [bgPDFReal_of_pos hσ, div_eq_inv_mul]
      simp only [smul_smul, ← sub_smul, ← add_smul]
      congr 1
      ring
    rw [hsplit, integral_smul]
    congr 1
    rw [TauCeti.Probability.integrable_gumbelMeasure_iff] at h0 h1 h2
    have h0s : Integrable (fun y ↦ (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y)) :=
      h0.smul 2
    have h1s : Integrable
        (fun y ↦ (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y))) :=
      h1.smul 2
    have hadd := integral_add (h0s.sub h1s) h2
    have hsub := integral_sub h0s h1s
    have h0_eq : ∫ y, (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y) =
        (2 : ℝ) • ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • g y := integral_smul 2 _
    have h1_eq : ∫ y, (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y)) =
        (2 * δ) • ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • (y • g y) := by
      calc
        ∫ y, (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y))
          = ∫ y, (2 * δ) • (TauCeti.Probability.gumbelPDFReal μ σ y • (y • g y)) := by
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            simp only [smul_smul]
            congr 1
            ring
        _ = (2 * δ) • ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • (y • g y) := integral_smul _ _
    have h2_eq : ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • ((δ ^ 2 * y ^ 2) • g y) =
        (δ ^ 2) • ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • (y ^ 2 • g y) := by
      calc
        ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • ((δ ^ 2 * y ^ 2) • g y)
          = ∫ y, (δ ^ 2) • (TauCeti.Probability.gumbelPDFReal μ σ y • (y ^ 2 • g y)) := by
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            simp only [smul_smul]
            congr 1
            ring
        _ = (δ ^ 2) • ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • (y ^ 2 • g y) :=
            integral_smul _ _
    calc
      ∫ y, (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y) -
            (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y)) +
            TauCeti.Probability.gumbelPDFReal μ σ y • ((δ ^ 2 * y ^ 2) • g y)
        = (∫ y, (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y) -
              (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y))) +
            ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • ((δ ^ 2 * y ^ 2) • g y) := hadd
      _ = ((∫ y, (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • g y)) -
              ∫ y, (2 : ℝ) • (TauCeti.Probability.gumbelPDFReal μ σ y • ((δ * y) • g y))) +
            ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • ((δ ^ 2 * y ^ 2) • g y) := by
          rw [hsub]
      _ = (2 : ℝ) • (∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • g y) -
            (2 * δ) • (∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • y • g y) +
            δ ^ 2 • ∫ y, TauCeti.Probability.gumbelPDFReal μ σ y • y ^ 2 • g y := by
          rw [h0_eq, h1_eq, h2_eq]

/-- Random-variable expectation reduction formula for any random variable `X` with BG law and any
`Y` with the underlying Gumbel law (when `δ ≠ 0`, `y • g y` and `y ^ 2 • g y` are automatically
integrable). -/
theorem integral_hasLaw_bgMeasure_eq_gumbel {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {μ σ δ : ℝ}
    (hX : HasLaw X (bgMeasure μ σ δ) P) (hY : HasLaw Y (TauCeti.Probability.gumbelMeasure μ σ) Q)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (bgMeasure μ σ δ))
    (hg : Integrable (fun ω ↦ g (X ω)) P) :
    ∫ ω, g (X ω) ∂P =
      ((2 : ℝ) * ∫ ω', g (Y ω') ∂Q -
       (2 * δ) * ∫ ω', Y ω' * g (Y ω') ∂Q +
       δ ^ 2 * ∫ ω', (Y ω') ^ 2 * g (Y ω') ∂Q) / partitionZ μ σ δ := by
  have hg_bg : Integrable g (bgMeasure μ σ δ) := by
    have hg_meas' : AEStronglyMeasurable g (Measure.map X P) := by
      rwa [hX.map_eq]
    rwa [← hX.map_eq, integrable_map_measure hg_meas' hX.aemeasurable]
  have hLHS : ∫ ω, g (X ω) ∂P = ∫ x, g x ∂bgMeasure μ σ δ := by
    have hg_meas' : AEStronglyMeasurable g (Measure.map X P) := by
      rwa [hX.map_eq]
    rw [← hX.map_eq, integral_map hX.aemeasurable hg_meas']
  have h0_bg : AEStronglyMeasurable g (TauCeti.Probability.gumbelMeasure μ σ) :=
    ((integrable_bgMeasure_iff μ σ δ).1 hg_bg).1.aestronglyMeasurable
  have h1_bg : AEStronglyMeasurable (fun y ↦ y * g y) (TauCeti.Probability.gumbelMeasure μ σ) :=
    (measurable_id.aestronglyMeasurable).mul h0_bg
  have h2_bg : AEStronglyMeasurable (fun y ↦ y ^ 2 * g y)
      (TauCeti.Probability.gumbelMeasure μ σ) :=
    ((measurable_id.pow_const 2).aestronglyMeasurable).mul h0_bg
  have hRHS0 : ∫ ω', g (Y ω') ∂Q = ∫ y, g y ∂TauCeti.Probability.gumbelMeasure μ σ := by
    have hm : AEStronglyMeasurable g (Measure.map Y Q) := by rwa [hY.map_eq]
    rw [← hY.map_eq, integral_map hY.aemeasurable hm]
  have hRHS1 : ∫ ω', Y ω' * g (Y ω') ∂Q = ∫ y, y * g y ∂TauCeti.Probability.gumbelMeasure μ σ := by
    have hm : AEStronglyMeasurable (fun y ↦ y * g y) (Measure.map Y Q) := by rwa [hY.map_eq]
    rw [← hY.map_eq, integral_map hY.aemeasurable hm]
  have hRHS2 : ∫ ω', (Y ω') ^ 2 * g (Y ω') ∂Q =
      ∫ y, y ^ 2 * g y ∂TauCeti.Probability.gumbelMeasure μ σ := by
    have hm : AEStronglyMeasurable (fun y ↦ y ^ 2 * g y) (Measure.map Y Q) := by
      rwa [hY.map_eq]
    rw [← hY.map_eq, integral_map hY.aemeasurable hm]
  rw [hLHS, hRHS0, hRHS1, hRHS2, integral_bgMeasure_eq_gumbel_poly μ σ δ hg_bg, div_eq_inv_mul]
  rfl

end Transfer

/-! ### Incomplete logarithmic-exponential moments and truncated Gumbel moments -/

/-- Incomplete logarithmic-exponential moments $I(k; a, b) = (-1)^k \int_a^b \ln^k(v) e^{-v}\,dv$
of the standard unit Gumbel law, guarded by `0 ≤ a` to stay within the positive domain of `log`. -/
def incompleteLogExpMoment (k : ℕ) (a : ℝ) (b : WithTop ℝ) : ℝ :=
  if 0 ≤ a then
    match b with
    | ⊤ => (-1 : ℝ) ^ k * ∫ v in Set.Ioi a, (Real.log v) ^ k * Real.exp (-v)
    | (b₀ : ℝ) => (-1 : ℝ) ^ k * ∫ v in Set.Ioo a b₀, (Real.log v) ^ k * Real.exp (-v)
  else 0

/-- Unfolding lemma for `incompleteLogExpMoment` at `b = ⊤` when `0 ≤ a`. -/
theorem incompleteLogExpMoment_top_of_nonneg (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    incompleteLogExpMoment k a ⊤ =
      (-1 : ℝ) ^ k * ∫ v in Set.Ioi a, (Real.log v) ^ k * Real.exp (-v) := by
  dsimp [incompleteLogExpMoment]
  rw [ite_eq_left ha]

/-- Unfolding lemma for `incompleteLogExpMoment` at a finite upper bound `b₀ : ℝ` when `0 ≤ a`. -/
theorem incompleteLogExpMoment_coe_of_nonneg (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (b₀ : ℝ) :
    incompleteLogExpMoment k a (b₀ : WithTop ℝ) =
      (-1 : ℝ) ^ k * ∫ v in Set.Ioo a b₀, (Real.log v) ^ k * Real.exp (-v) := by
  dsimp [incompleteLogExpMoment]
  rw [ite_eq_left ha]

/-- Guard lemma: for `a < 0`, `incompleteLogExpMoment` returns `0`. -/
@[simp]
theorem incompleteLogExpMoment_of_neg (k : ℕ) {a : ℝ} (ha : a < 0) (b : WithTop ℝ) :
    incompleteLogExpMoment k a b = 0 := by
  dsimp [incompleteLogExpMoment]
  rw [ite_eq_right (not_le.mpr ha)]

private lemma integrableOn_log_pow_mul_exp_neg_Ioi_zero (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ (Real.log v) ^ k * Real.exp (-v)) (Set.Ioi 0) := by
  let f : ℝ → ℂ := fun t ↦ (Real.log t : ℂ) ^ k * (Real.exp (-t) : ℂ)
  have hloc : LocallyIntegrableOn f (Set.Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    refine ((continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')).pow k).mul
      (by fun_prop)
  have htop : f =O[atTop] fun t ↦ t ^ (-(2 : ℝ)) := by
    have hl : (fun t : ℝ ↦ (Real.log t) ^ k) =O[atTop] fun t ↦ t ^ (k : ℝ) := by
      have h1 := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).isBigO.pow k
      refine h1.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [Real.rpow_one, Real.rpow_natCast]
    have he : (fun t : ℝ ↦ Real.exp (-t)) =O[atTop] fun t ↦ t ^ (-(2 + (k : ℝ))) := by
      have h := (isLittleO_exp_neg_mul_rpow_atTop (a := 1) zero_lt_one (-(2 + (k : ℝ)))).isBigO
      exact h.congr' (Eventually.of_forall fun t ↦ by simp) (Eventually.of_forall fun _ ↦ rfl)
    have hprod : (fun t : ℝ ↦ (Real.log t) ^ k * Real.exp (-t)) =O[atTop]
        fun t : ℝ ↦ t ^ (-(2 : ℝ)) := by
      refine (hl.mul he).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have hf_eq : f =O[atTop] fun t : ℝ ↦ (Real.log t) ^ k * Real.exp (-t) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
      simp [f, Complex.norm_exp, Complex.ofReal_exp]
    exact hf_eq.trans hprod
  have hbot : f =O[𝓝[>] 0] fun t ↦ t ^ (-(1 / 2 : ℝ)) := by
    have ho : (fun t : ℝ ↦ |Real.log t| ^ (k : ℝ)) =O[𝓝[>] 0] fun t ↦ t ^ (-(1 / 2 : ℝ)) :=
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ) (by norm_num)).isBigO
    have hf_le : f =O[𝓝[>] 0] fun t : ℝ ↦ |Real.log t| ^ (k : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      simp only [f, one_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_abs]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) k) hexp
    exact hf_le.trans ho
  have hm := mellinConvergent_of_isBigO_rpow (s := (1 : ℂ)) hloc htop (by norm_num) hbot
    (by norm_num)
  rw [MellinConvergent] at hm
  have heq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • f t)
      (fun t : ℝ ↦ (((Real.log t) ^ k * Real.exp (-t) : ℝ) : ℂ)) (Set.Ioi 0) := fun t _ ↦ by
    simp [f]
  have hm' := hm.congr_fun heq measurableSet_Ioi
  rw [IntegrableOn] at hm' ⊢
  rw [← integrable_norm_iff hm'.aestronglyMeasurable] at hm'
  refine ⟨ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi, ?_⟩
  · refine ((continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
      Real.continuousAt_log ht.ne').pow k).mul (by fun_prop)
  · have hfn := hm'.hasFiniteIntegral
    simpa only [hasFiniteIntegral_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_abs] using hfn

/-- Integrability of `(log v) ^ k * exp (-v)` on `(a, ∞)` for every `k : ℕ` and `0 ≤ a`. -/
theorem integrableOn_log_pow_mul_exp_neg_Ioi (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun v : ℝ ↦ (Real.log v) ^ k * Real.exp (-v)) (Set.Ioi a) :=
  (integrableOn_log_pow_mul_exp_neg_Ioi_zero k).mono_set (Set.Ioi_subset_Ioi ha)

/-- Integrability of `(log v) ^ k * exp (-v)` on `(a, b₀)` for every `k : ℕ`, `0 ≤ a`, `b₀ : ℝ`. -/
theorem integrableOn_log_pow_mul_exp_neg_Ioo (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (b₀ : ℝ) :
    IntegrableOn (fun v : ℝ ↦ (Real.log v) ^ k * Real.exp (-v)) (Set.Ioo a b₀) :=
  (integrableOn_log_pow_mul_exp_neg_Ioi k ha).mono_set Set.Ioo_subset_Ioi_self

/-- Exact evaluation `I(0; a, +∞) = exp (-a)` for `0 ≤ a`. -/
@[simp, grind =]
theorem incompleteLogExpMoment_zero_top {a : ℝ} (ha : 0 ≤ a) :
    incompleteLogExpMoment 0 a ⊤ = Real.exp (-a) := by
  rw [incompleteLogExpMoment_top_of_nonneg 0 ha, pow_zero, one_mul]
  have h0 : (fun v : ℝ ↦ (Real.log v) ^ 0 * Real.exp (-v)) = fun v ↦ Real.exp (-v) := by
    ext v
    simp
  rw [h0]
  have h1 := Real.upperIncompleteGamma_one_left ha
  rw [Real.upperIncompleteGamma_eq_integral ha] at h1
  simpa using h1

/-- Exact evaluation `I(1; a, +∞) = -exp (-a) * log a - Γ(0, a)` for `0 < a`. -/
theorem incompleteLogExpMoment_one_top {a : ℝ} (ha : 0 < a) :
    incompleteLogExpMoment 1 a ⊤ =
      -Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a := by
  rw [incompleteLogExpMoment_top_of_nonneg 1 ha.le, pow_one, neg_one_mul]
  have hderiv : ∀ v ∈ Set.Ici a,
      HasDerivAt (fun t ↦ Real.log t * Real.exp (-t))
        (v ^ ((0 : ℝ) - 1) * Real.exp (-v) - Real.log v * Real.exp (-v)) v := by
    intro v hv
    have hvpos : 0 < v := ha.trans_le hv
    have hlog := Real.hasDerivAt_log hvpos.ne'
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-v)) v := by
      simpa using (hasDerivAt_neg v).exp
    convert hlog.mul hexp using 1
    rw [zero_sub, Real.rpow_neg_one]
    ring
  have hint1 : IntegrableOn (fun v : ℝ ↦ v ^ ((0 : ℝ) - 1) * Real.exp (-v)) (Set.Ioi a) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi ha
  have hint2' : IntegrableOn (fun v : ℝ ↦ Real.log v * Real.exp (-v)) (Set.Ioi a) := by
    simpa only [pow_one] using integrableOn_log_pow_mul_exp_neg_Ioi 1 ha.le
  have htend : Tendsto (fun t : ℝ ↦ Real.log t * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h1n : Tendsto (fun t : ℝ ↦ -(t ^ 1 * Real.exp (-t))) atTop (𝓝 0) := by
      simpa using h1.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1n h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
      have hlog_le : Real.log t ≤ t :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)).trans (by linarith)
      simp only [pow_one]
      nlinarith [Real.exp_pos (-t)]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hlog_le : Real.log t ≤ t :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)).trans (by linarith)
      simp only [pow_one]
      exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2') htend
  have hgam : ∫ v in Set.Ioi a, v ^ ((0 : ℝ) - 1) * Real.exp (-v) = Real.upperIncompleteGamma 0 a :=
    (Real.upperIncompleteGamma_eq_integral ha.le).symm
  rw [integral_sub hint1 hint2', hgam] at hftc
  have hpow : ∫ v in Set.Ioi a, (Real.log v) ^ 1 * Real.exp (-v) =
      ∫ v in Set.Ioi a, Real.log v * Real.exp (-v) :=
    setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by rw [pow_one]
  rw [hpow]
  linarith

/-- Truncated Gumbel moment formula: `∫ y in Iic x, y ^ k * gumbelPDFReal μ σ y` equals
`∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * μ ^ (k - i) * σ ^ i *`
`incompleteLogExpMoment i (Real.exp (-((x - μ) / σ))) ⊤`. -/
theorem setIntegral_Iic_pow_mul_gumbelPDFReal (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    ∫ y in Set.Iic x, y ^ k * TauCeti.Probability.gumbelPDFReal μ σ y =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * μ ^ (k - i) * σ ^ i *
          incompleteLogExpMoment i (Real.exp (-((x - μ) / σ))) ⊤ := by
  let a : ℝ := Real.exp (-((x - μ) / σ))
  have ha : 0 < a := Real.exp_pos _
  have hL : ∫ y in Set.Iic x, y ^ k * TauCeti.Probability.gumbelPDFReal μ σ y =
      ∫ y, (Set.Iic x).indicator (fun y : ℝ ↦ y ^ k) y ∂
        TauCeti.Probability.gumbelMeasure μ σ := by
    rw [← integral_indicator measurableSet_Iic,
      TauCeti.Probability.integral_gumbelMeasure_eq μ σ]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Set.Iic x
    · simp [hy, mul_comm]
    · simp [hy]
  have hmeas_ind : Measurable fun y : ℝ ↦ (Set.Iic x).indicator (fun z : ℝ ↦ z ^ k) y :=
    (measurable_id.pow_const k).indicator measurableSet_Iic
  rw [hL, TauCeti.Probability.gumbelMeasure_of_pos hσ μ,
    integral_map (by fun_prop : Measurable fun e : ℝ ↦ μ - σ * Real.log e).aemeasurable
      hmeas_ind.aestronglyMeasurable]
  have hmap := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos
    (fun y : ℝ ↦ (Set.Iic x).indicator (fun z : ℝ ↦ z ^ k) (μ - σ * Real.log y))
  rw [hmap]
  have hpre : ∀ e ∈ Set.Ioi (0 : ℝ), e ≠ a →
      ((1 : ℝ) * Real.exp (-(1 * e))) •
        (Set.Iic x).indicator (fun z : ℝ ↦ z ^ k) (μ - σ * Real.log e) =
        (Set.Ioi a).indicator (fun v : ℝ ↦ (μ - σ * Real.log v) ^ k * Real.exp (-v)) e := by
    intro e (he : 0 < e) hne
    have hiff : μ - σ * Real.log e ≤ x ↔ a ≤ e := by
      rw [show a = Real.exp (-((x - μ) / σ)) from rfl, ← Real.le_log_iff_exp_le he,
        show -((x - μ) / σ) = (μ - x) / σ by ring, div_le_iff₀ hσ]
      constructor <;> intro h <;> linarith
    by_cases hae : a < e
    · have hle : μ - σ * Real.log e ≤ x := hiff.mpr hae.le
      simp only [smul_eq_mul, one_mul, Set.indicator_of_mem (Set.mem_Iic.mpr hle),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hae)]
      rw [mul_comm]
    · have hlt : e < a := lt_of_le_of_ne (not_lt.mp hae) hne
      have hnle : ¬ (μ - σ * Real.log e ≤ x) := fun h ↦ hlt.not_ge (hiff.mp h)
      simp [Set.mem_Iic, hnle, Set.mem_Ioi, hae]
  have hae : ∀ᵐ e ∂volume, e ∈ Set.Ioi (0 : ℝ) →
      ((1 : ℝ) * Real.exp (-(1 * e))) •
        (Set.Iic x).indicator (fun z : ℝ ↦ z ^ k) (μ - σ * Real.log e) =
        (Set.Ioi a).indicator (fun v : ℝ ↦ (μ - σ * Real.log v) ^ k * Real.exp (-v)) e := by
    filter_upwards [(volume : Measure ℝ).ae_ne a] with e hne he
    exact hpre e he hne
  rw [setIntegral_congr_ae measurableSet_Ioi hae,
    setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right ha.le]
  have hexp_sum : ∀ v : ℝ, (μ - σ * Real.log v) ^ k * Real.exp (-v) =
      ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * μ ^ (k - i) * σ ^ i * (-1 : ℝ) ^ i) *
          ((Real.log v) ^ i * Real.exp (-v)) := by
    intro v
    have hpow := add_pow (-σ * Real.log v) μ k
    rw [show -σ * Real.log v + μ = μ - σ * Real.log v by ring] at hpow
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, show (-σ) ^ i = σ ^ i * (-1 : ℝ) ^ i by
      rw [← mul_pow]; congr 1; ring]
    ring
  simp_rw [hexp_sum]
  rw [integral_finsetSum _ fun i _ ↦
    (integrableOn_log_pow_mul_exp_neg_Ioi i ha.le).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, incompleteLogExpMoment_top_of_nonneg i ha.le]
  ring

/-! ### Cumulative distribution function and printed CDF discrepancy -/

/-- Exact closed-form cumulative distribution function of the bimodal Gumbel distribution,
valid for all `0 < σ` and `x ∈ ℝ` (carrying `- 2δ(1 - δμ)` on the second numerator term). -/
theorem cdf_bgMeasure_eq {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    cdf (bgMeasure μ σ δ) x =
      ((2 - δ * μ * (2 - δ * μ)) * Real.exp (-Real.exp (-((x - μ) / σ))) +
        δ ^ 2 * σ ^ 2 * incompleteLogExpMoment 2 (Real.exp (-((x - μ) / σ))) ⊤ -
        2 * δ * (1 - δ * μ) *
          ((x - μ) * Real.exp (-Real.exp (-((x - μ) / σ))) -
            σ * Real.upperIncompleteGamma 0 (Real.exp (-((x - μ) / σ))))) /
        partitionZ μ σ δ := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure μ σ) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  let a : ℝ := Real.exp (-((x - μ) / σ))
  have ha : 0 < a := Real.exp_pos _
  have hcdf_eq : cdf (bgMeasure μ σ δ) x =
      ∫ y in Set.Iic x, bgPDFReal μ σ δ y := by
    rw [cdf_eq_real, measureReal_def, bgMeasure_def, withDensity_apply _ measurableSet_Iic]
    have hof : ∫⁻ y in Set.Iic x, bgPDF μ σ δ y =
        ENNReal.ofReal (∫ y in Set.Iic x, bgPDFReal μ σ δ y) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_bgPDFReal μ σ δ).integrableOn
        (ae_of_all _ (bgPDFReal_nonneg μ σ δ))]
      rfl
    rw [hof, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun y _ ↦ bgPDFReal_nonneg μ σ δ y)]
  have hsplit : ∫ y in Set.Iic x, bgPDFReal μ σ δ y =
      (partitionZ μ σ δ)⁻¹ *
        (2 * (∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y) -
         2 * δ * (∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y) +
         δ ^ 2 * ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) := by
    have h0 : IntegrableOn (fun y ↦ TauCeti.Probability.gumbelPDFReal μ σ y) (Set.Iic x) :=
      (TauCeti.Probability.integrable_gumbelPDFReal μ σ).integrableOn
    have h1 : IntegrableOn (fun y ↦ y * TauCeti.Probability.gumbelPDFReal μ σ y) (Set.Iic x) := by
      have hm := TauCeti.Probability.memLp_id_gumbelMeasure μ σ 1
      have hint := (TauCeti.Probability.integrable_gumbelMeasure_iff μ σ).1
        (memLp_one_iff_integrable.1 hm)
      refine hint.integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_Iic
      simp [mul_comm]
    have h2 : IntegrableOn (fun y ↦ y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y)
        (Set.Iic x) := by
      have hm := TauCeti.Probability.memLp_id_gumbelMeasure μ σ 2
      have hint := (TauCeti.Probability.integrable_gumbelMeasure_iff μ σ).1
        ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm)
      refine hint.integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_Iic
      simp [mul_comm]
    have heq : EqOn (bgPDFReal μ σ δ) (fun y ↦ (partitionZ μ σ δ)⁻¹ *
        ((2 * TauCeti.Probability.gumbelPDFReal μ σ y -
          (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y)) +
          δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y))) (Set.Iic x) := by
      intro y _
      rw [bgPDFReal_of_pos hσ]
      ring
    have hadd := integral_add ((h0.const_mul 2).sub (h1.const_mul (2 * δ))) (h2.const_mul (δ ^ 2))
    have hsub := integral_sub (h0.const_mul 2) (h1.const_mul (2 * δ))
    have hconst0 : ∫ y in Set.Iic x, 2 * TauCeti.Probability.gumbelPDFReal μ σ y =
        2 * ∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y := integral_const_mul _ _
    have hconst1 : ∫ y in Set.Iic x, (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y) =
        (2 * δ) * ∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y :=
      integral_const_mul _ _
    have hconst2 : ∫ y in Set.Iic x, δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) =
        δ ^ 2 * ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y :=
      integral_const_mul _ _
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul]
    congr 1
    calc
      ∫ y in Set.Iic x, ((2 * TauCeti.Probability.gumbelPDFReal μ σ y -
            (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y)) +
            δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y))
        = (∫ y in Set.Iic x, (2 * TauCeti.Probability.gumbelPDFReal μ σ y -
              (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y))) +
            ∫ y in Set.Iic x, δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) := hadd
      _ = ((∫ y in Set.Iic x, 2 * TauCeti.Probability.gumbelPDFReal μ σ y) -
              ∫ y in Set.Iic x, (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y)) +
            ∫ y in Set.Iic x, δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) := by
          rw [hsub]
      _ = 2 * (∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y) -
            (2 * δ) * (∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y) +
            δ ^ 2 * ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y := by
          rw [hconst0, hconst1, hconst2]
      _ = 2 * (∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y) -
            2 * δ * (∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y) +
            δ ^ 2 * ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y := by
          ring
  have hI0 : ∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y = Real.exp (-a) := by
    have h := setIntegral_Iic_pow_mul_gumbelPDFReal 0 hσ μ x
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      tsub_zero, pow_zero, one_mul, mul_one] at h
    simpa [a, incompleteLogExpMoment_zero_top ha.le] using h
  have hI1 : ∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y =
      μ * Real.exp (-a) + σ * (-Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a) := by
    have h := setIntegral_Iic_pow_mul_gumbelPDFReal 1 hσ μ x
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [Nat.choose] at h
    rw [incompleteLogExpMoment_zero_top ha.le, incompleteLogExpMoment_one_top ha] at h
    simpa only [pow_one] using h
  have hI2 : ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y =
      μ ^ 2 * Real.exp (-a) +
        2 * μ * σ * (-Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a) +
        σ ^ 2 * incompleteLogExpMoment 2 a ⊤ := by
    have h := setIntegral_Iic_pow_mul_gumbelPDFReal 2 hσ μ x
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [Nat.choose] at h
    rw [incompleteLogExpMoment_zero_top ha.le, incompleteLogExpMoment_one_top ha] at h
    linarith
  have hloga : Real.log a = -((x - μ) / σ) := Real.log_exp _
  have hsig : σ * Real.log a = -(x - μ) := by
    rw [hloga]
    field_simp [hσ.ne']
  calc
    cdf (bgMeasure μ σ δ) x
      = ∫ y in Set.Iic x, bgPDFReal μ σ δ y := hcdf_eq
    _ = (partitionZ μ σ δ)⁻¹ *
          (2 * (∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y) -
           2 * δ * (∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y) +
           δ ^ 2 * ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) := hsplit
    _ = (partitionZ μ σ δ)⁻¹ *
          (2 * Real.exp (-a) -
           2 * δ * (μ * Real.exp (-a) + σ * (-Real.exp (-a) * Real.log a -
             Real.upperIncompleteGamma 0 a)) +
           δ ^ 2 * (μ ^ 2 * Real.exp (-a) +
             2 * μ * σ * (-Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a) +
             σ ^ 2 * incompleteLogExpMoment 2 a ⊤)) := by
        rw [hI0, hI1, hI2]
    _ = ((2 - δ * μ * (2 - δ * μ)) * Real.exp (-Real.exp (-((x - μ) / σ))) +
          δ ^ 2 * σ ^ 2 * incompleteLogExpMoment 2 (Real.exp (-((x - μ) / σ))) ⊤ -
          2 * δ * (1 - δ * μ) *
            ((x - μ) * Real.exp (-Real.exp (-((x - μ) / σ))) -
              σ * Real.upperIncompleteGamma 0 (Real.exp (-((x - μ) / σ))))) /
          partitionZ μ σ δ := by
        have hexpand : σ * (-Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a) =
            (x - μ) * Real.exp (-a) - σ * Real.upperIncompleteGamma 0 a := by
          calc
            σ * (-Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a)
              = -Real.exp (-a) * (σ * Real.log a) - σ * Real.upperIncompleteGamma 0 a := by ring
            _ = -Real.exp (-a) * (-(x - μ)) - σ * Real.upperIncompleteGamma 0 a := by rw [hsig]
            _ = (x - μ) * Real.exp (-a) - σ * Real.upperIncompleteGamma 0 a := by ring
        rw [div_eq_inv_mul]
        congr 1
        rw [show 2 * μ * σ * (-Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a) =
            2 * μ * (σ * (-Real.exp (-a) * Real.log a - Real.upperIncompleteGamma 0 a)) by ring,
          hexpand]
        change 2 * Real.exp (-a) -
            2 * δ * (μ * Real.exp (-a) +
              ((x - μ) * Real.exp (-a) - σ * Real.upperIncompleteGamma 0 a)) +
            δ ^ 2 * (μ ^ 2 * Real.exp (-a) +
              2 * μ * ((x - μ) * Real.exp (-a) - σ * Real.upperIncompleteGamma 0 a) +
              σ ^ 2 * incompleteLogExpMoment 2 a ⊤) =
          (2 - δ * μ * (2 - δ * μ)) * Real.exp (-a) +
            δ ^ 2 * σ ^ 2 * incompleteLogExpMoment 2 a ⊤ -
            2 * δ * (1 - δ * μ) * ((x - μ) * Real.exp (-a) - σ * Real.upperIncompleteGamma 0 a)
        ring

/-- At `δ = 0`, the BG CDF reduces to the Gumbel CDF. -/
theorem cdf_bgMeasure_delta_zero (μ σ x : ℝ) :
    cdf (bgMeasure μ σ 0) x = cdf (TauCeti.Probability.gumbelMeasure μ σ) x := by
  rw [bgMeasure_delta_zero]

/-- The printed closed-form CDF expression carrying `+ 2\delta(1-\delta\mu)` on the second
numerator term instead of `- 2\delta(1-\delta\mu)`. -/
def bgCDFPrinted (μ σ δ x : ℝ) : ℝ :=
  ((2 - δ * μ * (2 - δ * μ)) * Real.exp (-Real.exp (-((x - μ) / σ))) +
    δ ^ 2 * σ ^ 2 * incompleteLogExpMoment 2 (Real.exp (-((x - μ) / σ))) ⊤ +
    2 * δ * (1 - δ * μ) *
      ((x - μ) * Real.exp (-Real.exp (-((x - μ) / σ))) -
        σ * Real.upperIncompleteGamma 0 (Real.exp (-((x - μ) / σ))))) /
    partitionZ μ σ δ

/-- Exact discrepancy between `bgCDFPrinted μ σ δ x` and the true CDF
`cdf (bgMeasure μ σ δ) x`. -/
theorem bgCDFPrinted_sub_cdf_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    bgCDFPrinted μ σ δ x - cdf (bgMeasure μ σ δ) x =
      4 * δ * (1 - δ * μ) *
        ((x - μ) * Real.exp (-Real.exp (-((x - μ) / σ))) -
          σ * Real.upperIncompleteGamma 0 (Real.exp (-((x - μ) / σ)))) /
        partitionZ μ σ δ := by
  rw [bgCDFPrinted, cdf_bgMeasure_eq hσ]
  ring

/-- Counterexample at `(μ, σ, δ, x) = (0, 1, 1, 0)` showing `bgCDFPrinted 0 1 1 0` is strictly
smaller than `cdf (bgMeasure 0 1 1) 0` (by `4 * Γ(0, 1) / Z_1 > 0`). -/
theorem bgCDFPrinted_lt_cdf_bgMeasure_at_zero :
    bgCDFPrinted 0 1 1 0 < cdf (bgMeasure 0 1 1) 0 := by
  have hdiff := bgCDFPrinted_sub_cdf_bgMeasure zero_lt_one 0 1 0
  have hpos_gam : 0 < Real.upperIncompleteGamma 0 1 := Real.upperIncompleteGamma_zero_one_pos
  have hpos_Z : 0 < partitionZ 0 1 1 := partitionZ_pos 0 1 1
  simp only [sub_zero, zero_mul, sub_self, mul_zero, zero_sub, zero_div, neg_zero, Real.exp_zero,
    mul_one, one_mul] at hdiff
  have hneg : 4 * -Real.upperIncompleteGamma 0 1 / partitionZ 0 1 1 < 0 :=
    div_neg_of_neg_of_pos (by linarith) hpos_Z
  linarith

end Papers.arxiv_2106_10398
end
