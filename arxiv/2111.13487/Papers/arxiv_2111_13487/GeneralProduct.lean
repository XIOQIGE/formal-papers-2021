/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Adamska, Łukasz Bielak, Joanna
   Janczura, Agnieszka Wyłomańska, "On the distribution of the product of two continuous random
   variables with an application to electricity market transactions. Finite and
   infinite-variance case", arXiv:2111.13487v1, https://arxiv.org/abs/2111.13487. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.BivariateDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# General Product Density, Moments, and CDF Disintegration (Rohatgi Formulas)

This module formalizes Section 1 of Adamska–Bielak–Janczura–Wyłomańska (`arXiv:2111.13487`):
the Rohatgi integral formulas for the probability density function of the product `Z = X * Y` of
two continuous real random variables in both the dependent joint-density case and the independent
marginal-density case, together with the Euclidean-space bivariate density bridge, independent
product moment formulas, the conditional CDF disintegration used in Appendices A and B, and the
piecewise-differentiable CDF-to-density identification helper.

## Main declarations

* `Papers.arxiv_2111_13487.rohatgiProductPDF`: dependent Rohatgi product density
  `z ↦ ∫ x, |x|⁻¹ * f x (z / x)`.
* `Papers.arxiv_2111_13487.rohatgiIndepPDF`: independent Rohatgi product density
  `z ↦ ∫ x, |x|⁻¹ * fX x * fY (z / x)`.
* `Papers.arxiv_2111_13487.HasBivariatePDF.map_mul_eq_withDensity`,
  `Papers.arxiv_2111_13487.HasBivariatePDF.hasPDF_mul`,
  `Papers.arxiv_2111_13487.HasBivariatePDF.pdf_mul_ae_eq`: dependent Rohatgi density theorem
  (Eq. (2)).
* `Papers.arxiv_2111_13487.hasBivariatePDF_of_hasLaw_euclidean`: joint density transfer from
  `EuclideanSpace ℝ (Fin 2)` laws.
* `Papers.arxiv_2111_13487.hasBivariatePDF_of_indepFun`,
  `Papers.arxiv_2111_13487.IndepFun.map_mul_eq_withDensity`,
  `Papers.arxiv_2111_13487.IndepFun.hasPDF_mul`,
  `Papers.arxiv_2111_13487.IndepFun.pdf_mul_ae_eq`: independent Rohatgi density theorem
  (Eq. (3)).
* `Papers.arxiv_2111_13487.IndepFun.integral_mul_eq`,
  `Papers.arxiv_2111_13487.IndepFun.memLp_two_mul`,
  `Papers.arxiv_2111_13487.IndepFun.variance_mul_eq`,
  `Papers.arxiv_2111_13487.IndepFun.variance_mul_eq_add`: expectation and variance of products of
  independent random variables.
* `Papers.arxiv_2111_13487.cdf_mul_eq_integral_of_indepFun`,
  `Papers.arxiv_2111_13487.cdf_mul_eq_setIntegral_Ioi_of_indepFun`: CDF disintegration for the
  product of independent continuous random variables.
* `Papers.arxiv_2111_13487.eq_withDensity_of_cdf_hasDerivAt_point`: probability law and density
  identification from a continuous CDF differentiable off a single point.

## Source correspondence

* `main.tex` (`arXiv:2111.13487`), Section 1:
  - Eqs. (1) and (2) (`main.tex:180,195`):
    `rohatgiProductPDF`, `HasBivariatePDF.map_mul_eq_withDensity`,
    `HasBivariatePDF.hasPDF_mul`, `HasBivariatePDF.pdf_mul_ae_eq`.
  - Eq. (3) (`main.tex:231`):
    `rohatgiIndepPDF`, `IndepFun.map_mul_eq_withDensity`, `IndepFun.hasPDF_mul`,
    `IndepFun.pdf_mul_ae_eq`.
  - Appendices A–B CDF setup (`main.tex:831-836,892-895`):
    `cdf_mul_eq_integral_of_indepFun`, `cdf_mul_eq_setIntegral_Ioi_of_indepFun`,
    `eq_withDensity_of_cdf_hasDerivAt_point`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2111_13487

/-! ### 1. Rohatgi Product Density Definitions -/

/-- Dependent Rohatgi product density `z ↦ ∫ x, |x|⁻¹ * f x (z / x)` corresponding to
Eq. (2) in `arXiv:2111.13487`. -/
def rohatgiProductPDF (f : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x : ℝ, |x|⁻¹ * f x (z / x)

/-- Definitional unfolding of `rohatgiProductPDF`. -/
theorem rohatgiProductPDF_def (f : ℝ → ℝ → ℝ) (z : ℝ) :
    rohatgiProductPDF f z = ∫ x : ℝ, |x|⁻¹ * f x (z / x) := by rfl

/-- Nonnegativity of `rohatgiProductPDF` when `f` is pointwise nonnegative. -/
theorem rohatgiProductPDF_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (z : ℝ) :
    0 ≤ rohatgiProductPDF f z := by
  rw [rohatgiProductPDF_def]
  exact integral_nonneg fun x ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) (hf x (z / x))

/-- Independent Rohatgi product density `z ↦ ∫ x, |x|⁻¹ * fX x * fY (z / x)` corresponding to
Eq. (3) in `arXiv:2111.13487`. -/
def rohatgiIndepPDF (fX fY : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x : ℝ, |x|⁻¹ * fX x * fY (z / x)

/-- Definitional unfolding of `rohatgiIndepPDF`. -/
theorem rohatgiIndepPDF_def (fX fY : ℝ → ℝ) (z : ℝ) :
    rohatgiIndepPDF fX fY z = ∫ x : ℝ, |x|⁻¹ * fX x * fY (z / x) := by rfl

/-- `rohatgiIndepPDF` as `rohatgiProductPDF` of the product density `(x, y) ↦ fX x * fY y`. -/
theorem rohatgiIndepPDF_eq_rohatgiProductPDF (fX fY : ℝ → ℝ) (z : ℝ) :
    rohatgiIndepPDF fX fY z = rohatgiProductPDF (fun x y ↦ fX x * fY y) z := by
  simp only [rohatgiIndepPDF_def, rohatgiProductPDF_def, mul_assoc]

/-- Nonnegativity of `rohatgiIndepPDF` when `fX` and `fY` are nonnegative. -/
theorem rohatgiIndepPDF_nonneg {fX fY : ℝ → ℝ} (hfX : ∀ x, 0 ≤ fX x) (hfY : ∀ y, 0 ≤ fY y)
    (z : ℝ) : 0 ≤ rohatgiIndepPDF fX fY z := by
  rw [rohatgiIndepPDF_eq_rohatgiProductPDF]
  exact rohatgiProductPDF_nonneg (fun x y ↦ mul_nonneg (hfX x) (hfY y)) z

/-- When `fX` and `fY` are even functions, `rohatgiIndepPDF fX fY z` folds onto `(0, ∞)`. -/
theorem rohatgiIndepPDF_eq_two_mul_Ioi_of_even {fX fY : ℝ → ℝ}
    (hX : ∀ x, fX (-x) = fX x) (hY : ∀ y, fY (-y) = fY y) {z : ℝ}
    (hint : Integrable (fun x : ℝ ↦ |x|⁻¹ * fX x * fY (z / x)) volume) :
    rohatgiIndepPDF fX fY z = 2 * ∫ x in Ioi (0 : ℝ), x⁻¹ * fX x * fY (z / x) := by
  rw [rohatgiIndepPDF_def]
  have heven : ∀ x : ℝ, |(-x)|⁻¹ * fX (-x) * fY (z / (-x)) = |x|⁻¹ * fX x * fY (z / x) := by
    intro x
    rw [abs_neg, hX x, div_neg, hY (z / x)]
  have hsplit : (∫ x : ℝ, |x|⁻¹ * fX x * fY (z / x)) =
      (∫ x in Iio (0 : ℝ), |x|⁻¹ * fX x * fY (z / x)) +
        ∫ x in Ioi (0 : ℝ), |x|⁻¹ * fX x * fY (z / x) := by
    have h1 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn
      hint.integrableOn
    rw [← setIntegral_congr_set Iio_ae_eq_Iic] at h1
    exact h1.symm
  have hneg : (∫ x in Iio (0 : ℝ), |x|⁻¹ * fX x * fY (z / x)) =
      ∫ x in Ioi (0 : ℝ), |x|⁻¹ * fX x * fY (z / x) := by
    have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x; simp
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hcomp := hmp.setIntegral_preimage_emb measurableEmbedding_neg
      (fun x : ℝ ↦ |x|⁻¹ * fX x * fY (z / x)) (Ioi (0 : ℝ))
    rw [hpre] at hcomp
    calc
      ∫ x in Iio (0 : ℝ), |x|⁻¹ * fX x * fY (z / x)
          = ∫ x in Iio (0 : ℝ), |(-x)|⁻¹ * fX (-x) * fY (z / (-x)) :=
            setIntegral_congr_fun measurableSet_Iio fun x _ ↦ (heven x).symm
      _ = ∫ x in Ioi (0 : ℝ), |x|⁻¹ * fX x * fY (z / x) := hcomp
  have hpos : (∫ x in Ioi (0 : ℝ), |x|⁻¹ * fX x * fY (z / x)) =
      ∫ x in Ioi (0 : ℝ), x⁻¹ * fX x * fY (z / x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos hx]
  rw [hsplit, hneg, hpos]
  ring

/-- When `fX` vanishes on `(-∞, 0]`, `rohatgiIndepPDF fX fY z` reduces to an integral over `(0, ∞)`.
-/
theorem rohatgiIndepPDF_eq_Ioi_of_support_pos {fX fY : ℝ → ℝ} (hX0 : ∀ x ≤ 0, fX x = 0)
    (z : ℝ) :
    rohatgiIndepPDF fX fY z = ∫ x in Ioi (0 : ℝ), x⁻¹ * fX x * fY (z / x) := by
  rw [rohatgiIndepPDF_def]
  have hzero : (fun x : ℝ ↦ |x|⁻¹ * fX x * fY (z / x)) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x⁻¹ * fX x * fY (z / x)) := by
    ext x
    by_cases hx : 0 < x
    · simp [hx, abs_of_pos hx]
    · have hle : x ≤ 0 := not_lt.mp hx
      simp [hx, hX0 x hle]
  rw [hzero, integral_indicator measurableSet_Ioi]

/-- When both `fX` and `fY` vanish on `(-∞, 0]`, `rohatgiIndepPDF fX fY z = 0` for `z ≤ 0`. -/
theorem rohatgiIndepPDF_eq_zero_of_nonpos {fX fY : ℝ → ℝ}
    (hX0 : ∀ x ≤ 0, fX x = 0) (hY0 : ∀ y ≤ 0, fY y = 0) {z : ℝ} (hz : z ≤ 0) :
    rohatgiIndepPDF fX fY z = 0 := by
  rw [rohatgiIndepPDF_eq_Ioi_of_support_pos hX0 z]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hzx : z / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hx.le
  simp [hY0 (z / x) hzx]

/-! ### 2. Dependent Rohatgi Formula (Eq. (2)) -/

section DependentRohatgi

private lemma lintegral_comp_mul_left_real (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {x : ℝ} (hx : x ≠ 0) :
    (∫⁻ y : ℝ, g (x * y)) = ENNReal.ofReal |x|⁻¹ * ∫⁻ z : ℝ, g z := by
  have hmap : (volume : Measure ℝ).map (fun y ↦ x * y) = ENNReal.ofReal |x⁻¹| • volume := by
    simpa [smul_eq_mul] using Measure.map_addHaar_smul (volume : Measure ℝ) hx
  rw [← lintegral_map hg (measurable_const_mul x), hmap, lintegral_smul_measure, abs_inv,
    smul_eq_mul]

private lemma lintegral_rohatgi_kernel {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ p : ℝ × ℝ, s.indicator 1 (p.1 * p.2) * ENNReal.ofReal (f p.1 p.2)) =
      ∫⁻ z in s, ∫⁻ x : ℝ, ENNReal.ofReal (|x|⁻¹ * f x (z / x)) := by
  have hkern_meas : Measurable (fun p : ℝ × ℝ ↦
      s.indicator (1 : ℝ → ℝ≥0∞) (p.1 * p.2) * ENNReal.ofReal (f p.1 p.2)) :=
    ((measurable_const.indicator hs).comp (measurable_fst.mul measurable_snd)).mul
      hf_meas.ennreal_ofReal
  have hswap_meas : Measurable (fun q : ℝ × ℝ ↦
      s.indicator (1 : ℝ → ℝ≥0∞) q.2 * ENNReal.ofReal (|q.1|⁻¹ * f q.1 (q.2 / q.1))) :=
    ((measurable_const.indicator hs).comp measurable_snd).mul
      (((continuous_abs.measurable.comp measurable_fst).inv.mul
        (hf_meas.comp (measurable_fst.prodMk (measurable_snd.div measurable_fst)))).ennreal_ofReal)
  rw [Measure.volume_eq_prod, lintegral_prod _ hkern_meas.aemeasurable]
  have hae_x : (fun x : ℝ ↦ ∫⁻ y : ℝ,
        s.indicator (1 : ℝ → ℝ≥0∞) (x * y) * ENNReal.ofReal (f x y)) =ᵐ[volume]
      fun x : ℝ ↦ ∫⁻ z : ℝ,
        s.indicator (1 : ℝ → ℝ≥0∞) z * ENNReal.ofReal (|x|⁻¹ * f x (z / x)) := by
    filter_upwards [volume.ae_ne 0] with x hx
    have hg_meas : Measurable (fun z : ℝ ↦
        s.indicator (1 : ℝ → ℝ≥0∞) z * ENNReal.ofReal (|x|⁻¹ * f x (z / x))) :=
      (measurable_const.indicator hs).mul
        ((measurable_const.mul
          (hf_meas.comp (measurable_const.prodMk (measurable_id.div_const x)))).ennreal_ofReal)
    have hmul_meas : Measurable (fun y : ℝ ↦
        s.indicator (1 : ℝ → ℝ≥0∞) (x * y) * ENNReal.ofReal (|x|⁻¹ * f x ((x * y) / x))) :=
      hg_meas.comp (measurable_const_mul x)
    have hrew : (∫⁻ y : ℝ, s.indicator (1 : ℝ → ℝ≥0∞) (x * y) * ENNReal.ofReal (f x y)) =
        ENNReal.ofReal |x| * ∫⁻ y : ℝ,
          s.indicator (1 : ℝ → ℝ≥0∞) (x * y) * ENNReal.ofReal (|x|⁻¹ * f x ((x * y) / x)) := by
      rw [← lintegral_const_mul _ hmul_meas]
      refine lintegral_congr fun y ↦ ?_
      rw [mul_div_cancel_left₀ y hx, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg x)),
        mul_left_comm (ENNReal.ofReal |x|) (s.indicator 1 (x * y)) _,
        ← mul_assoc (ENNReal.ofReal |x|), ← ENNReal.ofReal_mul (abs_nonneg x),
        mul_inv_cancel₀ (abs_ne_zero.mpr hx), ENNReal.ofReal_one, one_mul]
    rw [hrew, lintegral_comp_mul_left_real _ hg_meas hx, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg x), mul_inv_cancel₀ (abs_ne_zero.mpr hx),
      ENNReal.ofReal_one, one_mul]
  rw [lintegral_congr_ae hae_x, lintegral_lintegral_swap hswap_meas.aemeasurable]
  rw [← setLIntegral_congr_fun hs (fun _ _ ↦ rfl), ← lintegral_indicator hs]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ s
  · simp [hz]
  · simp [hz]

/-- Under `HasBivariatePDF X Y P f` on a finite measure space, the inner slice
`x ↦ |x|⁻¹ * f x (z / x)` is Lebesgue integrable for almost every `z : ℝ`. -/
theorem HasBivariatePDF.ae_integrable_rohatgi_slice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ z ∂volume, Integrable (fun x : ℝ ↦ |x|⁻¹ * f x (z / x)) volume := by
  let F : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ x : ℝ, ENNReal.ofReal (|x|⁻¹ * f x (z / x))
  have hF_meas : Measurable F := by
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.2|⁻¹ * f p.2 (p.1 / p.2))) ?_
    exact ((continuous_abs.measurable.comp measurable_snd).inv.mul
      (h.measurable_uncurry.comp (measurable_snd.prodMk (measurable_fst.div measurable_snd)))
      ).ennreal_ofReal
  have htot : ∫⁻ z : ℝ, F z = P univ := by
    have h1 := lintegral_rohatgi_kernel h.measurable_uncurry MeasurableSet.univ
    simp only [setLIntegral_univ] at h1
    rw [← h1]
    have hkern : (∫⁻ p : ℝ × ℝ,
          (univ : Set ℝ).indicator 1 (p.1 * p.2) * ENNReal.ofReal (f p.1 p.2)) =
        ∫⁻ p : ℝ × ℝ, 1 ∂(volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ h.measurable_ofReal_uncurry measurable_const]
      refine lintegral_congr fun p ↦ ?_
      simp [mul_comm]
    rw [hkern, ← h.map_eq_withDensity,
      lintegral_map measurable_const (h.measurable_left.prodMk h.measurable_right)]
    simp
  have hlt : ∫⁻ z : ℝ, F z < ⊤ := htot.symm ▸ measure_lt_top P univ
  filter_upwards [ae_lt_top hF_meas hlt.ne] with z hz
  refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp hz.ne
  · exact ((continuous_abs.measurable.inv).mul
      (h.measurable_uncurry.comp (measurable_id.prodMk (measurable_const.div measurable_id)))
      ).aestronglyMeasurable
  · exact ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) (h.nonneg x (z / x))

/-- Under `HasBivariatePDF X Y P f`, `rohatgiProductPDF f` is Borel measurable. -/
theorem HasBivariatePDF.measurable_rohatgiProductPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    Measurable (rohatgiProductPDF f) := by
  have hprod : Measurable (fun p : ℝ × ℝ ↦ |p.2|⁻¹ * f p.2 (p.1 / p.2)) :=
    (continuous_abs.measurable.comp measurable_snd).inv.mul
      (h.measurable_uncurry.comp (measurable_snd.prodMk (measurable_fst.div measurable_snd)))
  have hrew : rohatgiProductPDF f = fun z : ℝ ↦ ∫ x : ℝ, |x|⁻¹ * f x (z / x) :=
    funext (rohatgiProductPDF_def f)
  rw [hrew]
  exact hprod.stronglyMeasurable.integral_prod_right.measurable

/-- **Dependent Rohatgi formula (Eq. (2), `main.tex:195`)**: if `(X, Y)` admits
joint Lebesgue density `f`, then `X * Y` has Lebesgue density `rohatgiProductPDF f`. -/
theorem HasBivariatePDF.map_mul_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (rohatgiProductPDF f z)) := by
  have hF_ae : (fun z : ℝ ↦ ∫⁻ x : ℝ, ENNReal.ofReal (|x|⁻¹ * f x (z / x))) =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (rohatgiProductPDF f z) := by
    filter_upwards [HasBivariatePDF.ae_integrable_rohatgi_slice h] with z hz
    have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦ |x|⁻¹ * f x (z / x) :=
      ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) (h.nonneg x (z / x))
    rw [rohatgiProductPDF_def, ofReal_integral_eq_lintegral_ofReal hz hnn]
  ext s hs
  have hcomp : (fun ω ↦ X ω * Y ω) = (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ fun ω ↦ (X ω, Y ω) := rfl
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  rw [hcomp, ← Measure.map_map hmul_meas (h.measurable_left.prodMk h.measurable_right),
    h.map_eq_withDensity, Measure.map_apply hmul_meas hs,
    withDensity_apply _ (hmul_meas hs),
    withDensity_apply _ hs, ← lintegral_indicator (hmul_meas hs)]
  have hind : (fun p : ℝ × ℝ ↦ ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' s).indicator
      (fun q ↦ ENNReal.ofReal (f q.1 q.2)) p) =
      fun p : ℝ × ℝ ↦ s.indicator 1 (p.1 * p.2) * ENNReal.ofReal (f p.1 p.2) := by
    ext p
    by_cases hp : p.1 * p.2 ∈ s <;> simp [hp]
  rw [hind, lintegral_rohatgi_kernel h.measurable_uncurry hs]
  exact lintegral_congr_ae (ae_restrict_of_ae hF_ae)

/-- `rohatgiProductPDF f` is Lebesgue integrable when `(X, Y)` satisfies `HasBivariatePDF`. -/
theorem HasBivariatePDF.integrable_rohatgiProductPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f) :
    Integrable (rohatgiProductPDF f) volume := by
  have _ : IsFiniteMeasure (P.map (fun ω ↦ X ω * Y ω)) := inferInstance
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (HasBivariatePDF.map_mul_eq_withDensity h)
    (HasBivariatePDF.measurable_rohatgiProductPDF h).aemeasurable
    (ae_of_all _ (rohatgiProductPDF_nonneg h.nonneg))

/-- Under `HasBivariatePDF X Y P f` on a finite measure space, `X * Y` admits a Lebesgue density
(`HasPDF`). -/
theorem HasBivariatePDF.hasPDF_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (HasBivariatePDF.measurable_rohatgiProductPDF h).ennreal_ofReal.aemeasurable
    ⟨(h.measurable_left.mul h.measurable_right).aemeasurable,
      HasBivariatePDF.map_mul_eq_withDensity h⟩

/-- Identification of `MeasureTheory.pdf (X * Y) P` with `rohatgiProductPDF f`. -/
theorem HasBivariatePDF.pdf_mul_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (rohatgiProductPDF f z) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (HasBivariatePDF.measurable_rohatgiProductPDF h).ennreal_ofReal.aemeasurable
    ⟨(h.measurable_left.mul h.measurable_right).aemeasurable,
      HasBivariatePDF.map_mul_eq_withDensity h⟩

end DependentRohatgi

/-! ### 3. Euclidean-Space Joint Density Transfer -/

section EuclideanBridge

/-- Any `EuclideanSpace ℝ (Fin 2)` random vector `V` with Lebesgue density `g` induces
`HasBivariatePDF (V · 0) (V · 1) P (fun x y ↦ g (WithLp.toLp 2 ![x, y]))`. -/
theorem hasBivariatePDF_of_hasLaw_euclidean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV_meas : Measurable V) (hg_meas : Measurable g) (hg_nn : ∀ w, 0 ≤ g w)
    (hV : HasLaw V (volume.withDensity fun w ↦ ENNReal.ofReal (g w)) P) :
    HasBivariatePDF (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P (fun x y ↦ g (WithLp.toLp 2 ![x, y])) := by
  let e1 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ := e1.trans MeasurableEquiv.finTwoArrow
  have he_apply : ∀ w : EuclideanSpace ℝ (Fin 2), e w = (w 0, w 1) := fun _ ↦ rfl
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = WithLp.toLp 2 ![p.1, p.2] := by
    intro p
    ext i
    fin_cases i <;> rfl
  have hmeas_x : Measurable (fun ω ↦ V ω 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hV_meas
  have hmeas_y : Measurable (fun ω ↦ V ω 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hV_meas
  have hmeas_f : Measurable (Function.uncurry fun x y : ℝ ↦ g (WithLp.toLp 2 ![x, y])) := by
    have heq : (Function.uncurry fun x y : ℝ ↦ g (WithLp.toLp 2 ![x, y])) = g ∘ e.symm := by
      ext p; exact congrArg g (he_symm p).symm
    rw [heq]
    exact hg_meas.comp e.symm.measurable
  refine ⟨hmeas_x, hmeas_y, hmeas_f, fun x y ↦ hg_nn _, ?_⟩
  have hcomp : (fun ω ↦ (V ω 0, V ω 1)) = e ∘ V := rfl
  have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map e1 = volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).map_eq
  have hvol2 : (volume : Measure (Fin 2 → ℝ)).map MeasurableEquiv.finTwoArrow = volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).map_eq
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map e = volume := by
    change (volume : Measure (EuclideanSpace ℝ (Fin 2))).map (MeasurableEquiv.finTwoArrow ∘ e1) =
      volume
    rw [← Measure.map_map MeasurableEquiv.finTwoArrow.measurable e1.measurable, hvol1, hvol2]
  rw [hcomp, ← Measure.map_map e.measurable hV_meas, hV.map_eq,
    MeasurableEquiv.map_withDensity, hvol]
  refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [he_symm p]

end EuclideanBridge

/-! ### 4. Independent Rohatgi Formula (Eq. (3)) and Moments -/

section IndependentRohatgi

/-- Independent real random variables with marginal densities `fX, fY` satisfy
`HasBivariatePDF X Y P (fun x y ↦ fX x * fY y)`. -/
theorem hasBivariatePDF_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hfXm : Measurable fX) (hfYm : Measurable fY)
    (hfXnn : ∀ x, 0 ≤ fX x) (hfYnn : ∀ y, 0 ≤ fY y)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    HasBivariatePDF X Y P (fun x y ↦ fX x * fY y) := by
  have hf_meas : Measurable (Function.uncurry fun x y ↦ fX x * fY y) :=
    (hfXm.comp measurable_fst).mul (hfYm.comp measurable_snd)
  refine ⟨hXm, hYm, hf_meas, fun x y ↦ mul_nonneg (hfXnn x) (hfYnn y), ?_⟩
  rw [(hXY.hasLaw_prod hX hY).map_eq]
  have _ : SFinite (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) := by
    rw [← hX.map_eq]; infer_instance
  have _ : SFinite (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) := by
    rw [← hY.map_eq]; infer_instance
  ext s hs
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2)) :=
    ((hfXm.comp measurable_fst).mul (hfYm.comp measurable_snd)).ennreal_ofReal
  rw [Measure.prod_apply hs, lintegral_withDensity_eq_lintegral_mul _ hfXm.ennreal_ofReal
      (measurable_measure_prodMk_left hs),
    withDensity_apply _ hs, Measure.volume_eq_prod, ← lintegral_indicator hs,
    lintegral_prod _ (hprod_meas.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply]
  rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator (hs.preimage measurable_prodMk_left),
    ← lintegral_const_mul _ (hfYm.ennreal_ofReal.indicator (hs.preimage measurable_prodMk_left))]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · rw [indicator_of_mem (show y ∈ Prod.mk x ⁻¹' s from hxy), indicator_of_mem hxy,
      ENNReal.ofReal_mul (hfXnn x)]
  · rw [indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' s from hxy), indicator_of_notMem hxy]
    simp

/-- **Independent Rohatgi formula (Eq. (3), `main.tex:231`)**: if `X, Y` are
independent with marginal densities `fX, fY`, then `X * Y` has Lebesgue density
`rohatgiIndepPDF fX fY`. -/
theorem IndepFun.map_mul_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hfXm : Measurable fX) (hfYm : Measurable fY)
    (hfXnn : ∀ x, 0 ≤ fX x) (hfYnn : ∀ y, 0 ≤ fY y)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (rohatgiIndepPDF fX fY z)) := by
  have hb := hasBivariatePDF_of_indepFun hXY hXm hYm hfXm hfYm hfXnn hfYnn hX hY
  simpa only [rohatgiIndepPDF_eq_rohatgiProductPDF] using
    HasBivariatePDF.map_mul_eq_withDensity hb

/-- `rohatgiIndepPDF fX fY` is Lebesgue integrable when `X, Y` are independent with marginal
densities `fX, fY`. -/
theorem IndepFun.integrable_rohatgiIndepPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hfXm : Measurable fX) (hfYm : Measurable fY)
    (hfXnn : ∀ x, 0 ≤ fX x) (hfYnn : ∀ y, 0 ≤ fY y)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    Integrable (rohatgiIndepPDF fX fY) volume := by
  have hb := hasBivariatePDF_of_indepFun hXY hXm hYm hfXm hfYm hfXnn hfYnn hX hY
  have hint := HasBivariatePDF.integrable_rohatgiProductPDF hb
  have hrew : rohatgiIndepPDF fX fY = rohatgiProductPDF (fun x y ↦ fX x * fY y) :=
    funext (rohatgiIndepPDF_eq_rohatgiProductPDF fX fY)
  rwa [hrew]

/-- Under independence and marginal densities `fX, fY`, `X * Y` admits a Lebesgue density
(`HasPDF`). -/
theorem IndepFun.hasPDF_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hfXm : Measurable fX) (hfYm : Measurable fY)
    (hfXnn : ∀ x, 0 ≤ fX x) (hfYnn : ∀ y, 0 ≤ fY y)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume :=
  HasBivariatePDF.hasPDF_mul
    (hasBivariatePDF_of_indepFun hXY hXm hYm hfXm hfYm hfXnn hfYnn hX hY)

/-- Almost-everywhere identification of `pdf (X * Y) P` with `rohatgiIndepPDF fX fY`. -/
theorem IndepFun.pdf_mul_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hfXm : Measurable fX) (hfYm : Measurable fY)
    (hfXnn : ∀ x, 0 ≤ fX x) (hfYnn : ∀ y, 0 ≤ fY y)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (rohatgiIndepPDF fX fY z) := by
  have hb := hasBivariatePDF_of_indepFun hXY hXm hYm hfXm hfYm hfXnn hfYnn hX hY
  simpa only [rohatgiIndepPDF_eq_rohatgiProductPDF] using HasBivariatePDF.pdf_mul_ae_eq hb

/-- Expectation of the product of two independent integrable random variables. -/
theorem IndepFun.integral_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : Integrable X P) (hY : Integrable Y P) :
    (∫ ω, X ω * Y ω ∂P) = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
  hXY.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable

/-- Square-integrability (`MemLp · 2 P`) of the product of independent `L²` random variables. -/
theorem IndepFun.memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (fun ω ↦ X ω * Y ω) 2 P := by
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hsq_ind : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) P :=
    hXY.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
  have hsq : Integrable (fun ω ↦ (X ω * Y ω) ^ 2) P := by
    have hprod := hsq_ind.integrable_mul hX2 hY2
    refine hprod.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.mul_apply]
    ring
  exact (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)).mpr hsq

/-- Variance of the product of two independent `L²` random variables via raw second moments:
`Var(X Y) = E[X²] E[Y²] - (E[X] E[Y])²`. -/
theorem IndepFun.variance_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[fun ω ↦ X ω * Y ω; P] =
      (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) - ((∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)) ^ 2 := by
  have hXY_lp : MemLp (fun ω ↦ X ω * Y ω) 2 P := IndepFun.memLp_two_mul hXY hX hY
  have hmean : (∫ ω, X ω * Y ω ∂P) = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
    hXY.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable
  have hsq_ind : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) P :=
    hXY.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hsq : (∫ ω, (X ω * Y ω) ^ 2 ∂P) = (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) := by
    have hmul : (fun ω ↦ (X ω * Y ω) ^ 2) = fun ω ↦ X ω ^ 2 * Y ω ^ 2 := funext fun ω ↦ by ring
    rw [hmul]
    exact hsq_ind.integral_fun_mul_eq_mul_integral hX2.aestronglyMeasurable hY2.aestronglyMeasurable
  rw [variance_eq_sub hXY_lp]
  change (∫ ω, (X ω * Y ω) ^ 2 ∂P) - (∫ ω, X ω * Y ω ∂P) ^ 2 = _
  rw [hsq, hmean]

/-- Variance decomposition of the product of independent `L²` random variables:
`Var(X Y) = Var(X) Var(Y) + E[X]² Var(Y) + E[Y]² Var(X)`. -/
theorem IndepFun.variance_mul_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[fun ω ↦ X ω * Y ω; P] =
      Var[X; P] * Var[Y; P] + (∫ ω, X ω ∂P) ^ 2 * Var[Y; P] +
        (∫ ω, Y ω ∂P) ^ 2 * Var[X; P] := by
  rw [IndepFun.variance_mul_eq hXY hX hY, variance_eq_sub hX, variance_eq_sub hY]
  change (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) - ((∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)) ^ 2 =
    ((∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2) * ((∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2) +
      (∫ ω, X ω ∂P) ^ 2 * ((∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2) +
      (∫ ω, Y ω ∂P) ^ 2 * ((∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2)
  ring

end IndependentRohatgi

/-! ### 5. Product CDF Disintegration and Piecewise-Differentiable Density Bridge -/

section ProductCdf

/-- CDF disintegration for the product of two independent real random variables, where `X` has
Lebesgue density `fX` and `P.map Y` has no atoms (`NullSingletonClass`). -/
theorem cdf_mul_eq_integral_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX : ℝ → ℝ}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hfXm : Measurable fX) (hfXnn : ∀ x, 0 ≤ fX x)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY_noAtoms : NullSingletonClass (P.map Y)) (z : ℝ) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      (∫ x in Iio (0 : ℝ), fX x * (1 - cdf (P.map Y) (z / x))) +
        ∫ x in Ioi (0 : ℝ), fX x * cdf (P.map Y) (z / x) := by
  let μY : Measure ℝ := P.map Y
  have _ : IsProbabilityMeasure μY := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr
    inferInstance
  have hX_int : Integrable fX volume := by
    have _ : IsFiniteMeasure (P.map X) := inferInstance
    exact TauCeti.Probability.integrable_of_eq_withDensity hX.map_eq hfXm.aemeasurable
      (ae_of_all _ hfXnn)
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).mp hXY
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ z} :=
    measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  have hcdf_prod : cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      ∫ x, μY.real {y : ℝ | x * y ≤ z} ∂(P.map X) := by
    have hcomp : (fun ω ↦ X ω * Y ω) = (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ fun ω ↦ (X ω, Y ω) := rfl
    have hmul_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
    rw [cdf_eq_real, measureReal_def, hcomp,
      ← Measure.map_map hmul_meas (hXm.prodMk hYm),
      Measure.map_apply hmul_meas measurableSet_Iic, hprod]
    change (((Measure.map X P).prod μY) {p : ℝ × ℝ | p.1 * p.2 ≤ z}).toReal =
      ∫ x, μY.real {y : ℝ | x * y ≤ z} ∂(P.map X)
    rw [Measure.prod_apply hs]
    have h_ae : (fun x : ℝ ↦ μY (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ≤ z})) =ᵐ[P.map X]
        fun x ↦ ENNReal.ofReal (μY.real {y : ℝ | x * y ≤ z}) := by
      refine ae_of_all _ fun x ↦ ?_
      dsimp only
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μY _)]
      rfl
    have hmeas_g : Measurable (fun x : ℝ ↦ μY.real {y : ℝ | x * y ≤ z}) :=
      (measurable_measure_prodMk_left hs).ennreal_toReal
    have hint_g : Integrable (fun x : ℝ ↦ μY.real {y : ℝ | x * y ≤ z}) (P.map X) :=
      Integrable.of_bound hmeas_g.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have hlint : (∫⁻ x, μY (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ≤ z}) ∂P.map X) =
        ∫⁻ x, ENNReal.ofReal (μY.real {y : ℝ | x * y ≤ z}) ∂P.map X :=
      lintegral_congr_ae h_ae
    rw [hlint,
      ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rw [hcdf_prod, hX.map_eq, TauCeti.Probability.integral_withDensity_ofReal hfXm.aemeasurable
    (ae_of_all _ hfXnn)]
  simp_rw [smul_eq_mul]
  have hint_full : Integrable (fun x : ℝ ↦ fX x * μY.real {y : ℝ | x * y ≤ z}) volume := by
    refine hX_int.mono'
      ((hfXm.mul (measurable_measure_prodMk_left hs).ennreal_toReal).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hfXnn x), Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (hfXnn x) measureReal_le_one
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint_full.integrableOn
    hint_full.integrableOn
  rw [← setIntegral_congr_set Iio_ae_eq_Iic] at hsplit
  rw [← hsplit]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    have hset : {y : ℝ | x * y ≤ z} = Ici (z / x) := by
      ext y
      change x * y ≤ z ↔ z / x ≤ y
      rw [mul_comm x y, div_le_iff_of_neg hx]
    have hcompl : (Iio (z / x))ᶜ = Ici (z / x) := by ext y; simp
    have hmeas_io : μY.real (Iio (z / x)) = cdf μY (z / x) := by
      rw [← Measure.leftLim_cdf μY (z / x)]
      exact (Measure.continuous_cdf_of_noAtoms μY).continuousWithinAt.leftLim_eq
    rw [hset, ← hcompl, measureReal_compl measurableSet_Iio, probReal_univ, hmeas_io]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hset : {y : ℝ | x * y ≤ z} = Iic (z / x) := by
      ext y; simp [mul_comm x y, le_div_iff₀ hx]
    rw [hset, ← cdf_eq_real]

/-- When `fX` vanishes on `(-∞, 0]`, the product CDF simplifies to a single `(0, ∞)` integral. -/
theorem cdf_mul_eq_setIntegral_Ioi_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX : ℝ → ℝ}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hfXm : Measurable fX) (hfXnn : ∀ x, 0 ≤ fX x) (hX0 : ∀ x ≤ 0, fX x = 0)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY_noAtoms : NullSingletonClass (P.map Y)) (z : ℝ) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      ∫ x in Ioi (0 : ℝ), fX x * cdf (P.map Y) (z / x) := by
  rw [cdf_mul_eq_integral_of_indepFun hXY hXm hYm hfXm hfXnn hX hY_noAtoms z]
  have hzero : ∫ x in Iio (0 : ℝ), fX x * (1 - cdf (P.map Y) (z / x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hX0 x hx.le]
  rw [hzero, zero_add]

/-- If a probability measure `μ` on `ℝ` has continuous CDF differentiable at all `z ≠ c` with
nonnegative derivative `g`, then `g` is Lebesgue integrable and `μ` has density `g`. -/
theorem eq_withDensity_of_cdf_hasDerivAt_point {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {c : ℝ} (hcdf : Continuous (cdf μ))
    (hg_nn : ∀ z, 0 ≤ g z) (hderiv : ∀ z, z ≠ c → HasDerivAt (cdf μ) (g z) z) :
    Integrable g volume ∧
      μ = volume.withDensity (fun z ↦ ENNReal.ofReal (g z)) := by
  have hion : ∀ a b : ℝ, a ≤ b → IntegrableOn g (Ioc a b) volume := by
    intro a b hab
    rcases le_total b c with hbc | hcb
    · exact intervalIntegral.integrableOn_deriv_of_nonneg hcdf.continuousOn
        (fun x hx ↦ hderiv x (lt_of_lt_of_le hx.2 hbc).ne) (fun x _ ↦ hg_nn x)
    · rcases le_total c a with hca | hac
      · exact intervalIntegral.integrableOn_deriv_of_nonneg hcdf.continuousOn
          (fun x hx ↦ hderiv x (lt_of_le_of_lt hca hx.1).ne') (fun x _ ↦ hg_nn x)
      · have h1 : IntegrableOn g (Ioc a c) volume :=
          intervalIntegral.integrableOn_deriv_of_nonneg hcdf.continuousOn
            (fun x hx ↦ hderiv x hx.2.ne) (fun x _ ↦ hg_nn x)
        have h2 : IntegrableOn g (Ioc c b) volume :=
          intervalIntegral.integrableOn_deriv_of_nonneg hcdf.continuousOn
            (fun x hx ↦ hderiv x hx.1.ne') (fun x _ ↦ hg_nn x)
        have hunion : Ioc a b = Ioc a c ∪ Ioc c b := (Ioc_union_Ioc_eq_Ioc hac hcb).symm
        rw [hunion]
        exact h1.union h2
  have hint_sub : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, g t = cdf μ b - cdf μ a := by
    intro a b hab
    rcases le_total b c with hbc | hcb
    · exact TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab
        hcdf.continuousOn (fun x hx ↦ hderiv x (lt_of_lt_of_le hx.2 hbc).ne)
        (fun x _ ↦ hg_nn x)
    · rcases le_total c a with hca | hac
      · exact TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab
          hcdf.continuousOn (fun x hx ↦ hderiv x (lt_of_le_of_lt hca hx.1).ne')
          (fun x _ ↦ hg_nn x)
      · have h1 : ∫ t in a..c, g t = cdf μ c - cdf μ a :=
          TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hac
            hcdf.continuousOn (fun x hx ↦ hderiv x hx.2.ne) (fun x _ ↦ hg_nn x)
        have h2 : ∫ t in c..b, g t = cdf μ b - cdf μ c :=
          TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hcb
            hcdf.continuousOn (fun x hx ↦ hderiv x hx.1.ne') (fun x _ ↦ hg_nn x)
        have hi1 : IntervalIntegrable g volume a c :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr (hion a c hac)
        have hi2 : IntervalIntegrable g volume c b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hcb).mpr (hion c b hcb)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]
        ring
  have hg_int : Integrable g volume := by
    refine integrable_of_intervalIntegral_norm_bounded (l := (atTop : Filter ℕ))
      (a := fun n : ℕ ↦ -(n : ℝ)) (b := fun n : ℕ ↦ (n : ℝ)) (μ := volume) 1 ?_ ?_ ?_ ?_
    · intro n
      exact hion (-(n : ℝ)) (n : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    · exact tendsto_natCast_atTop_atTop
    · refine Eventually.of_forall fun n ↦ ?_
      have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnorm : (∫ t in -(n : ℝ)..(n : ℝ), ‖g t‖) = ∫ t in -(n : ℝ)..(n : ℝ), g t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Real.norm_of_nonneg (hg_nn t)]
      rw [hnorm, hint_sub _ _ hle]
      linarith [cdf_nonneg μ (-(n : ℝ)), cdf_le_one μ (n : ℝ)]
  have hcdf_eq : ∀ b : ℝ, cdf μ b = ∫ t in Iic b, g t := by
    intro b
    have hlim1 : Tendsto (fun a : ℝ ↦ ∫ t in a..b, g t) atBot (𝓝 (∫ t in Iic b, g t)) :=
      intervalIntegral_tendsto_integral_Iic b hg_int.integrableOn tendsto_id
    have hlim2 : Tendsto (fun a : ℝ ↦ cdf μ b - cdf μ a) atBot (𝓝 (cdf μ b - 0)) :=
      tendsto_const_nhds.sub (tendsto_cdf_atBot (μ := μ))
    have heq : (fun a : ℝ ↦ ∫ t in a..b, g t) =ᶠ[atBot] fun a : ℝ ↦ cdf μ b - cdf μ a := by
      filter_upwards [Iic_mem_atBot b] with a ha
      exact hint_sub a b ha
    have hlim3 := hlim2.congr' heq.symm
    have hres := tendsto_nhds_unique hlim1 hlim3
    linarith
  have hg_one : ∫ t : ℝ, g t = 1 := by
    have hlim1 : Tendsto (fun n : ℕ ↦ ∫ t in -(n : ℝ)..(n : ℝ), g t) atTop (𝓝 (∫ t : ℝ, g t)) :=
      intervalIntegral_tendsto_integral hg_int
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have hlim2 : Tendsto (fun n : ℕ ↦ cdf μ (n : ℝ) - cdf μ (-(n : ℝ))) atTop (𝓝 (1 - 0)) :=
      ((tendsto_cdf_atTop (μ := μ)).comp tendsto_natCast_atTop_atTop).sub
        ((tendsto_cdf_atBot (μ := μ)).comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    have hlim1' : Tendsto (fun n : ℕ ↦ cdf μ (n : ℝ) - cdf μ (-(n : ℝ))) atTop
        (𝓝 (∫ t : ℝ, g t)) := by
      refine hlim1.congr fun n ↦ hint_sub _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hres := tendsto_nhds_unique hlim1' hlim2
    linarith
  let ν : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (g z))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hg_one, ENNReal.ofReal_one]
  have hμ_eq_ν : μ = ν := by
    refine Measure.eq_of_cdf μ ν ?_
    ext b
    rw [hcdf_eq b, cdf_eq_real, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ hg_nn) measurableSet_Iic hg_int.aemeasurable.restrict]
  exact ⟨hg_int, hμ_eq_ν⟩

end ProductCdf

end Papers.arxiv_2111_13487

end
