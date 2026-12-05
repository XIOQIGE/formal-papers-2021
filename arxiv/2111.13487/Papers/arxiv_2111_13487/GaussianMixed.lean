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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2111_13487.GeneralProduct
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Products of Gaussian and Heavy-Tailed Random Variables: Student's t and Pareto

Formalization of Section 4.1 (Gaussian and Student's t), Section 4.2 (Gaussian and Pareto), and
Appendix A of Adamska–Bielak–Janczura–Wyłomańska (`arXiv:2111.13487`) under standard Lean axioms.

## Main declarations

* **Section 4.1 (Gaussian and Student's t, Eq. (28), Notes #3 and #4)**:
  - `Papers.arxiv_2111_13487.gaussStudentTPDFReal`, `measurable_gaussStudentTPDFReal`,
    `gaussStudentTPDFReal_nonneg`, `gaussStudentTPDFReal_neg`, `rohatgiIndepPDF_gaussStudentT`,
    `map_mul_eq_withDensity_gaussStudentT`, `hasPDF_mul_gaussStudentT`,
    `pdf_mul_gaussStudentT_ae_eq`: product PDF, measurability, symmetry, and law identification.
  - `gaussStudentTPDFReal_eq_setIntegral_Ioi`, `gaussStudentTPDFReal_zero_mean_eq_two_mul_Ioi`,
    `printedFoldedGaussStudentTPDFReal`, `erratum_gaussStudentT_folded_printed_lt`,
    `erratum_gaussStudentT_folded_printed_ne`, `erratum_gaussStudentT_folded_printed_false`: folded
    `(0, ∞)` forms and Erratum #3 disproof when `μX ≠ 0`.
  - `integral_mul_gaussStudentT`, `variance_mul_gaussStudentT`,
    `variance_mul_gaussStudentT_zero_mean`, `tendsto_gaussStudentT_variance`,
    `tendsto_gaussStudentT_variance_zero_mean`, `strictAntiOn_gaussStudentT_variance`,
    `erratum_gaussStudentT_variance_printed_ne`, `erratum_gaussStudentT_variance_printed_false`:
    expectation, true variance `nY / (nY - 2) * (σX ^ 2 + μX ^ 2)`, limit, and Erratum #4 disproof.
* **Section 4.2 & Appendix A (Gaussian and Pareto, Lemma 2 (Eq. (30)), Eq. (31))**:
  - `gaussParetoPDFReal`, `gaussParetoPDFReal_neg`, `measurable_gaussParetoPDFReal`,
    `cdf_mul_gaussPareto_of_pos`, `cdf_mul_gaussPareto_of_neg`, `cdf_mul_gaussPareto_zero`,
    `tendsto_cdf_mul_gaussPareto_nhdsWithin_Ioi_zero`,
    `tendsto_cdf_mul_gaussPareto_nhdsWithin_Iio_zero`, `continuous_cdf_mul_gaussPareto`,
    `intervalIntegral_rpow_mul_exp_neg_sq`, `hasDerivAt_cdf_mul_gaussPareto`: Appendix A CDF
    derivation, continuity at `0`, incomplete-gamma substitution, and differentiation.
  - `lemma2_gaussPareto_integrable`, `lemma2_gaussPareto_map_mul_eq_withDensity`,
    `lemma2_gaussPareto_hasPDF`, `lemma2_gaussPareto_pdf_ae_eq`: Lemma 2 law/PDF results.
  - `tendsto_gaussParetoPDFReal_div_powerLaw`, `tendsto_gaussParetoPDFReal_div_powerLaw_atBot`,
    `integral_mul_gaussPareto`, `variance_mul_gaussPareto`, `tendsto_gaussPareto_variance`,
    `strictAntiOn_gaussPareto_variance`: power-law asymptotic (Eq. (31)) and moments.

## Source correspondence (`main.tex`)

* Eq. (28) (`main.tex:510-514`): `gaussStudentTPDFReal`,
  `rohatgiIndepPDF_gaussStudentT`, `map_mul_eq_withDensity_gaussStudentT`,
  `gaussStudentTPDFReal_eq_setIntegral_Ioi`, `gaussStudentTPDFReal_zero_mean_eq_two_mul_Ioi`, and
  `erratum_gaussStudentT_folded_printed_false`.
* Moments and limit (`main.tex:529-534`): `integral_mul_gaussStudentT`,
  `variance_mul_gaussStudentT`, `variance_mul_gaussStudentT_zero_mean`,
  `tendsto_gaussStudentT_variance_zero_mean`, and `erratum_gaussStudentT_variance_printed_false`.
* Lemma 2 (Eq. (30)) & Appendix A (`main.tex:559-570,805-885`): `gaussParetoPDFReal`,
  `cdf_mul_gaussPareto_of_pos`, `cdf_mul_gaussPareto_of_neg`, `cdf_mul_gaussPareto_zero`,
  `continuous_cdf_mul_gaussPareto`, `intervalIntegral_rpow_mul_exp_neg_sq`,
  `hasDerivAt_cdf_mul_gaussPareto`, `lemma2_gaussPareto_*`.
* Asymptotic (Eq. (31)) & moments (`main.tex:572-587`):
  `tendsto_gaussParetoPDFReal_div_powerLaw*`, `integral_mul_gaussPareto`,
  `variance_mul_gaussPareto`, `tendsto_gaussPareto_variance`, `strictAntiOn_gaussPareto_variance`.

## Formalization notes

* Note #3 (`main.tex:513`): the folded `(0, ∞)` equality in Eq. (28) prints
  `2 * exp(-(x - μX)^2 / (2 * σX^2))`, valid only for `μX = 0`; folding `(-∞, 0)` yields
  `exp(-(x + μX)^2 / (2 * σX^2))`, and for `μX > 0, σX > 0, nY > 0, z ≠ 0` the printed form
  strictly exceeds the true PDF.
* Note #4 (`main.tex:531`): `Var(Z) = nY / (nY - 2) * σX^2` holds only for `μX = 0`, omitting
  `μX^2 * nY / (nY - 2)` when `μX ≠ 0`; the true variance is `nY / (nY - 2) * (σX^2 + μX^2)`.
* Appendix A (`main.tex:870`): for `z < 0`, the intermediate differentiation step omits `1 / θY`
  on `fX(z / θY)` and prints `-aY`, self-correcting in `main.tex:872-875`; Lemma 2 holds.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_13487

/-! ### 1. Gaussian and Student's t Product (§4.1, Eq. (28), Notes #3–4) -/

section GaussianStudentT

private lemma gaussianVar_ne_zero {σX : ℝ} (hσX : 0 < σX) :
    NNReal.mk (σX ^ 2) (sq_nonneg σX) ≠ 0 := by
  intro h
  exact (sq_pos_of_pos hσX).ne' (congrArg NNReal.toReal h)

private lemma isProb_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μX σX : ℝ} (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P) :
    IsProbabilityMeasure P := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  change HasLaw X (gaussianReal μX v) P at hX
  exact hX.isProbabilityMeasure

private lemma prod_fst_snd_law (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    HasLaw Prod.fst μ (μ.prod ν) ∧ HasLaw Prod.snd ν (μ.prod ν) ∧
      IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  refine ⟨⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩,
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul, measure_univ, one_smul]
  exact Measure.map_id

private lemma gaussianPDFReal_sq {μX σX : ℝ} (hσX : 0 < σX) (x : ℝ) :
    gaussianPDFReal μX ⟨σX ^ 2, sq_nonneg σX⟩ x =
      (√(2 * π) * σX)⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  change gaussianPDFReal μX v x = _
  rw [gaussianPDFReal_def]
  have hsqrt : √(2 * π * (v : ℝ)) = √(2 * π) * σX := by
    change √(2 * π * σX ^ 2) = √(2 * π) * σX
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσX.le]
  rw [hsqrt]; rfl

private lemma hasLaw_gaussian_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μX σX : ℝ} (hσX : 0 < σX)
    (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P) :
    HasLaw X (volume.withDensity fun x ↦
      ENNReal.ofReal (gaussianPDFReal μX ⟨σX ^ 2, sq_nonneg σX⟩ x)) P := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  change HasLaw X (gaussianReal μX v) P at hX
  rw [gaussianReal_of_var_ne_zero μX (gaussianVar_ne_zero hσX), gaussianPDF_def μX v] at hX
  exact hX

private lemma hasLaw_studentT_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {nY : ℝ} (hY : HasLaw Y (studentTMeasure nY) P) :
    HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (studentTPDFReal nY y)) P := by
  rw [studentTMeasure_def] at hY
  rwa [show studentTPDF nY = fun y ↦ ENNReal.ofReal (studentTPDFReal nY y) from
    funext (studentTPDF_eq_ofReal nY)] at hY

/-- Probability density function of the product `Z = X * Y` of independent Gaussian
`N(μX, σX²)` and Student's t `t(nY)` random variables (Eq. (28), `main.tex:512`). -/
def gaussStudentTPDFReal (μX σX nY z : ℝ) : ℝ :=
  (Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
    ∫ x : ℝ, |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
      (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))

/-- Definitional unfolding of `gaussStudentTPDFReal`. -/
theorem gaussStudentTPDFReal_def (μX σX nY z : ℝ) :
    gaussStudentTPDFReal μX σX nY z =
      (Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
        ∫ x : ℝ, |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by rfl

private lemma gaussStudentT_const_pos {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY) :
    0 < Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2)) := by
  have hg1 : 0 < Real.Gamma ((nY + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (nY / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Nonnegativity of `gaussStudentTPDFReal` for `0 < σX` and `0 < nY`. -/
theorem gaussStudentTPDFReal_nonneg (μX : ℝ) {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (z : ℝ) : 0 ≤ gaussStudentTPDFReal μX σX nY z := by
  rw [gaussStudentTPDFReal_def]
  refine mul_nonneg (gaussStudentT_const_pos hσX hnY).le (integral_nonneg fun x ↦ ?_)
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) (Real.exp_pos _).le)
    (Real.rpow_nonneg (by positivity) _)

/-- Symmetry of `gaussStudentTPDFReal` around zero (`main.tex:537`). -/
theorem gaussStudentTPDFReal_neg (μX σX nY z : ℝ) :
    gaussStudentTPDFReal μX σX nY (-z) = gaussStudentTPDFReal μX σX nY z := by
  simp only [gaussStudentTPDFReal_def, neg_sq]

private lemma gaussStudentT_const_eq (σX nY : ℝ) :
    (√(2 * π) * σX)⁻¹ * (Real.Gamma ((nY + 1) / 2) / (√(nY * π) * Real.Gamma (nY / 2))) =
      Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2)) := by
  have hsqrt : √(2 * π) * √(nY * π) = π * √(2 * nY) := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * π * (nY * π) = π * π * (2 * nY) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self Real.pi_pos.le]
  rw [inv_eq_one_div, div_mul_div_comm, one_mul,
    show √(2 * π) * σX * (√(nY * π) * Real.Gamma (nY / 2)) =
      (√(2 * π) * √(nY * π)) * σX * Real.Gamma (nY / 2) by ring, hsqrt]
  ring

private lemma integrable_rohatgi_gaussStudentT_of_ne_zero (μX : ℝ) {σX nY z : ℝ}
    (hσX : 0 < σX) (hnY : 0 < nY) (hz : z ≠ 0) :
    Integrable (fun x : ℝ ↦
      |x|⁻¹ * gaussianPDFReal μX ⟨σX ^ 2, sq_nonneg σX⟩ x * studentTPDFReal nY (z / x))
      volume := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  let cX : ℝ := (√(2 * π) * σX)⁻¹
  let cY : ℝ := Real.Gamma ((nY + 1) / 2) / (√(nY * π) * Real.Gamma (nY / 2))
  let M : ℝ := cX * cY * (z ^ 2 / nY) ^ (-((nY + 1) / 2))
  have hcX_pos : 0 < cX := by positivity
  have hcY_pos : 0 < cY := studentT_const_pos hnY
  have hM_nn : 0 ≤ M := by positivity
  change Integrable (fun x : ℝ ↦ |x|⁻¹ * gaussianPDFReal μX v x * studentTPDFReal nY (z / x))
    volume
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
      |x|⁻¹ * gaussianPDFReal μX v x * studentTPDFReal nY (z / x)) volume :=
    ((continuous_abs.measurable.inv.mul (measurable_gaussianPDFReal μX v)).mul
      ((measurable_studentTPDFReal nY).comp (measurable_const.div measurable_id))
      ).aestronglyMeasurable
  have hdom : Integrable (fun x ↦
      cY * gaussianPDFReal μX v x + (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M) x) volume :=
    ((integrable_gaussianPDFReal μX v).const_mul cY).add
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg x))
    (gaussianPDFReal_nonneg μX v x)) (studentTPDFReal_nonneg nY (z / x)))]
  have hX_le : gaussianPDFReal μX v x ≤ cX := by
    change gaussianPDFReal μX ⟨σX ^ 2, sq_nonneg σX⟩ x ≤ cX
    rw [gaussianPDFReal_sq hσX x]
    exact mul_le_of_le_one_right hcX_pos.le (Real.exp_le_one_iff.mpr (by
      rw [neg_div, neg_nonpos]; exact div_nonneg (sq_nonneg _) (by positivity)))
  have hY_le : ∀ y : ℝ, studentTPDFReal nY y ≤ cY := fun y ↦ by
    rw [studentTPDFReal_of_pos hnY y]
    exact mul_le_of_le_one_right hcY_pos.le (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [div_nonneg (sq_nonneg y) hnY.le]) (by linarith))
  by_cases hx1 : |x| ≤ 1
  · rw [indicator_of_mem (abs_le.mp hx1)]
    have hfirst_nn : 0 ≤ cY * gaussianPDFReal μX v x :=
      mul_nonneg hcY_pos.le (gaussianPDFReal_nonneg μX v x)
    suffices |x|⁻¹ * gaussianPDFReal μX v x * studentTPDFReal nY (z / x) ≤ M by linarith
    by_cases hx0 : x = 0
    · simp [hx0, hM_nn]
    · have habs_pos : 0 < |x| := abs_pos.mpr hx0
      have hpow_le : (1 + (z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) ≤
          ((z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpow_eq : ((z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) =
          (z ^ 2 / nY) ^ (-((nY + 1) / 2)) * |x| ^ (nY + 1) := by
        rw [show (z / x) ^ 2 / nY = (z ^ 2 / nY) * (|x| ^ 2)⁻¹ by rw [sq_abs, div_pow]; ring,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast |x| 2,
          ← Real.rpow_mul habs_pos.le,
          show ((2 : ℕ) : ℝ) * ((nY + 1) / 2) = nY + 1 by push_cast; ring]
      have hxpow : |x|⁻¹ * |x| ^ (nY + 1) ≤ 1 := by
        rw [Real.rpow_add habs_pos, Real.rpow_one, mul_comm (|x| ^ nY) |x|, ← mul_assoc,
          inv_mul_cancel₀ habs_pos.ne', one_mul]
        exact Real.rpow_le_one habs_pos.le hx1 hnY.le
      calc
        |x|⁻¹ * gaussianPDFReal μX v x * studentTPDFReal nY (z / x)
            ≤ |x|⁻¹ * cX * (cY * ((z ^ 2 / nY) ^ (-((nY + 1) / 2)) * |x| ^ (nY + 1))) := by
              rw [studentTPDFReal_of_pos hnY (z / x)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hX_le (inv_nonneg.mpr habs_pos.le))
                (by rw [← hpow_eq]; exact mul_le_mul_of_nonneg_left hpow_le hcY_pos.le)
                (by positivity) (by positivity)
        _ = M * (|x|⁻¹ * |x| ^ (nY + 1)) := by simp only [M]; ring
        _ ≤ M := (mul_le_mul_of_nonneg_left hxpow hM_nn).trans_eq (mul_one M)
  · have hinv_le : |x|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_le.mp hx1).le
    rw [indicator_of_notMem (fun h ↦ hx1 (abs_le.mpr h)), add_zero]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (gaussianPDFReal_nonneg μX v x))
      (hY_le (z / x)) (studentTPDFReal_nonneg nY (z / x))
      (mul_nonneg zero_le_one (gaussianPDFReal_nonneg μX v x))
    linarith

private lemma not_integrableOn_inv_mul_exp_Ioi (μX : ℝ) {σX : ℝ} (hσX : 0 < σX) :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)))
      (Ioi (0 : ℝ)) volume := by
  intro hint
  have hIoc : IntegrableOn (fun x : ℝ ↦ x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)))
      (Ioc (0 : ℝ) 1) volume := hint.mono_set fun _ hx ↦ hx.1
  let B : ℝ := (|μX| + 1) ^ 2
  let c : ℝ := Real.exp (-B / (2 * σX ^ 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc (0 : ℝ) 1) volume := by
    refine (hIoc.const_mul c⁻¹).mono' measurable_id.inv.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ ?_))
    have h3 : |x - μX| ≤ |μX| + 1 := by
      have h2 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
      linarith [abs_sub x μX]
    have hle : (x - μX) ^ 2 ≤ B := by
      rw [← sq_abs (x - μX)]
      exact sq_le_sq' (by linarith [abs_nonneg (x - μX)]) h3
    have hce : c ≤ Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le)]
    calc
      x⁻¹ = c⁻¹ * (x⁻¹ * c) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hce (inv_nonneg.mpr hx.1.le))
          (inv_nonneg.mpr hc_pos.le)
  rcases (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int) with h01 | hmem
  · norm_num at h01
  · exact hmem (by simp)

private lemma integrable_gaussStudentT_integrand_iff (μX : ℝ) {σX nY z : ℝ}
    (hσX : 0 < σX) (hnY : 0 < nY) :
    Integrable (fun x : ℝ ↦
      |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) volume ↔ z ≠ 0 := by
  constructor
  · intro hint hz; subst hz
    refine not_integrableOn_inv_mul_exp_Ioi μX hσX (hint.integrableOn.congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi)
    dsimp only; rw [abs_of_pos hx]; simp
  · intro hz
    have hint := integrable_rohatgi_gaussStudentT_of_ne_zero μX hσX hnY hz
    let k : ℝ :=
      (√(2 * π) * σX)⁻¹ * (Real.Gamma ((nY + 1) / 2) / (√(nY * π) * Real.Gamma (nY / 2)))
    have hk_pos : 0 < k := mul_pos (by positivity) (studentT_const_pos hnY)
    refine (hint.const_mul k⁻¹).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [gaussianPDFReal_sq hσX x, studentTPDFReal_of_pos hnY (z / x),
      show (z / x) ^ 2 / nY = z ^ 2 / (nY * x ^ 2) by ring]
    simp only [k]
    field_simp [hk_pos.ne', (studentT_const_pos hnY).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', hσX.ne']

/-- Identification of the independent Rohatgi product integral for `gaussianPDFReal` and
`studentTPDFReal` with `gaussStudentTPDFReal` (Eq. (28), `main.tex:512`). -/
theorem rohatgiIndepPDF_gaussStudentT (μX : ℝ) {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (z : ℝ) :
    rohatgiIndepPDF (gaussianPDFReal μX ⟨σX ^ 2, sq_nonneg σX⟩) (studentTPDFReal nY) z =
      gaussStudentTPDFReal μX σX nY z := by
  rw [rohatgiIndepPDF_def, gaussStudentTPDFReal_def]
  let k : ℝ :=
    (√(2 * π) * σX)⁻¹ * (Real.Gamma ((nY + 1) / 2) / (√(nY * π) * Real.Gamma (nY / 2)))
  have hfun : (fun x : ℝ ↦ |x|⁻¹ * gaussianPDFReal μX ⟨σX ^ 2, sq_nonneg σX⟩ x *
      studentTPDFReal nY (z / x)) = fun x : ℝ ↦
      k * (|x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) := by
    ext x
    rw [gaussianPDFReal_sq hσX x, studentTPDFReal_of_pos hnY (z / x),
      show (z / x) ^ 2 / nY = z ^ 2 / (nY * x ^ 2) by ring]
    simp only [k]; ring
  rw [hfun, integral_const_mul]
  simp only [k]
  rw [gaussStudentT_const_eq σX nY]

/-- Borel measurability of `gaussStudentTPDFReal`. -/
theorem measurable_gaussStudentTPDFReal (μX σX nY : ℝ) :
    Measurable (gaussStudentTPDFReal μX σX nY) := by
  have hprod : Measurable (fun p : ℝ × ℝ ↦
      |p.2|⁻¹ * Real.exp (-(p.2 - μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + p.1 ^ 2 / (nY * p.2 ^ 2)) ^ (-((nY + 1) / 2))) :=
    ((continuous_abs.measurable.comp measurable_snd).inv.mul
      (((measurable_snd.sub measurable_const).pow_const 2).neg.div_const _).exp).mul
      ((measurable_const.add ((measurable_fst.pow_const 2).div
        (measurable_const.mul (measurable_snd.pow_const 2)))).pow_const _)
  rw [show gaussStudentTPDFReal μX σX nY = fun z : ℝ ↦
      (Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
        ∫ x : ℝ, |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) from
    funext (gaussStudentTPDFReal_def μX σX nY)]
  exact measurable_const.mul hprod.stronglyMeasurable.integral_prod_right.measurable

/-- Law of the product `X * Y` of independent `N(μX, σX²)` and `t(nY)` random variables
(Eq. (28), `main.tex:512`). -/
theorem map_mul_eq_withDensity_gaussStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (gaussStudentTPDFReal μX σX nY z)) := by
  have _ : IsProbabilityMeasure P := isProb_of_hasLaw_gaussian hX
  rw [IndepFun.map_mul_eq_withDensity hXY hXm hYm
    (measurable_gaussianPDFReal μX _) (measurable_studentTPDFReal nY)
    (gaussianPDFReal_nonneg μX _) (studentTPDFReal_nonneg nY)
    (hasLaw_gaussian_withDensity hσX hX) (hasLaw_studentT_withDensity hY)]
  exact withDensity_congr_ae (ae_of_all _ fun z ↦
    congrArg ENNReal.ofReal (rohatgiIndepPDF_gaussStudentT μX hσX hnY z))

/-- Existence of a Lebesgue density (`HasPDF`) for the product of independent Gaussian and
Student's t random variables. -/
theorem hasPDF_mul_gaussStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume := by
  have _ : IsProbabilityMeasure P := isProb_of_hasLaw_gaussian hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_gaussStudentTPDFReal μX σX nY).ennreal_ofReal.aemeasurable
    ⟨(hXm.mul hYm).aemeasurable,
      map_mul_eq_withDensity_gaussStudentT hσX hnY hXY hXm hYm hX hY⟩

/-- Almost-everywhere identification of `pdf (X * Y) P` with `gaussStudentTPDFReal`. -/
theorem pdf_mul_gaussStudentT_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (gaussStudentTPDFReal μX σX nY z) := by
  have _ : IsProbabilityMeasure P := isProb_of_hasLaw_gaussian hX
  filter_upwards [IndepFun.pdf_mul_ae_eq hXY hXm hYm (measurable_gaussianPDFReal μX _)
    (measurable_studentTPDFReal nY) (gaussianPDFReal_nonneg μX _) (studentTPDFReal_nonneg nY)
    (hasLaw_gaussian_withDensity hσX hX) (hasLaw_studentT_withDensity hY)] with z hz
  rw [hz, rohatgiIndepPDF_gaussStudentT μX hσX hnY z]

private lemma integrableOn_gaussStudentT_piece (μX : ℝ) {σX nY z : ℝ}
    (hσX : 0 < σX) (hnY : 0 < nY) (hz : z ≠ 0) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
      (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) (Ioi (0 : ℝ)) volume := by
  refine ((integrable_gaussStudentT_integrand_iff μX hσX hnY).mpr hz).integrableOn.congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos hx]

/-- Repaired folded `(0, ∞)` representation of `gaussStudentTPDFReal` for general `μX`: the
reflection of `(-∞, 0)` contributes `exp(-(x + μX)² / (2 σX²))` (`main.tex:513`). -/
theorem gaussStudentTPDFReal_eq_setIntegral_Ioi (μX : ℝ) {σX nY : ℝ}
    (hσX : 0 < σX) (hnY : 0 < nY) (z : ℝ) :
    gaussStudentTPDFReal μX σX nY z =
      (Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
        ∫ x in Ioi (0 : ℝ), x⁻¹ *
          (Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) + Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2))) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by
  rw [gaussStudentTPDFReal_def]
  congr 1
  by_cases hz : z = 0
  · subst hz
    have hnot_lhs : ¬ Integrable (fun x : ℝ ↦ |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + (0 : ℝ) ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) volume := by
      rw [integrable_gaussStudentT_integrand_iff μX hσX hnY]; exact not_not.mpr rfl
    have hnot_rhs : ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹ *
        (Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) + Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2))) *
        (1 + (0 : ℝ) ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) (Ioi (0 : ℝ)) volume := by
      intro hint
      refine not_integrableOn_inv_mul_exp_Ioi μX hσX (hint.mono' (by fun_prop)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_)))
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hx.le) (Real.exp_pos _).le)]
      simp only [zero_pow two_ne_zero, zero_div, add_zero, Real.one_rpow, mul_one]
      nlinarith [inv_nonneg.mpr hx.le, (Real.exp_pos (-(x + μX) ^ 2 / (2 * σX ^ 2))).le]
    rw [integral_undef hnot_lhs, integral_undef hnot_rhs]
  · have hint := (integrable_gaussStudentT_integrand_iff μX hσX hnY).mpr hz
    have hsplit : (∫ x : ℝ, |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) =
        (∫ x in Iio (0 : ℝ), |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) +
        ∫ x in Ioi (0 : ℝ), |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by
      have h1 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn
        hint.integrableOn
      rw [← setIntegral_congr_set Iio_ae_eq_Iic] at h1
      exact h1.symm
    have hneg : (∫ x in Iio (0 : ℝ), |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) =
        ∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by
      have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        measurableEmbedding_neg (fun x : ℝ ↦ x⁻¹ * Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) (Ioi (0 : ℝ))
      rw [hpre] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
      rw [abs_of_neg hx, neg_sq, show (-x + μX) ^ 2 = (x - μX) ^ 2 by ring]
    have hpos : (∫ x in Ioi (0 : ℝ), |x|⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) =
        ∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos hx]
    have hi1 : IntegrableOn (fun x : ℝ ↦ x⁻¹ * Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) (Ioi (0 : ℝ)) volume := by
      simpa only [sub_neg_eq_add] using integrableOn_gaussStudentT_piece (-μX) hσX hnY hz
    have hi2 := integrableOn_gaussStudentT_piece μX hσX hnY hz
    rw [hsplit, hneg, hpos, add_comm, ← integral_add hi2 hi1]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring

/-- Zero-mean (`μX = 0`) folded `(0, ∞)` formula in Eq. (28) (`main.tex:513`). -/
theorem gaussStudentTPDFReal_zero_mean_eq_two_mul_Ioi {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (z : ℝ) :
    gaussStudentTPDFReal 0 σX nY z =
      (2 * Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
        ∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-x ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by
  rw [gaussStudentTPDFReal_eq_setIntegral_Ioi 0 hσX hnY z]
  have hfun : (fun x : ℝ ↦ x⁻¹ *
      (Real.exp (-(x - 0) ^ 2 / (2 * σX ^ 2)) + Real.exp (-(x + 0) ^ 2 / (2 * σX ^ 2))) *
      (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) = fun x : ℝ ↦
      2 * (x⁻¹ * Real.exp (-x ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) := by
    ext x; simp only [sub_zero, add_zero]; ring
  rw [hfun, integral_const_mul]; ring

/-- The folded `(0, ∞)` density formula as printed in Eq. (28) (`main.tex:513`), which
omits the reflected `exp(-(x + μX)² / (2 σX²))` term when `μX ≠ 0`. -/
def printedFoldedGaussStudentTPDFReal (μX σX nY z : ℝ) : ℝ :=
  (2 * Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
    ∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
      (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))

/-- Definitional unfolding of `printedFoldedGaussStudentTPDFReal`. -/
theorem printedFoldedGaussStudentTPDFReal_def (μX σX nY z : ℝ) :
    printedFoldedGaussStudentTPDFReal μX σX nY z =
      (2 * Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
        ∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by rfl

/-- Erratum #3 (general positive-mean form, `main.tex:513`): whenever `0 < μX`, `0 < σX`,
`0 < nY`, and `z ≠ 0`, the true density is strictly smaller than the printed folded `(0, ∞)`
expression. -/
theorem erratum_gaussStudentT_folded_printed_lt {μX σX nY z : ℝ}
    (hμX : 0 < μX) (hσX : 0 < σX) (hnY : 0 < nY) (hz : z ≠ 0) :
    gaussStudentTPDFReal μX σX nY z < printedFoldedGaussStudentTPDFReal μX σX nY z := by
  rw [gaussStudentTPDFReal_eq_setIntegral_Ioi μX hσX hnY z, printedFoldedGaussStudentTPDFReal_def]
  let C : ℝ := Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))
  have hC_pos : 0 < C := gaussStudentT_const_pos hσX hnY
  have hi_minus := integrableOn_gaussStudentT_piece μX hσX hnY hz
  have hi_plus : IntegrableOn (fun x : ℝ ↦ x⁻¹ * Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2)) *
      (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) (Ioi (0 : ℝ)) volume := by
    simpa only [sub_neg_eq_add] using integrableOn_gaussStudentT_piece (-μX) hσX hnY hz
  let d : ℝ → ℝ := fun x ↦ x⁻¹ *
    (Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) - Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2))) *
    (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))
  have hi_diff : IntegrableOn d (Ioi (0 : ℝ)) volume :=
    (hi_minus.sub hi_plus).congr_fun (fun x _ ↦ by simp only [d, Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hpos_pt : ∀ x ∈ Ioi (0 : ℝ), 0 < d x := fun x hx ↦ by
    have hlt_exp : Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2)) <
        Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith [mul_pos hx hμX]) (by positivity))
    exact mul_pos (mul_pos (inv_pos.mpr hx) (sub_pos.mpr hlt_exp))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hdiff_pos : 0 < ∫ x in Ioi (0 : ℝ), d x := by
    rw [integral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun x hx ↦ (hpos_pt x hx).le)) hi_diff]
    have hmeas : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    exact hmeas.trans_le (measure_mono fun x hx ↦ (hpos_pt x hx).ne')
  have hfold : (∫ x in Ioi (0 : ℝ), x⁻¹ *
        (Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) + Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2))) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) =
      (∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) +
      ∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by
    rw [← integral_add hi_minus hi_plus]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have heq : (∫ x in Ioi (0 : ℝ), d x) =
      (∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))) -
      ∫ x in Ioi (0 : ℝ), x⁻¹ * Real.exp (-(x + μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by
    rw [← integral_sub hi_minus hi_plus]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp only [d]; ring
  change C * _ < (2 * Real.Gamma ((nY + 1) / 2) /
    (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) * _
  rw [mul_div_assoc, show Real.Gamma ((nY + 1) / 2) /
    (π * σX * √(2 * nY) * Real.Gamma (nY / 2)) = C from rfl, hfold]
  nlinarith [hdiff_pos, heq]

/-- Erratum #3 (general nonzero-mean form, `main.tex:513`): for any `μX ≠ 0`, `0 < σX`,
`0 < nY`, and `z ≠ 0`, `gaussStudentTPDFReal` differs from `printedFoldedGaussStudentTPDFReal`. -/
theorem erratum_gaussStudentT_folded_printed_ne {μX σX nY z : ℝ}
    (hμX : μX ≠ 0) (hσX : 0 < σX) (hnY : 0 < nY) (hz : z ≠ 0) :
    gaussStudentTPDFReal μX σX nY z ≠ printedFoldedGaussStudentTPDFReal μX σX nY z := by
  rcases lt_or_gt_of_ne hμX with hneg | hpos
  · have hsym : gaussStudentTPDFReal (-μX) σX nY z = gaussStudentTPDFReal μX σX nY z := by
      simp only [gaussStudentTPDFReal_def]
      congr 1
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        measurableEmbedding_neg (fun x : ℝ ↦ |x|⁻¹ * Real.exp (-(x - (-μX)) ^ 2 / (2 * σX ^ 2)) *
          (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)))
      rw [← hcomp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [abs_neg, neg_sq, show (-x - (-μX)) ^ 2 = (x - μX) ^ 2 by ring]
    have hsum : printedFoldedGaussStudentTPDFReal μX σX nY z +
          printedFoldedGaussStudentTPDFReal (-μX) σX nY z =
        2 * gaussStudentTPDFReal μX σX nY z := by
      rw [printedFoldedGaussStudentTPDFReal_def, printedFoldedGaussStudentTPDFReal_def,
        gaussStudentTPDFReal_eq_setIntegral_Ioi μX hσX hnY z, ← mul_add,
        ← integral_add (integrableOn_gaussStudentT_piece μX hσX hnY hz)
          (integrableOn_gaussStudentT_piece (-μX) hσX hnY hz),
        mul_div_assoc, mul_assoc]
      refine congrArg _ (congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_))
      rw [sub_neg_eq_add]; ring
    have hlt := erratum_gaussStudentT_folded_printed_lt (neg_pos.mpr hneg) hσX hnY hz
    rw [hsym] at hlt
    linarith
  · exact (erratum_gaussStudentT_folded_printed_lt hpos hσX hnY hz).ne

/-- Erratum #3 (concrete witness at `μX = 1, σX = 1, nY = 1, z = 1`): the true Gaussian–Student's
t product PDF is strictly smaller than the printed folded `(0, ∞)` formula. -/
theorem erratum_gaussStudentT_folded_printed_false :
    gaussStudentTPDFReal 1 1 1 1 < printedFoldedGaussStudentTPDFReal 1 1 1 1 :=
  erratum_gaussStudentT_folded_printed_lt one_pos one_pos one_pos one_ne_zero

/-- Expectation of the product `X * Y` of independent `N(μX, σX²)` and `t(nY)` random variables
for `1 < nY` (`main.tex:531`). -/
theorem integral_mul_gaussStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hnY : 1 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  change HasLaw X (gaussianReal μX v) P at hX
  have hX_int : Integrable X P :=
    hX.integrable_comp ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl)
  have hY_int : Integrable Y P :=
    hY.integrable_comp ((integrable_id_studentTMeasure_iff (by linarith)).mpr hnY)
  rw [IndepFun.integral_mul_eq hXY hX_int hY_int, hY.integral_eq,
    integral_id_studentTMeasure, mul_zero]

/-- True general variance of the product `X * Y` of independent `N(μX, σX²)` and `t(nY)` random
variables for `2 < nY`: `Var(X * Y) = nY / (nY - 2) * (σX ^ 2 + μX ^ 2)`. -/
theorem variance_mul_gaussStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hnY : 2 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    Var[fun ω ↦ X ω * Y ω; P] = nY / (nY - 2) * (σX ^ 2 + μX ^ 2) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  change HasLaw X (gaussianReal μX v) P at hX
  have _ : IsProbabilityMeasure (studentTMeasure nY) :=
    isProbabilityMeasure_studentTMeasure (by linarith)
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_lp : MemLp X 2 P := hX.memLp_comp (memLp_id_gaussianReal' 2 (by norm_num))
  have hY_lp : MemLp Y 2 P := hY.memLp_comp (f := id) (by
    have h2 : ((2 : ℕ) : ℝ) < nY := by simpa using hnY
    simpa using (memLp_id_natCast_studentTMeasure_iff (by linarith) 2).mpr h2)
  have hEX : ∫ ω, X ω ∂P = μX := by rw [hX.integral_eq, integral_id_gaussianReal]
  have hEY : ∫ ω, Y ω ∂P = 0 := by rw [hY.integral_eq, integral_id_studentTMeasure]
  have hVX : Var[X; P] = σX ^ 2 := by rw [hX.variance_eq, variance_id_gaussianReal]; rfl
  have hVY : Var[Y; P] = nY / (nY - 2) := by rw [hY.variance_eq, variance_id_studentTMeasure hnY]
  rw [IndepFun.variance_mul_eq_add hXY hX_lp hY_lp, hEX, hEY, hVX, hVY]
  ring

/-- Zero-mean (`μX = 0`) variance formula in `main.tex:531`:
`Var(X * Y) = nY / (nY - 2) * σX ^ 2`. -/
theorem variance_mul_gaussStudentT_zero_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX nY : ℝ} (hnY : 2 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    Var[fun ω ↦ X ω * Y ω; P] = nY / (nY - 2) * σX ^ 2 := by
  simpa using variance_mul_gaussStudentT hnY hXY hX hY

private lemma tendsto_div_sub_two : Tendsto (fun n : ℝ ↦ n / (n - 2)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℝ ↦ 1 + 2 / (n - 2)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with n hn
  have hne : n - 2 ≠ 0 := by linarith
  field_simp [hne]; ring

/-- As `nY → ∞`, the Gaussian–Student's t product variance decreases to `σX ^ 2 + μX ^ 2`. -/
theorem tendsto_gaussStudentT_variance (μX σX : ℝ) :
    Tendsto (fun nY : ℝ ↦ nY / (nY - 2) * (σX ^ 2 + μX ^ 2)) atTop (𝓝 (σX ^ 2 + μX ^ 2)) := by
  simpa only [one_mul] using tendsto_div_sub_two.mul tendsto_const_nhds

/-- Zero-mean asymptotic variance limit (`main.tex:534`): as `nY → ∞`, `nY / (nY - 2) * σX ^ 2`
tends to `σX ^ 2`. -/
theorem tendsto_gaussStudentT_variance_zero_mean (σX : ℝ) :
    Tendsto (fun nY : ℝ ↦ nY / (nY - 2) * σX ^ 2) atTop (𝓝 (σX ^ 2)) := by
  simpa using tendsto_gaussStudentT_variance 0 σX

/-- For `0 < σX`, the Gaussian–Student's t product variance is strictly decreasing in
`nY ∈ (2, ∞)`. -/
theorem strictAntiOn_gaussStudentT_variance (μX : ℝ) {σX : ℝ} (hσX : 0 < σX) :
    StrictAntiOn (fun nY : ℝ ↦ nY / (nY - 2) * (σX ^ 2 + μX ^ 2)) (Ioi (2 : ℝ)) := by
  intro a ha b hb hab
  have hdiv : b / (b - 2) < a / (a - 2) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)]
    nlinarith
  exact mul_lt_mul_of_pos_right hdiv (by positivity)

/-- Erratum #4 (general parameter form, `main.tex:531`): whenever `μX ≠ 0`, `0 < σX`, and
`2 < nY`, the true variance disagrees with the printed formula `nY / (nY - 2) * σX ^ 2`. -/
theorem erratum_gaussStudentT_variance_printed_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hμX : μX ≠ 0) (hnY : 2 < nY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    Var[fun ω ↦ X ω * Y ω; P] ≠ nY / (nY - 2) * σX ^ 2 := by
  rw [variance_mul_gaussStudentT hnY hXY hX hY]
  have hlt : nY / (nY - 2) * σX ^ 2 < nY / (nY - 2) * (σX ^ 2 + μX ^ 2) :=
    mul_lt_mul_of_pos_left (lt_add_of_pos_right (σX ^ 2) (sq_pos_of_ne_zero hμX))
      (div_pos (by linarith) (by linarith))
  exact hlt.ne'

/-- Erratum #4 (concrete product-space witness at `μX = 1, σX = 1, nY = 4`, `main.tex:531`):
on `(gaussianReal 1 1).prod (studentTMeasure 4)`, the true product variance is `4`, whereas the
printed formula gives `2`. -/
theorem erratum_gaussStudentT_variance_printed_false :
    Var[fun p : ℝ × ℝ ↦ p.1 * p.2; (gaussianReal 1 1).prod (studentTMeasure 4)] ≠
      (4 : ℝ) / (4 - 2) * 1 ^ 2 := by
  have _ : IsProbabilityMeasure (studentTMeasure 4) :=
    isProbabilityMeasure_studentTMeasure (by norm_num)
  have hv : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Subtype.ext (by norm_num)
  rcases prod_fst_snd_law (gaussianReal 1 1) (studentTMeasure 4) with ⟨hX, hY, hXY⟩
  exact erratum_gaussStudentT_variance_printed_ne one_ne_zero (by norm_num) hXY (hv ▸ hX) hY

end GaussianStudentT

/-! ### 2. Gaussian and Pareto Product, Lemma 2 (Eq. (30)), and Appendix A -/

section GaussianPareto

/-- Probability density function of the product `Z = X * Y` of independent `N(0, σX²)` and
`Pareto(θY, aY)` random variables (Lemma 2, Eq. (30), `main.tex:566`), using
`TauCeti.lowerIncompleteGamma` for `γ(α, x) = ∫ t in 0..x, t ^ (α - 1) * exp (-t)` and extended
by `0` at `z = 0`. -/
def gaussParetoPDFReal (σX aY θY z : ℝ) : ℝ :=
  if z = 0 then 0 else
    (aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) *
      (2 : ℝ) ^ ((aY - 1) / 2) *
      TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (z ^ 2 / (2 * σX ^ 2 * θY ^ 2))

/-- Definitional unfolding of `gaussParetoPDFReal`. -/
theorem gaussParetoPDFReal_def (σX aY θY z : ℝ) :
    gaussParetoPDFReal σX aY θY z =
      if z = 0 then 0 else
        (aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) *
          (2 : ℝ) ^ ((aY - 1) / 2) *
          TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (z ^ 2 / (2 * σX ^ 2 * θY ^ 2)) := by rfl

/-- Evaluation of `gaussParetoPDFReal` at `z = 0`. -/
theorem gaussParetoPDFReal_zero (σX aY θY : ℝ) : gaussParetoPDFReal σX aY θY 0 = 0 := by
  rw [gaussParetoPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluation of `gaussParetoPDFReal` for `z ≠ 0`. -/
theorem gaussParetoPDFReal_of_ne_zero (σX aY θY : ℝ) {z : ℝ} (hz : z ≠ 0) :
    gaussParetoPDFReal σX aY θY z =
      (aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) *
        (2 : ℝ) ^ ((aY - 1) / 2) *
        TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (z ^ 2 / (2 * σX ^ 2 * θY ^ 2)) := by
  rw [gaussParetoPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Nonnegativity of `gaussParetoPDFReal` for nonnegative parameters `σX, aY, θY`. -/
theorem gaussParetoPDFReal_nonneg {σX aY θY : ℝ} (hσX : 0 ≤ σX) (haY : 0 ≤ aY) (hθY : 0 ≤ θY)
    (z : ℝ) : 0 ≤ gaussParetoPDFReal σX aY θY z := by
  rw [gaussParetoPDFReal_def]
  split_ifs
  · exact le_rfl
  · have h1 : 0 ≤ aY * θY ^ aY * σX ^ aY :=
      mul_nonneg (mul_nonneg haY (Real.rpow_nonneg hθY _)) (Real.rpow_nonneg hσX _)
    have h2 : 0 ≤ √(2 * π) * |z| ^ (aY + 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg z) _)
    exact mul_nonneg (mul_nonneg (div_nonneg h1 h2) (Real.rpow_nonneg zero_le_two _))
      (TauCeti.lowerIncompleteGamma_nonneg _ _)

/-- Even symmetry of `gaussParetoPDFReal`. -/
theorem gaussParetoPDFReal_neg (σX aY θY z : ℝ) :
    gaussParetoPDFReal σX aY θY (-z) = gaussParetoPDFReal σX aY θY z := by
  simp only [gaussParetoPDFReal_def, neg_eq_zero, abs_neg, neg_sq]

/-- Borel measurability of `gaussParetoPDFReal`. -/
theorem measurable_gaussParetoPDFReal (σX aY θY : ℝ) :
    Measurable (gaussParetoPDFReal σX aY θY) := by
  have hg : Measurable (fun z : ℝ ↦
      (aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) * (2 : ℝ) ^ ((aY - 1) / 2) *
        TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (z ^ 2 / (2 * σX ^ 2 * θY ^ 2))) := by
    have hpow : Measurable (fun z : ℝ ↦ √(2 * π) * |z| ^ (aY + 1)) :=
      measurable_const.mul (continuous_abs.measurable.pow_const (aY + 1))
    have hinc : Measurable (fun z : ℝ ↦
        TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (z ^ 2 / (2 * σX ^ 2 * θY ^ 2))) :=
      TauCeti.measurable_lowerIncompleteGamma.comp
        (measurable_const.prodMk ((measurable_id.pow_const 2).div_const (2 * σX ^ 2 * θY ^ 2)))
    exact ((measurable_const.div hpow).mul measurable_const).mul hinc
  have heq : gaussParetoPDFReal σX aY θY =
      fun z : ℝ ↦ if z ∈ ({(0 : ℝ)} : Set ℝ) then 0 else
        (aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) * (2 : ℝ) ^ ((aY - 1) / 2) *
          TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (z ^ 2 / (2 * σX ^ 2 * θY ^ 2)) :=
    funext fun z ↦ by simp [gaussParetoPDFReal_def]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hg

private lemma cdf_mul_gaussPareto_disintegration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (hXY : IndepFun X Y P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) (z : ℝ) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      (∫ x in Iio (0 : ℝ), gaussianPDFReal 0 ⟨σX ^ 2, sq_nonneg σX⟩ x *
          (1 - cdf (paretoMeasure θY aY) (z / x))) +
        ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 ⟨σX ^ 2, sq_nonneg σX⟩ x *
          cdf (paretoMeasure θY aY) (z / x) := by
  have _ : IsProbabilityMeasure P := isProb_of_hasLaw_gaussian hX
  have hY_noAtoms : NullSingletonClass (P.map Y) := by
    rw [hY.map_eq, TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    infer_instance
  rw [cdf_mul_eq_integral_of_indepFun hXY hXm hYm
    (measurable_gaussianPDFReal 0 _) (gaussianPDFReal_nonneg 0 _)
    (hasLaw_gaussian_withDensity hσX hX) hY_noAtoms z, hY.map_eq]

private lemma setIntegral_Iic_gaussianPDFReal_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    ∫ x in Iic u, gaussianPDFReal m v x = cdf (gaussianReal m v) u := by
  rw [cdf_eq_real, gaussianReal_of_var_ne_zero m hv, gaussianPDF_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (gaussianPDFReal_nonneg m v)) measurableSet_Iic
      (measurable_gaussianPDFReal m v).aemeasurable.restrict]

private lemma tendsto_cdf_gaussianReal_div {σX θY : ℝ} (hσX : 0 < σX) :
    Tendsto (fun z : ℝ ↦
      (cdf (gaussianReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) (z / θY) : ℝ)) (𝓝 0)
      (𝓝 (1 / 2)) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := gaussianVar_ne_zero hσX
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hcont : ContinuousAt (fun z : ℝ ↦ (cdf (gaussianReal 0 v) (z / θY) : ℝ)) 0 :=
    ((Measure.continuous_cdf_of_noAtoms (gaussianReal 0 v)).comp
      (continuous_id.div_const θY)).continuousAt
  simpa [v, zero_div, cdf_gaussianReal_self 0 hv] using hcont.tendsto

/-- Appendix A (`main.tex:838-844`): for `z > 0`, the product CDF satisfies
`F_Z(z) = F_X(z / θY) - (θY ^ aY / (√(2 * π) * σX * z ^ aY)) *
  ∫ x in 0..(z / θY), x ^ aY * exp (-x ^ 2 / (2 * σX ^ 2))`. -/
theorem cdf_mul_gaussPareto_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY z : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hz : 0 < z)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      cdf (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) (z / θY) -
        (θY ^ aY / (√(2 * π) * σX * z ^ aY)) *
          ∫ x in (0 : ℝ)..(z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := gaussianVar_ne_zero hσX
  have hdis := cdf_mul_gaussPareto_disintegration hσX hXY hXm hYm hX hY z
  change cdf (P.map (fun ω ↦ X ω * Y ω)) z =
    (∫ x in Iio (0 : ℝ), gaussianPDFReal 0 v x * (1 - cdf (paretoMeasure θY aY) (z / x))) +
      ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * cdf (paretoMeasure θY aY) (z / x) at hdis
  change cdf (P.map (fun ω ↦ X ω * Y ω)) z = cdf (gaussianReal 0 v) (z / θY) -
    (θY ^ aY / (√(2 * π) * σX * z ^ aY)) *
      ∫ x in (0 : ℝ)..(z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))
  have hIio : (∫ x in Iio (0 : ℝ), gaussianPDFReal 0 v x *
      (1 - cdf (paretoMeasure θY aY) (z / x))) = ∫ x in Iic (0 : ℝ), gaussianPDFReal 0 v x := by
    refine (setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_).trans
      (setIntegral_congr_set Iio_ae_eq_Iic)
    have hzx : z / x < θY := (div_neg_of_pos_of_neg hz hx).trans hθY
    rw [TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_left hzx, sub_zero, mul_one]
  have hu : 0 < z / θY := div_pos hz hθY
  have hint_pos : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal 0 v x *
      cdf (paretoMeasure θY aY) (z / x)) (Ioi (0 : ℝ)) volume := by
    refine (integrable_gaussianPDFReal 0 v).integrableOn.mono'
      ((measurable_gaussianPDFReal 0 v).mul ((monotone_cdf (paretoMeasure θY aY)).measurable.comp
        (measurable_const.div measurable_id))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v x),
      Real.norm_of_nonneg (cdf_nonneg _ _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 v x) (cdf_le_one _ _)
  have hIoi_split : (∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x *
      cdf (paretoMeasure θY aY) (z / x)) =
      ∫ x in Ioc (0 : ℝ) (z / θY), gaussianPDFReal 0 v x * (1 - (θY / z) ^ aY * x ^ aY) := by
    rw [← Ioc_union_Ioi_eq_Ioi hu.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_pos.mono_set Ioc_subset_Ioi_self) (hint_pos.mono_set (Ioi_subset_Ioi hu.le))]
    have htail : ∫ x in Ioi (z / θY), gaussianPDFReal 0 v x *
        cdf (paretoMeasure θY aY) (z / x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hzx : z / x < θY :=
        (div_lt_iff₀ (hu.trans hx)).mpr (by linarith [(div_lt_iff₀ hθY).mp hx])
      rw [TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_left hzx, mul_zero]
    rw [htail, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hzx : θY ≤ z / x := (le_div_iff₀ hx.1).mpr (by linarith [(le_div_iff₀ hθY).mp hx.2])
    rw [TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_right (not_lt.mpr hzx),
      show θY / (z / x) = (θY / z) * x by field_simp [hx.1.ne', hz.ne'],
      Real.mul_rpow (div_nonneg hθY.le hz.le) hx.1.le]
  have hint_g : IntervalIntegrable (gaussianPDFReal 0 v) volume 0 (z / θY) :=
    (integrable_gaussianPDFReal 0 v).intervalIntegrable
  have hint_xp : IntervalIntegrable (fun x : ℝ ↦
      gaussianPDFReal 0 v x * ((θY / z) ^ aY * x ^ aY)) volume 0 (z / θY) := by
    have h1 : Continuous (gaussianPDFReal 0 v) := by
      rw [show gaussianPDFReal 0 v = fun x ↦
          (√(2 * π) * σX)⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * σX ^ 2)) from
        funext fun x ↦ gaussianPDFReal_sq hσX x]
      fun_prop
    exact (h1.mul (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr haY.le))
      ).intervalIntegrable 0 (z / θY)
  have hIoc_split : (∫ x in Ioc (0 : ℝ) (z / θY),
        gaussianPDFReal 0 v x * (1 - (θY / z) ^ aY * x ^ aY)) =
      (∫ x in Ioc (0 : ℝ) (z / θY), gaussianPDFReal 0 v x) -
        (θY ^ aY / (√(2 * π) * σX * z ^ aY)) *
          ∫ x in (0 : ℝ)..(z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) := by
    rw [← intervalIntegral.integral_of_le hu.le,
      show (fun x : ℝ ↦ gaussianPDFReal 0 v x * (1 - (θY / z) ^ aY * x ^ aY)) =
        fun x ↦ gaussianPDFReal 0 v x - gaussianPDFReal 0 v x * ((θY / z) ^ aY * x ^ aY) from
      funext fun x ↦ by ring,
      intervalIntegral.integral_sub hint_g hint_xp, intervalIntegral.integral_of_le hu.le]
    congr 1
    have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 v x * ((θY / z) ^ aY * x ^ aY)) =
        fun x : ℝ ↦ (θY ^ aY / (√(2 * π) * σX * z ^ aY)) *
          (x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))) := by
      ext x
      change gaussianPDFReal 0 ⟨σX ^ 2, sq_nonneg σX⟩ x * ((θY / z) ^ aY * x ^ aY) = _
      rw [gaussianPDFReal_sq hσX x, sub_zero, Real.div_rpow hθY.le hz.le]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hIic_comb : (∫ x in Iic (0 : ℝ), gaussianPDFReal 0 v x) +
      (∫ x in Ioc (0 : ℝ) (z / θY), gaussianPDFReal 0 v x) = cdf (gaussianReal 0 v) (z / θY) := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrable_gaussianPDFReal 0 v).integrableOn
        (integrable_gaussianPDFReal 0 v).integrableOn,
      Iic_union_Ioc_eq_Iic hu.le, setIntegral_Iic_gaussianPDFReal_eq_cdf 0 hv]
  linarith [hdis, hIio, hIoi_split, hIoc_split, hIic_comb]

/-- Appendix A (`main.tex:859-867`): for `z < 0`, the product CDF satisfies
`F_Z(z) = F_X(z / θY) + (θY ^ aY / (√(2 * π) * σX * (-z) ^ aY)) *
  ∫ x in 0..(-z / θY), x ^ aY * exp (-x ^ 2 / (2 * σX ^ 2))`. -/
theorem cdf_mul_gaussPareto_of_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY z : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hz : z < 0)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      cdf (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) (z / θY) +
        (θY ^ aY / (√(2 * π) * σX * (-z) ^ aY)) *
          ∫ x in (0 : ℝ)..(-z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := gaussianVar_ne_zero hσX
  have hdis := cdf_mul_gaussPareto_disintegration hσX hXY hXm hYm hX hY z
  change cdf (P.map (fun ω ↦ X ω * Y ω)) z =
    (∫ x in Iio (0 : ℝ), gaussianPDFReal 0 v x * (1 - cdf (paretoMeasure θY aY) (z / x))) +
      ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * cdf (paretoMeasure θY aY) (z / x) at hdis
  change cdf (P.map (fun ω ↦ X ω * Y ω)) z = cdf (gaussianReal 0 v) (z / θY) +
    (θY ^ aY / (√(2 * π) * σX * (-z) ^ aY)) *
      ∫ x in (0 : ℝ)..(-z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))
  have hIoi : (∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x *
      cdf (paretoMeasure θY aY) (z / x)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hzx_lt : z / x < θY := (div_neg_of_neg_of_pos hz hx).trans hθY
    rw [TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_left hzx_lt, mul_zero]
  have hu : z / θY < 0 := div_neg_of_neg_of_pos hz hθY
  have hint_neg : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal 0 v x *
      (1 - cdf (paretoMeasure θY aY) (z / x))) (Iio (0 : ℝ)) volume := by
    refine (integrable_gaussianPDFReal 0 v).integrableOn.mono'
      ((measurable_gaussianPDFReal 0 v).mul
        (measurable_const.sub ((monotone_cdf (paretoMeasure θY aY)).measurable.comp
          (measurable_const.div measurable_id)))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1 : 0 ≤ 1 - cdf (paretoMeasure θY aY) (z / x) := sub_nonneg.mpr (cdf_le_one _ _)
    rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v x), Real.norm_of_nonneg h1]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 v x) (sub_le_self _ (cdf_nonneg _ _))
  have hIio_split : (∫ x in Iio (0 : ℝ), gaussianPDFReal 0 v x *
      (1 - cdf (paretoMeasure θY aY) (z / x))) =
      (∫ x in Iic (z / θY), gaussianPDFReal 0 v x) +
        ∫ x in Ioc (z / θY) (0 : ℝ), gaussianPDFReal 0 v x * ((θY / (-z)) ^ aY * (-x) ^ aY) := by
    have hdisj : Disjoint (Iio (z / θY)) (Ico (z / θY) 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le.mpr hx1 hx2.1
    rw [← Iio_union_Ico_eq_Iio hu.le, setIntegral_union hdisj measurableSet_Ico
      (hint_neg.mono_set (Iio_subset_Iio hu.le)) (hint_neg.mono_set Ico_subset_Iio_self)]
    congr 1
    · rw [← setIntegral_congr_set (Iio_ae_eq_Iic : Iio (z / θY) =ᵐ[volume] Iic (z / θY))]
      refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
      have hzx : z / x < θY := by
        rw [div_lt_iff_of_neg (hx.trans hu), mul_comm]; exact (lt_div_iff₀ hθY).mp hx
      rw [TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_left hzx, sub_zero, mul_one]
    · rw [← setIntegral_congr_set (Ico_ae_eq_Ioc : Ico (z / θY) (0 : ℝ) =ᵐ[volume] Ioc (z / θY) 0)]
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      have hzx : θY ≤ z / x := by
        rw [le_div_iff_of_neg hx.2, mul_comm]; exact (div_le_iff₀ hθY).mp hx.1
      rw [TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_right (not_lt.mpr hzx),
        sub_sub_cancel, show θY / (z / x) = (θY / (-z)) * (-x) by field_simp [hx.2.ne, hz.ne'],
        Real.mul_rpow (div_nonneg hθY.le (neg_pos.mpr hz).le) (neg_pos.mpr hx.2).le]
  have htail_cdf : (∫ x in Iic (z / θY), gaussianPDFReal 0 v x) =
      cdf (gaussianReal 0 v) (z / θY) := setIntegral_Iic_gaussianPDFReal_eq_cdf 0 hv (z / θY)
  have hIoc_neg : (∫ x in Ioc (z / θY) (0 : ℝ),
        gaussianPDFReal 0 v x * ((θY / (-z)) ^ aY * (-x) ^ aY)) =
      (θY ^ aY / (√(2 * π) * σX * (-z) ^ aY)) *
        ∫ x in (0 : ℝ)..(-z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) := by
    rw [← intervalIntegral.integral_of_le hu.le]
    have hcomp : (∫ x in (z / θY)..(0 : ℝ),
          gaussianPDFReal 0 v x * ((θY / (-z)) ^ aY * (-x) ^ aY)) =
        ∫ u in (0 : ℝ)..(-z / θY), gaussianPDFReal 0 v u * ((θY / (-z)) ^ aY * u ^ aY) := by
      have h1 := intervalIntegral.integral_comp_neg (a := z / θY) (b := (0 : ℝ))
        (fun x ↦ gaussianPDFReal 0 v x * ((θY / (-z)) ^ aY * x ^ aY))
      rw [neg_zero] at h1; rw [neg_div]
      exact (intervalIntegral.integral_congr fun x _ ↦ by rw [gaussianPDFReal_zero_neg]).trans h1
    rw [hcomp, show (fun u : ℝ ↦ gaussianPDFReal 0 v u * ((θY / (-z)) ^ aY * u ^ aY)) =
        fun u : ℝ ↦ (θY ^ aY / (√(2 * π) * σX * (-z) ^ aY)) *
          (u ^ aY * Real.exp (-u ^ 2 / (2 * σX ^ 2))) from funext fun u ↦ by
        change gaussianPDFReal 0 ⟨σX ^ 2, sq_nonneg σX⟩ u * ((θY / (-z)) ^ aY * u ^ aY) = _
        rw [gaussianPDFReal_sq hσX u, sub_zero, Real.div_rpow hθY.le (neg_pos.mpr hz).le]; ring,
      intervalIntegral.integral_const_mul]
  rw [hdis, hIoi, add_zero, hIio_split, htail_cdf, hIoc_neg]

/-- Appendix A (`main.tex:879`): `F_Z(0) = 1 / 2` for independent `X ~ N(0, σX²)` and
`Y ~ Pareto(θY, aY)`. -/
theorem cdf_mul_gaussPareto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) 0 = 1 / 2 := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := gaussianVar_ne_zero hσX
  have hdis := cdf_mul_gaussPareto_disintegration hσX hXY hXm hYm hX hY 0
  change cdf (P.map (fun ω ↦ X ω * Y ω)) 0 =
    (∫ x in Iio (0 : ℝ), gaussianPDFReal 0 v x * (1 - cdf (paretoMeasure θY aY) (0 / x))) +
      ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * cdf (paretoMeasure θY aY) (0 / x) at hdis
  have hIio : (∫ x in Iio (0 : ℝ), gaussianPDFReal 0 v x *
      (1 - cdf (paretoMeasure θY aY) (0 / x))) = 1 / 2 := by
    rw [(setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by
        rw [zero_div, TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_left hθY, sub_zero,
          mul_one]).trans (setIntegral_congr_set Iio_ae_eq_Iic),
      setIntegral_Iic_gaussianPDFReal_eq_cdf 0 hv 0, cdf_gaussianReal_self 0 hv]
  have hIoi : (∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x *
      cdf (paretoMeasure θY aY) (0 / x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
      rw [zero_div, TauCeti.Probability.cdf_paretoMeasure_eq hθY haY, ite_eq_left hθY, mul_zero]
  rw [hdis, hIio, hIoi, add_zero]

private lemma intervalIntegral_rpow_mul_exp_bound {σX aY u : ℝ} (haY : 0 < aY) (hu : 0 ≤ u) :
    0 ≤ ∫ x in (0 : ℝ)..u, x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) ∧
      ∫ x in (0 : ℝ)..u, x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) ≤ u ^ (aY + 1) / (aY + 1) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr haY.le).mul (by fun_prop)
  refine ⟨intervalIntegral.integral_nonneg hu fun x hx ↦
    mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.exp_pos _).le, ?_⟩
  have hle : ∫ x in (0 : ℝ)..u, x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) ≤
      ∫ x in (0 : ℝ)..u, x ^ aY :=
    intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable 0 u)
      ((continuous_id.rpow_const fun _ ↦ Or.inr haY.le).intervalIntegrable 0 u) fun x hx ↦
      mul_le_of_le_one_right (Real.rpow_nonneg hx.1 _)
        (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
  have hrpow : ∫ x in (0 : ℝ)..u, x ^ aY = u ^ (aY + 1) / (aY + 1) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < aY)),
      Real.zero_rpow (by linarith : aY + 1 ≠ 0), sub_zero]
  exact hle.trans_eq hrpow

private lemma tendsto_gaussPareto_remainder_zero {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) :
    Tendsto (fun u : ℝ ↦ (θY ^ aY / (√(2 * π) * σX * u ^ aY)) *
      ∫ x in (0 : ℝ)..(u / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := (√(2 * π) * σX * θY * (aY + 1))⁻¹
  have hlin : Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul continuousAt_id.continuousWithinAt :
      Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] 0) (𝓝 (c * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hup : 0 < u := hu
    exact mul_nonneg (by positivity)
      (intervalIntegral_rpow_mul_exp_bound haY (div_pos hup hθY).le).1
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hup : 0 < u := hu
    have hmul : (θY ^ aY / (√(2 * π) * σX * u ^ aY)) *
        ∫ x in (0 : ℝ)..(u / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) ≤
        (θY ^ aY / (√(2 * π) * σX * u ^ aY)) * ((u / θY) ^ (aY + 1) / (aY + 1)) :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral_rpow_mul_exp_bound haY (div_pos hup hθY).le).2 (by positivity)
    refine hmul.trans_eq ?_
    rw [Real.div_rpow hup.le hθY.le, Real.rpow_add hup, Real.rpow_one,
      Real.rpow_add hθY, Real.rpow_one]
    simp only [c]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', hσX.ne', hθY.ne',
      (Real.rpow_pos_of_pos hup aY).ne', (Real.rpow_pos_of_pos hθY aY).ne',
      (by linarith : aY + 1 ≠ 0)]

/-- Appendix A (`main.tex:883`): right-hand limit `lim_{z → 0+} F_Z(z) = 1 / 2`. -/
theorem tendsto_cdf_mul_gaussPareto_nhdsWithin_Ioi_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Tendsto (cdf (P.map (fun ω ↦ X ω * Y ω))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 := (tendsto_cdf_gaussianReal_div (θY := θY) hσX).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsub : Tendsto (fun z : ℝ ↦
      (cdf (gaussianReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) (z / θY) : ℝ) -
        (θY ^ aY / (√(2 * π) * σX * z ^ aY)) *
          ∫ x in (0 : ℝ)..(z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa only [sub_zero] using h1.sub (tendsto_gaussPareto_remainder_zero hσX haY hθY)
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (cdf_mul_gaussPareto_of_pos hσX haY hθY hz hXY hXm hYm hX hY).symm

/-- Appendix A (`main.tex:883`): left-hand limit `lim_{z → 0-} F_Z(z) = 1 / 2`. -/
theorem tendsto_cdf_mul_gaussPareto_nhdsWithin_Iio_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Tendsto (cdf (P.map (fun ω ↦ X ω * Y ω))) (𝓝[<] 0) (𝓝 (1 / 2)) := by
  have h1 := (tendsto_cdf_gaussianReal_div (θY := θY) hσX).mono_left
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  have hneg_t : Tendsto (fun z : ℝ ↦ -z) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_zero] using ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
          ).mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ))),
        by filter_upwards [self_mem_nhdsWithin] with z hz; exact neg_pos.mpr hz⟩
  have h2 := (tendsto_gaussPareto_remainder_zero hσX haY hθY).comp hneg_t
  have hadd : Tendsto (fun z : ℝ ↦
      (cdf (gaussianReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) (z / θY) : ℝ) +
        (θY ^ aY / (√(2 * π) * σX * (-z) ^ aY)) *
          ∫ x in (0 : ℝ)..(-z / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)))
      (𝓝[<] 0) (𝓝 (1 / 2)) := by
    simpa only [Function.comp_def, neg_div, add_zero] using h1.add h2
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (cdf_mul_gaussPareto_of_neg hσX haY hθY hz hXY hXm hYm hX hY).symm

/-- Appendix A (`main.tex:853-857`): change of variables `t = x ^ 2 / (2 * σX ^ 2)` reducing
`∫ x in 0..u, x ^ aY * exp (-x ^ 2 / (2 * σX ^ 2))` to `TauCeti.lowerIncompleteGamma`. -/
theorem intervalIntegral_rpow_mul_exp_neg_sq {σX aY u : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hu : 0 ≤ u) :
    ∫ x in (0 : ℝ)..u, x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) =
      (2 : ℝ) ^ ((aY - 1) / 2) * σX ^ (aY + 1) *
        TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (u ^ 2 / (2 * σX ^ 2)) := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ ((aY - 1) / 2) * Real.exp (-s / (2 * σX ^ 2))
  have hsub1 : (∫ x in (0 : ℝ)..u, x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))) =
      ∫ s in (0 : ℝ)..(u ^ 2), g s := by
    have hsq := TauCeti.intervalIntegral.integral_comp_sq_mul le_rfl hu g
    simp only [zero_pow two_ne_zero] at hsq
    rw [← hsq]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hu] at hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [g, haY.ne']
    · simp only [g]
      have hpow : (x ^ 2) ^ ((aY - 1) / 2) * x = x ^ aY := by
        calc
          (x ^ 2) ^ ((aY - 1) / 2) * x
              = x ^ (((2 : ℕ) : ℝ) * ((aY - 1) / 2)) * x ^ (1 : ℝ) := by
                rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hxpos.le, Real.rpow_one]
          _ = x ^ aY := by rw [← Real.rpow_add hxpos]; congr 1; push_cast; ring
      rw [show (1 / 2 : ℝ) * (x ^ 2) ^ ((aY - 1) / 2) *
          Real.exp (-x ^ 2 / (2 * σX ^ 2)) * (2 * x) =
        ((x ^ 2) ^ ((aY - 1) / 2) * x) * Real.exp (-x ^ 2 / (2 * σX ^ 2)) by ring, hpow]
  let c : ℝ := 2 * σX ^ 2
  have hc_pos : 0 < c := by positivity
  have hsub2 : (∫ s in (0 : ℝ)..(u ^ 2), g s) = ((1 / 2 : ℝ) * c ^ ((aY - 1) / 2)) *
      ∫ s in (0 : ℝ)..(u ^ 2), (s / c) ^ ((aY + 1) / 2 - 1) * Real.exp (-(s / c)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (sq_nonneg u)] at hs
    simp only [g, show (aY + 1) / 2 - 1 = (aY - 1) / 2 by ring]
    rw [Real.div_rpow hs.1 hc_pos.le, show -(s / c) = -s / c by ring]
    change (1 / 2 : ℝ) * s ^ ((aY - 1) / 2) * Real.exp (-s / c) = _
    field_simp [(Real.rpow_pos_of_pos hc_pos _).ne']
  have hsub3 : (∫ s in (0 : ℝ)..(u ^ 2),
        (s / c) ^ ((aY + 1) / 2 - 1) * Real.exp (-(s / c))) =
      c * TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (u ^ 2 / c) := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun t : ℝ ↦ t ^ ((aY + 1) / 2 - 1) * Real.exp (-t)) (a := (0 : ℝ)) (b := u ^ 2)
      hc_pos.ne'
    rwa [zero_div, smul_eq_mul,
      ← TauCeti.lowerIncompleteGamma_eq_integral (div_nonneg (sq_nonneg u) hc_pos.le)] at hcomp
  have hconst : ((1 / 2 : ℝ) * c ^ ((aY - 1) / 2)) * c =
      (2 : ℝ) ^ ((aY - 1) / 2) * σX ^ (aY + 1) := by
    have hc_pow : c ^ ((aY - 1) / 2) = (2 : ℝ) ^ ((aY - 1) / 2) * σX ^ (aY - 1) := by
      simp only [c]
      rw [Real.mul_rpow zero_le_two (sq_nonneg σX), ← Real.rpow_natCast σX 2,
        ← Real.rpow_mul hσX.le]
      congr 2; push_cast; ring
    have hσ_pow : σX ^ (aY - 1) * σX ^ 2 = σX ^ (aY + 1) := by
      rw [← Real.rpow_natCast σX 2, ← Real.rpow_add hσX]; congr 1; ring
    rw [hc_pow]; simp only [c]
    rw [show 1 / 2 * ((2 : ℝ) ^ ((aY - 1) / 2) * σX ^ (aY - 1)) * (2 * σX ^ 2) =
        (2 : ℝ) ^ ((aY - 1) / 2) * (σX ^ (aY - 1) * σX ^ 2) by ring, hσ_pow]
  rw [hsub1, hsub2, hsub3]
  change ((1 / 2 : ℝ) * c ^ ((aY - 1) / 2)) *
      (c * TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (u ^ 2 / c)) = _
  rw [← mul_assoc, hconst]

private lemma hasDerivAt_gaussPareto_pos {σX aY θY u : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hu : 0 < u) :
    HasDerivAt (fun w : ℝ ↦
      cdf (gaussianReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) (w / θY) -
        (θY ^ aY / (√(2 * π) * σX * w ^ aY)) *
          ∫ x in (0 : ℝ)..(w / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)))
      (gaussParetoPDFReal σX aY θY u) u := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := gaussianVar_ne_zero hσX
  let G : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..s, x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))
  have hG_cont : Continuous (fun x : ℝ ↦ x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr haY.le).mul (by fun_prop)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (s ^ aY * Real.exp (-s ^ 2 / (2 * σX ^ 2))) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 s)
      hG_cont.stronglyMeasurable.stronglyMeasurableAtFilter hG_cont.continuousAt
  let K : ℝ := θY ^ aY / (√(2 * π) * σX)
  have heq : (fun w : ℝ ↦ cdf (gaussianReal 0 v) (w / θY) -
        (θY ^ aY / (√(2 * π) * σX * w ^ aY)) * G (w / θY)) =ᶠ[𝓝 u]
      fun w : ℝ ↦ cdf (gaussianReal 0 v) (w / θY) - K * (w ^ (-aY) * G (w / θY)) := by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    rw [Real.rpow_neg (hw : 0 < w).le]; simp only [K]; ring
  have hdiv : HasDerivAt (fun w : ℝ ↦ w / θY) θY⁻¹ u := by
    simpa only [id_eq, one_div] using (hasDerivAt_id u).div_const θY
  have h1 : HasDerivAt (fun w : ℝ ↦ cdf (gaussianReal 0 v) (w / θY))
      (gaussianPDFReal 0 v (u / θY) * θY⁻¹) u :=
    (hasDerivAt_cdf_gaussianReal 0 hv (u / θY)).comp u hdiv
  have h2a : HasDerivAt (fun w : ℝ ↦ w ^ (-aY)) (-aY * u ^ (-aY - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2b : HasDerivAt (fun w : ℝ ↦ G (w / θY))
      (((u / θY) ^ aY * Real.exp (-(u / θY) ^ 2 / (2 * σX ^ 2))) * θY⁻¹) u := by
    simpa only [Function.comp_def] using (hG_deriv (u / θY)).comp u hdiv
  have hcancel : gaussianPDFReal 0 v (u / θY) * θY⁻¹ - K * (u ^ (-aY) *
      (((u / θY) ^ aY * Real.exp (-(u / θY) ^ 2 / (2 * σX ^ 2))) * θY⁻¹)) = 0 := by
    change gaussianPDFReal 0 ⟨σX ^ 2, sq_nonneg σX⟩ (u / θY) * θY⁻¹ - _ = 0
    rw [gaussianPDFReal_sq hσX (u / θY), sub_zero]
    have hpow : u ^ (-aY) * (u / θY) ^ aY = θY ^ (-aY) := by
      rw [Real.div_rpow hu.le hθY.le, Real.rpow_neg hu.le, Real.rpow_neg hθY.le]
      field_simp [(Real.rpow_pos_of_pos hu aY).ne']
    have hθp : θY ^ aY * θY ^ (-aY) = 1 := by
      rw [← Real.rpow_add hθY, add_neg_cancel, Real.rpow_zero]
    simp only [K]
    rw [show (√(2 * π) * σX)⁻¹ * Real.exp (-(u / θY) ^ 2 / (2 * σX ^ 2)) * θY⁻¹ -
        θY ^ aY / (√(2 * π) * σX) * (u ^ (-aY) *
          (((u / θY) ^ aY * Real.exp (-(u / θY) ^ 2 / (2 * σX ^ 2))) * θY⁻¹)) =
        (1 - θY ^ aY * (u ^ (-aY) * (u / θY) ^ aY)) *
          ((√(2 * π) * σX * θY)⁻¹ * Real.exp (-(u / θY) ^ 2 / (2 * σX ^ 2))) by ring,
      hpow, hθp, sub_self, zero_mul]
  have hrem : -(K * (-aY * u ^ (-aY - 1) * G (u / θY))) = gaussParetoPDFReal σX aY θY u := by
    have hG_eval := intervalIntegral_rpow_mul_exp_neg_sq hσX haY (div_pos hu hθY).le
    change G (u / θY) = _ at hG_eval
    rw [gaussParetoPDFReal_of_ne_zero σX aY θY hu.ne', abs_of_pos hu, hG_eval,
      show u ^ (-aY - 1) = (u ^ (aY + 1))⁻¹ by rw [← Real.rpow_neg hu.le]; congr 1; ring,
      show (u / θY) ^ 2 / (2 * σX ^ 2) = u ^ 2 / (2 * σX ^ 2 * θY ^ 2) by ring]
    have hσ_pow : σX ^ (aY + 1) / σX = σX ^ aY := by
      rw [Real.rpow_add hσX, Real.rpow_one, mul_div_cancel_right₀ _ hσX.ne']
    simp only [K]
    rw [show -(θY ^ aY / (√(2 * π) * σX) * (-aY * (u ^ (aY + 1))⁻¹ * (2 ^ ((aY - 1) / 2) *
          σX ^ (aY + 1) *
          TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (u ^ 2 / (2 * σX ^ 2 * θY ^ 2))))) =
        (aY * θY ^ aY * (σX ^ (aY + 1) / σX)) / (√(2 * π) * u ^ (aY + 1)) * 2 ^ ((aY - 1) / 2) *
          TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (u ^ 2 / (2 * σX ^ 2 * θY ^ 2)) by ring,
      hσ_pow]
  refine ((h1.sub ((h2a.mul h2b).const_mul K)).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show gaussianPDFReal 0 v (u / θY) * θY⁻¹ - K * (-aY * u ^ (-aY - 1) * G (u / θY) +
        u ^ (-aY) * (((u / θY) ^ aY * Real.exp (-(u / θY) ^ 2 / (2 * σX ^ 2))) * θY⁻¹)) =
      (gaussianPDFReal 0 v (u / θY) * θY⁻¹ - K * (u ^ (-aY) * (((u / θY) ^ aY *
        Real.exp (-(u / θY) ^ 2 / (2 * σX ^ 2))) * θY⁻¹))) +
      -(K * (-aY * u ^ (-aY - 1) * G (u / θY))) by ring, hcancel, hrem, zero_add]

/-- Appendix A (`main.tex:845-858, 868-876`): differentiability of the Gaussian–Pareto product
CDF at every `z ≠ 0`, with derivative equal to `gaussParetoPDFReal σX aY θY z`. -/
theorem hasDerivAt_cdf_mul_gaussPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY z : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hz : z ≠ 0)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    HasDerivAt (cdf (P.map (fun ω ↦ X ω * Y ω))) (gaussParetoPDFReal σX aY θY z) z := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := gaussianVar_ne_zero hσX
  rcases lt_or_gt_of_ne hz with hzneg | hzpos
  · have hcdf_eq : (cdf (P.map (fun ω ↦ X ω * Y ω))) =ᶠ[𝓝 z] fun w : ℝ ↦
        1 - (cdf (gaussianReal 0 v) ((-w) / θY) -
          (θY ^ aY / (√(2 * π) * σX * (-w) ^ aY)) *
            ∫ x in (0 : ℝ)..((-w) / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2))) := by
      filter_upwards [Iio_mem_nhds hzneg] with w hw
      have hneg_eq : cdf (gaussianReal 0 v) (w / θY) = 1 - cdf (gaussianReal 0 v) ((-w) / θY) := by
        rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv (w / θY),
          cdf_gaussianReal_eq_cdf_zero_one 0 hv ((-w) / θY), sub_zero, sub_zero,
          show w / θY / √(v : ℝ) = -((-w) / θY / √(v : ℝ)) by ring,
          cdf_gaussianReal_zero_one_neg]
      rw [cdf_mul_gaussPareto_of_neg hσX haY hθY hw hXY hXm hYm hX hY]
      change cdf (gaussianReal 0 v) (w / θY) + _ = _
      rw [hneg_eq, neg_div]; ring
    have hpos_d :=
      (hasDerivAt_gaussPareto_pos hσX haY hθY (neg_pos.mpr hzneg)).comp z (hasDerivAt_neg z)
    refine (((hasDerivAt_const z (1 : ℝ)).sub hpos_d).congr_of_eventuallyEq hcdf_eq).congr_deriv ?_
    rw [zero_sub, mul_neg_one, neg_neg, gaussParetoPDFReal_neg]
  · have hcdf_eq : (cdf (P.map (fun ω ↦ X ω * Y ω))) =ᶠ[𝓝 z] fun w : ℝ ↦
        cdf (gaussianReal 0 v) (w / θY) -
          (θY ^ aY / (√(2 * π) * σX * w ^ aY)) *
            ∫ x in (0 : ℝ)..(w / θY), x ^ aY * Real.exp (-x ^ 2 / (2 * σX ^ 2)) := by
      filter_upwards [Ioi_mem_nhds hzpos] with w hw
      exact cdf_mul_gaussPareto_of_pos hσX haY hθY hw hXY hXm hYm hX hY
    exact (hasDerivAt_gaussPareto_pos hσX haY hθY hzpos).congr_of_eventuallyEq hcdf_eq

/-- Appendix A (`main.tex:877-885`): global continuity of the Gaussian–Pareto product CDF,
combining differentiability off `0` with `F_Z(0+) = F_Z(0-) = F_Z(0) = 1 / 2`. -/
theorem continuous_cdf_mul_gaussPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Continuous (cdf (P.map (fun ω ↦ X ω * Y ω))) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [continuousAt_iff_continuous_left'_right']
    have h0 := cdf_mul_gaussPareto_zero hσX haY hθY hXY hXm hYm hX hY
    exact ⟨by change Tendsto _ _ _; rw [h0]; exact
        tendsto_cdf_mul_gaussPareto_nhdsWithin_Iio_zero hσX haY hθY hXY hXm hYm hX hY,
      by change Tendsto _ _ _; rw [h0]; exact
        tendsto_cdf_mul_gaussPareto_nhdsWithin_Ioi_zero hσX haY hθY hXY hXm hYm hX hY⟩
  · exact (hasDerivAt_cdf_mul_gaussPareto hσX haY hθY hz hXY hXm hYm hX hY).continuousAt

/-- **Lemma 2** (Eq. (30), integrability): `gaussParetoPDFReal σX aY θY` is Lebesgue
integrable on `ℝ`. -/
theorem lemma2_gaussPareto_integrable {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) :
    Integrable (gaussParetoPDFReal σX aY θY) volume := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have _ : IsProbabilityMeasure (paretoMeasure θY aY) := isProbabilityMeasure_paretoMeasure hθY haY
  rcases prod_fst_snd_law (gaussianReal 0 v) (paretoMeasure θY aY) with ⟨hX, hY, hXY⟩
  have _ : IsProbabilityMeasure (((gaussianReal 0 v).prod (paretoMeasure θY aY)).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.mul measurable_snd).aemeasurable).mpr
      inferInstance
  exact (eq_withDensity_of_cdf_hasDerivAt_point
    (continuous_cdf_mul_gaussPareto hσX haY hθY hXY measurable_fst measurable_snd hX hY)
    (gaussParetoPDFReal_nonneg hσX.le haY.le hθY.le)
    (fun z hz ↦ hasDerivAt_cdf_mul_gaussPareto hσX haY hθY hz
      hXY measurable_fst measurable_snd hX hY)).1

/-- **Lemma 2** (Eq. (30), `main.tex:560-570`): if `X ~ N(0, σX²)` and
`Y ~ Pareto(θY, aY)` are independent with positive parameters, then `X * Y` has Lebesgue density
`gaussParetoPDFReal σX aY θY`. -/
theorem lemma2_gaussPareto_map_mul_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (gaussParetoPDFReal σX aY θY z)) := by
  have _ : IsProbabilityMeasure P := isProb_of_hasLaw_gaussian hX
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ X ω * Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm.mul hYm).aemeasurable).mpr inferInstance
  exact (eq_withDensity_of_cdf_hasDerivAt_point
    (continuous_cdf_mul_gaussPareto hσX haY hθY hXY hXm hYm hX hY)
    (gaussParetoPDFReal_nonneg hσX.le haY.le hθY.le)
    (fun z hz ↦ hasDerivAt_cdf_mul_gaussPareto hσX haY hθY hz hXY hXm hYm hX hY)).2

/-- **Lemma 2** (`HasPDF`): the product `X * Y` of independent `N(0, σX²)` and `Pareto(θY, aY)`
random variables admits a Lebesgue density. -/
theorem lemma2_gaussPareto_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume := by
  have _ : IsProbabilityMeasure P := isProb_of_hasLaw_gaussian hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_gaussParetoPDFReal σX aY θY).ennreal_ofReal.aemeasurable
    ⟨(hXm.mul hYm).aemeasurable,
      lemma2_gaussPareto_map_mul_eq_withDensity hσX haY hθY hXY hXm hYm hX hY⟩

/-- **Lemma 2** (`pdf` identification): almost-everywhere identification of `pdf (X * Y) P` with
`gaussParetoPDFReal σX aY θY`. -/
theorem lemma2_gaussPareto_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (gaussParetoPDFReal σX aY θY z) := by
  have _ : IsProbabilityMeasure P := isProb_of_hasLaw_gaussian hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_gaussParetoPDFReal σX aY θY).ennreal_ofReal.aemeasurable
    ⟨(hXm.mul hYm).aemeasurable,
      lemma2_gaussPareto_map_mul_eq_withDensity hσX haY hθY hXY hXm hYm hX hY⟩

private lemma tendsto_gaussParetoPDFReal_div_powerLaw_cocompact {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) :
    Tendsto (fun z : ℝ ↦ gaussParetoPDFReal σX aY θY z /
      ((aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) *
        (2 : ℝ) ^ ((aY - 1) / 2) * Real.Gamma ((aY + 1) / 2)))
      (cocompact ℝ) (𝓝 1) := by
  have harg_top : Tendsto (fun z : ℝ ↦ z ^ 2 / (2 * σX ^ 2 * θY ^ 2)) (cocompact ℝ) atTop := by
    rw [show (fun z : ℝ ↦ z ^ 2 / (2 * σX ^ 2 * θY ^ 2)) =
        fun z : ℝ ↦ ‖z‖ ^ 2 / (2 * σX ^ 2 * θY ^ 2) from
      funext fun z ↦ by rw [Real.norm_eq_abs, sq_abs]]
    exact Tendsto.atTop_div_const (by positivity)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop)
  have hshape : 0 < (aY + 1) / 2 := by positivity
  have hgam_lim : Tendsto (fun z : ℝ ↦
      TauCeti.lowerIncompleteGamma ((aY + 1) / 2) (z ^ 2 / (2 * σX ^ 2 * θY ^ 2)) /
        Real.Gamma ((aY + 1) / 2)) (cocompact ℝ) (𝓝 1) := by
    have ht := ((TauCeti.tendsto_lowerIncompleteGamma_atTop hshape).comp harg_top).div_const
      (Real.Gamma ((aY + 1) / 2))
    rwa [div_self (Real.Gamma_pos_of_pos hshape).ne'] at ht
  refine hgam_lim.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually
    (eventually_gt_atTop (0 : ℝ))] with z hz_norm
  have hzabs : 0 < |z| := by rwa [Real.norm_eq_abs] at hz_norm
  rw [gaussParetoPDFReal_of_ne_zero σX aY θY (abs_pos.mp hzabs)]
  have hc_ne : (aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) *
      (2 : ℝ) ^ ((aY - 1) / 2) ≠ 0 := by positivity
  field_simp [hc_ne, (Real.Gamma_pos_of_pos hshape).ne']

/-- Power-law tail asymptotic as `z → +∞` (Eq. (31), `main.tex:573-578`). -/
theorem tendsto_gaussParetoPDFReal_div_powerLaw {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) :
    Tendsto (fun z : ℝ ↦ gaussParetoPDFReal σX aY θY z /
      ((aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) *
        (2 : ℝ) ^ ((aY - 1) / 2) * Real.Gamma ((aY + 1) / 2)))
      atTop (𝓝 1) :=
  (tendsto_gaussParetoPDFReal_div_powerLaw_cocompact hσX haY hθY).mono_left atTop_le_cocompact

/-- Power-law tail asymptotic as `z → -∞` (Eq. (31), `main.tex:573-578`). -/
theorem tendsto_gaussParetoPDFReal_div_powerLaw_atBot {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) :
    Tendsto (fun z : ℝ ↦ gaussParetoPDFReal σX aY θY z /
      ((aY * θY ^ aY * σX ^ aY) / (√(2 * π) * |z| ^ (aY + 1)) *
        (2 : ℝ) ^ ((aY - 1) / 2) * Real.Gamma ((aY + 1) / 2)))
      atBot (𝓝 1) :=
  (tendsto_gaussParetoPDFReal_div_powerLaw_cocompact hσX haY hθY).mono_left atBot_le_cocompact

/-- Expectation of the product `X * Y` of independent `N(0, σX²)` and `Pareto(θY, aY)` random
variables for `1 < aY` (`main.tex:582`). -/
theorem integral_mul_gaussPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (haY : 1 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  change HasLaw X (gaussianReal 0 v) P at hX
  have hX_int : Integrable X P :=
    hX.integrable_comp ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl)
  have hY_int : Integrable Y P := hY.integrable_comp
    ((TauCeti.Probability.integrable_id_paretoMeasure_iff hθY (by linarith)).mpr haY)
  rw [IndepFun.integral_mul_eq hXY hX_int hY_int, hX.integral_eq,
    integral_id_gaussianReal, zero_mul]

/-- Variance of the product `X * Y` of independent `N(0, σX²)` and `Pareto(θY, aY)` random
variables for `2 < aY` (`main.tex:585`): `Var(X * Y) = (θY * σX) ^ 2 * aY / (aY - 2)`. -/
theorem variance_mul_gaussPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (haY : 2 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Var[fun ω ↦ X ω * Y ω; P] = (θY * σX) ^ 2 * aY / (aY - 2) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  change HasLaw X (gaussianReal 0 v) P at hX
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_lp : MemLp X 2 P := hX.memLp_comp (memLp_id_gaussianReal' 2 (by norm_num))
  have hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_comp (f := fun y : ℝ ↦ y ^ 2)
    ((TauCeti.Probability.integrable_sq_paretoMeasure_iff hθY (by linarith)).mpr haY)
  have hY_lp : MemLp Y 2 P :=
    (memLp_two_iff_integrable_sq hY.aemeasurable.aestronglyMeasurable).mpr hY_sq
  have hEX : ∫ ω, X ω ∂P = 0 := by rw [hX.integral_eq, integral_id_gaussianReal]
  have hEX2 : ∫ ω, X ω ^ 2 ∂P = σX ^ 2 := by
    have := hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    rw [TauCeti.Probability.integral_sq_gaussianReal] at this
    simpa [v] using this
  have hEY2 : ∫ ω, Y ω ^ 2 ∂P = aY * θY ^ 2 / (aY - 2) := by
    have := hY.integral_comp (f := fun y : ℝ ↦ y ^ 2) (continuous_pow 2).aestronglyMeasurable
    rwa [TauCeti.Probability.integral_sq_paretoMeasure hθY haY] at this
  rw [IndepFun.variance_mul_eq hXY hX_lp hY_lp, hEX, hEX2, hEY2]
  ring

/-- As `aY → ∞`, the Gaussian–Pareto product variance decreases to `(θY * σX) ^ 2`
(`main.tex:587`). -/
theorem tendsto_gaussPareto_variance (σX θY : ℝ) :
    Tendsto (fun aY : ℝ ↦ (θY * σX) ^ 2 * aY / (aY - 2)) atTop (𝓝 ((θY * σX) ^ 2)) := by
  rw [show (fun aY : ℝ ↦ (θY * σX) ^ 2 * aY / (aY - 2)) =
      fun aY : ℝ ↦ (θY * σX) ^ 2 * (aY / (aY - 2)) from funext fun aY ↦ by ring]
  simpa only [mul_one] using tendsto_const_nhds.mul tendsto_div_sub_two

/-- For `0 < θY` and `0 < σX`, the Gaussian–Pareto product variance is strictly decreasing in
`aY ∈ (2, ∞)` (`main.tex:587`). -/
theorem strictAntiOn_gaussPareto_variance {σX θY : ℝ} (hσX : 0 < σX) (hθY : 0 < θY) :
    StrictAntiOn (fun aY : ℝ ↦ (θY * σX) ^ 2 * aY / (aY - 2)) (Ioi (2 : ℝ)) := by
  intro a ha b hb hab
  have hdiv : b / (b - 2) < a / (a - 2) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)]
    nlinarith
  simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left hdiv (by positivity)

end GaussianPareto

end Papers.arxiv_2111_13487

end
