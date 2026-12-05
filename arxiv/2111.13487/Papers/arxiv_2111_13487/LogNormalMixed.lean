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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2111_13487.GeneralProduct
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Products of Log-Normal and Heavy-Tailed Random Variables: Student's t and Pareto

This module formalizes Section 4.3 (Log-normal and Student's t), Section 4.4 (Log-normal and
Pareto, Lemma 3), and Appendix B of Adamska–Bielak–Janczura–Wyłomańska (`arXiv:2111.13487`) under
standard Lean axioms.

## Main declarations

* Section 4.3 (Log-normal and Student's t product, Eq. (33), Note #5):
  - `Papers.arxiv_2111_13487.logNormalStudentTPDFReal`,
    `Papers.arxiv_2111_13487.logNormalStudentTPDFReal_def`,
    `Papers.arxiv_2111_13487.logNormalStudentTPDFReal_nonneg`,
    `Papers.arxiv_2111_13487.logNormalStudentTPDFReal_neg`,
    `Papers.arxiv_2111_13487.rohatgiIndepPDF_logNormalStudentT`,
    `Papers.arxiv_2111_13487.map_mul_eq_withDensity_logNormalStudentT`,
    `Papers.arxiv_2111_13487.hasPDF_mul_logNormalStudentT`,
    `Papers.arxiv_2111_13487.pdf_mul_logNormalStudentT_ae_eq`: product density and even symmetry.
  - `Papers.arxiv_2111_13487.integral_mul_logNormalStudentT`,
    `Papers.arxiv_2111_13487.variance_mul_logNormalStudentT`,
    `Papers.arxiv_2111_13487.variance_mul_logNormalStudentT_eq_mul_secondMoment`,
    `Papers.arxiv_2111_13487.tendsto_logNormalStudentT_variance`,
    `Papers.arxiv_2111_13487.strictAntiOn_logNormalStudentT_variance`: product expectation,
    repaired variance `nY / (nY - 2) * exp (2 * μX + 2 * σX ^ 2)`, strict decrease, and limit as
    `nY → ∞`.
  - `Papers.arxiv_2111_13487.erratum_logNormalStudentT_variance_printed_ne`,
    `Papers.arxiv_2111_13487.erratum_logNormalStudentT_variance_printed_false`,
    `Papers.arxiv_2111_13487.erratum_logNormalStudentT_limit_gt_varX`,
    `Papers.arxiv_2111_13487.erratum_logNormalStudentT_limit_ne_varX`: Note #5 disproofs.
* Section 4.4 & Appendix B (Log-normal and Pareto product, Lemma 3, Eq. (35), Note #6):
  - `Papers.arxiv_2111_13487.logNormalParetoPDFReal`,
    `Papers.arxiv_2111_13487.logNormalParetoPDFRealSimple`,
    `Papers.arxiv_2111_13487.logNormalParetoPDFReal_eq_simple`,
    `Papers.arxiv_2111_13487.logNormalParetoPDFReal_nonneg`,
    `Papers.arxiv_2111_13487.measurable_logNormalParetoPDFReal`: printed 3-term PDF, simplified
    1-term closed form, and exact algebraic cancellation of the outer two terms.
  - `Papers.arxiv_2111_13487.cdf_mul_logNormalPareto_of_nonpos`,
    `Papers.arxiv_2111_13487.cdf_mul_logNormalPareto_of_pos`,
    `Papers.arxiv_2111_13487.tendsto_cdf_mul_logNormalPareto_nhdsWithin_Ioi_zero`,
    `Papers.arxiv_2111_13487.continuous_cdf_mul_logNormalPareto`,
    `Papers.arxiv_2111_13487.hasDerivAt_cdf_mul_logNormalPareto`,
    `Papers.arxiv_2111_13487.lemma3_logNormalPareto_integrable`,
    `Papers.arxiv_2111_13487.lemma3_logNormalPareto_map_mul_eq_withDensity`,
    `Papers.arxiv_2111_13487.lemma3_logNormalPareto_hasPDF`,
    `Papers.arxiv_2111_13487.lemma3_logNormalPareto_pdf_ae_eq`,
    `Papers.arxiv_2111_13487.lemma3_logNormalPareto_map_mul_eq_withDensity_simple`,
    `Papers.arxiv_2111_13487.lemma3_logNormalPareto_pdf_ae_eq_simple`: Appendix B CDF derivation,
    continuity at `0`, differentiation, and Lemma 3 for both the printed 3-term and simplified
    1-term densities.
  - `Papers.arxiv_2111_13487.tendsto_logNormalParetoPDFReal_div_powerLaw`: power-law tail
    asymptotic as `z → +∞`.
  - `Papers.arxiv_2111_13487.integral_mul_logNormalPareto`,
    `Papers.arxiv_2111_13487.integral_mul_logNormalPareto_pos`,
    `Papers.arxiv_2111_13487.variance_mul_logNormalPareto`,
    `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_printed_gt_of_one_le`,
    `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_printed_false`,
    `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_scaling_false`,
    `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_gt_prod`,
    `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_ne_prod`: product expectation,
    repaired variance, and Note #6 disproofs.

## Source correspondence

* `main.tex` (`arXiv:2111.13487`), Sections 4.3–4.4 and Appendix B:
  - Eq. (33) (`main.tex:613-616`): `logNormalStudentTPDFReal`,
    `rohatgiIndepPDF_logNormalStudentT`, `map_mul_eq_withDensity_logNormalStudentT`,
    `hasPDF_mul_logNormalStudentT`, `pdf_mul_logNormalStudentT_ae_eq`,
    `logNormalStudentTPDFReal_neg`.
  - Moments, variance limit, and Note #5 (`main.tex:621-626`): `integral_mul_logNormalStudentT`,
    `variance_mul_logNormalStudentT`, `tendsto_logNormalStudentT_variance`,
    `strictAntiOn_logNormalStudentT_variance`, `erratum_logNormalStudentT_variance_printed_ne`,
    `erratum_logNormalStudentT_variance_printed_false`, `erratum_logNormalStudentT_limit_ne_varX`.
  - Lemma 3 (Eq. (35)) and Appendix B (`main.tex:647-656,887-918`):
    `logNormalParetoPDFReal`, `logNormalParetoPDFRealSimple`, `logNormalParetoPDFReal_eq_simple`,
    `cdf_mul_logNormalPareto_of_nonpos`, `cdf_mul_logNormalPareto_of_pos`,
    `tendsto_cdf_mul_logNormalPareto_nhdsWithin_Ioi_zero`, `continuous_cdf_mul_logNormalPareto`,
    `hasDerivAt_cdf_mul_logNormalPareto`, `lemma3_logNormalPareto_map_mul_eq_withDensity`,
    `lemma3_logNormalPareto_hasPDF`, `lemma3_logNormalPareto_pdf_ae_eq`,
    `tendsto_logNormalParetoPDFReal_div_powerLaw`.
  - Log-normal–Pareto moments and Note #6 (`main.tex:658-664`): `integral_mul_logNormalPareto`,
    `integral_mul_logNormalPareto_pos`, `variance_mul_logNormalPareto`,
    `erratum_logNormalPareto_variance_printed_false`, `erratum_logNormalPareto_variance_ne_prod`.

## Formalization notes

* Note #5 (`main.tex:622,625`): the printed variance formula
  `nY / (nY - 2) * exp (σX^2 - 1) * exp (2 * μX + σX^2)` is false for every `μX`, `σX > 0`, and
  `nY > 2` (it differs from the true variance `nY / (nY - 2) * exp (2 * μX + 2 * σX^2)` by a
  factor of `e⁻¹`), and the accompanying claim that `Var(Z)` decreases to `Var(X)` as `nY → ∞` is
  also false: `Var(Z)` decreases to `E[X²] = exp (2 * μX + 2 * σX^2)`, which exceeds `Var(X)` by
  `E[X]² = exp (2 * μX + σX^2) > 0`.
* Erratum #6 (`main.tex:661,663`): the printed variance formula
  `(θY * aY / (aY - 2)) * (exp (σX^2) - 1) * exp (σX^2)` omits the squared scale factor `θY^2` and
  drops the `E[X]^2 * Var(Y)` contribution; the true variance is
  `θY^2 * aY * exp (σX^2) * (exp (σX^2) / (aY - 2) - aY / (aY - 1)^2)`. Moreover, the prose claim
  that `Var(Z) = Var(X) * Var(Y)` is false for all `σX > 0`, `θY > 0`, `aY > 2`, since
  `Var(Z) > Var(X) * Var(Y)` strictly.
* Self-cancelling factor in Lemma 3 (`main.tex:650,652,915`): the first and third terms of the
  printed 3-term PDF each carry an extra factor `θY` relative to the chain-rule derivative of the
  CDF, but those two terms cancel identically for all `σX > 0`, `θY > 0`, `z > 0`, so Lemma 3
  itself is valid and equals the simplified 1-term closed form `logNormalParetoPDFRealSimple`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_13487

/-! ### 1. Section 4.3: Log-Normal and Student's t Product -/

section LogNormalStudentT

private lemma logNormalVar_ne_zero {σX : ℝ} (hσX : 0 < σX) :
    NNReal.mk (σX ^ 2) (sq_nonneg σX) ≠ 0 := by
  intro h
  exact (sq_pos_of_pos hσX).ne' (congrArg NNReal.toReal h)

private lemma logNormalPDFReal_sq_of_pos {μX σX x : ℝ} (hσX : 0 < σX) (hx : 0 < x) :
    logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)) x =
      (x * (√(2 * π) * σX))⁻¹ * Real.exp (-(Real.log x - μX) ^ 2 / (2 * σX ^ 2)) := by
  rw [logNormalPDFReal_of_pos hx]
  have hsqrt : √(2 * π * ((NNReal.mk (σX ^ 2) (sq_nonneg σX) : ℝ≥0) : ℝ)) = √(2 * π) * σX := by
    change √(2 * π * σX ^ 2) = √(2 * π) * σX
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσX.le]
  rw [hsqrt]
  rfl

private lemma hasLaw_logNormal_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μX σX : ℝ} (hσX : 0 < σX)
    (hX : HasLaw X (logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P) :
    HasLaw X (volume.withDensity fun x ↦
      ENNReal.ofReal (logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)) x)) P := by
  have hv := logNormalVar_ne_zero hσX
  have hpdf :
      logNormalPDF μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)) =
        fun x ↦ ENNReal.ofReal (logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)) x) :=
    funext (logNormalPDF_eq_ofReal μX _)
  rwa [logNormalMeasure_eq_withDensity μX hv, hpdf] at hX

private lemma hasLaw_studentT_withDensity' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {nY : ℝ} (hY : HasLaw Y (studentTMeasure nY) P) :
    HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (studentTPDFReal nY y)) P := by
  have hpdf : studentTPDF nY = fun y ↦ ENNReal.ofReal (studentTPDFReal nY y) :=
    funext (studentTPDF_eq_ofReal nY)
  rwa [studentTMeasure_def, hpdf] at hY

private lemma logNormalStudentT_const_pos {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY) :
    0 < Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2)) := by
  have hg1 : 0 < Real.Gamma ((nY + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (nY / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma logNormalStudentT_const_eq {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY) :
    (√(2 * π) * σX)⁻¹ * (Real.Gamma ((nY + 1) / 2) / (√(nY * π) * Real.Gamma (nY / 2))) =
      Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2)) := by
  have hsqrt : √(2 * π) * √(π * nY) = π * √(2 * nY) := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * π * (π * nY) = π * π * (2 * nY) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self Real.pi_pos.le]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hg : Real.Gamma (nY / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hs1 : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : √(nY * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : √(2 * nY) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hσX.ne', hpi, hg, hs1, hs2, hs3]
  nlinarith [hsqrt]

/-- Probability density function of the product `Z = X * Y` of independent log-normal
`LogNormal(μX, σX²)` and Student's t `t(nY)` random variables. -/
def logNormalStudentTPDFReal (μX σX nY z : ℝ) : ℝ :=
  (Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
    ∫ x in Ioi (0 : ℝ),
      x ^ (-2 : ℤ) * Real.exp (-(Real.log x - μX) ^ 2 / (2 * σX ^ 2)) *
        (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2))

/-- Definitional unfolding of `logNormalStudentTPDFReal`. -/
theorem logNormalStudentTPDFReal_def (μX σX nY z : ℝ) :
    logNormalStudentTPDFReal μX σX nY z =
      (Real.Gamma ((nY + 1) / 2) / (π * σX * √(2 * nY) * Real.Gamma (nY / 2))) *
        ∫ x in Ioi (0 : ℝ),
          x ^ (-2 : ℤ) * Real.exp (-(Real.log x - μX) ^ 2 / (2 * σX ^ 2)) *
            (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) := by rfl

/-- Nonnegativity of `logNormalStudentTPDFReal` for `0 < σX` and `0 < nY`. -/
theorem logNormalStudentTPDFReal_nonneg (μX : ℝ) {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (z : ℝ) : 0 ≤ logNormalStudentTPDFReal μX σX nY z := by
  rw [logNormalStudentTPDFReal_def]
  refine mul_nonneg (logNormalStudentT_const_pos hσX hnY).le ?_
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  have h1 : 0 ≤ x ^ (-2 : ℤ) * Real.exp (-(Real.log x - μX) ^ 2 / (2 * σX ^ 2)) :=
    mul_nonneg (zpow_nonneg hx.le _) (Real.exp_pos _).le
  have h2 : 0 ≤ (1 + z ^ 2 / (nY * x ^ 2)) ^ (-((nY + 1) / 2)) :=
    Real.rpow_nonneg (by positivity) _
  exact mul_nonneg h1 h2

/-- Even symmetry of `logNormalStudentTPDFReal` around zero. -/
theorem logNormalStudentTPDFReal_neg (μX σX nY z : ℝ) :
    logNormalStudentTPDFReal μX σX nY (-z) = logNormalStudentTPDFReal μX σX nY z := by
  simp only [logNormalStudentTPDFReal_def, neg_sq]

/-- Identification of the independent Rohatgi integral of `logNormalPDFReal` and `studentTPDFReal`
with `logNormalStudentTPDFReal`. -/
theorem rohatgiIndepPDF_logNormalStudentT (μX : ℝ) {σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (z : ℝ) :
    rohatgiIndepPDF (logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) (studentTPDFReal nY)
        z =
      logNormalStudentTPDFReal μX σX nY z := by
  rw [rohatgiIndepPDF_eq_Ioi_of_support_pos (fun x hx ↦ logNormalPDFReal_of_nonpos hx _ _),
    logNormalStudentTPDFReal_def, ← logNormalStudentT_const_eq hσX hnY, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [logNormalPDFReal_sq_of_pos hσX hx, studentTPDFReal_of_pos hnY (z / x)]
  have hsq : (z / x) ^ 2 / nY = z ^ 2 / (nY * x ^ 2) := by ring
  have hx2 : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_two, sq]
  rw [hsq, hx2, mul_inv]
  ring

/-- Law of the product `X * Y` of independent log-normal and Student's t random variables. -/
theorem map_mul_eq_withDensity_logNormalStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (logNormalStudentTPDFReal μX σX nY z)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [IndepFun.map_mul_eq_withDensity hXY hXm hYm
    (measurable_logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (measurable_studentTPDFReal nY)
    (logNormalPDFReal_nonneg μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (studentTPDFReal_nonneg nY)
    (hasLaw_logNormal_withDensity hσX hX) (hasLaw_studentT_withDensity' hY)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [rohatgiIndepPDF_logNormalStudentT μX hσX hnY z]

/-- Existence of a Lebesgue density (`HasPDF`) for the product of independent log-normal and
Student's t random variables. -/
theorem hasPDF_mul_logNormalStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hσX : 0 < σX)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact IndepFun.hasPDF_mul hXY hXm hYm
    (measurable_logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (measurable_studentTPDFReal nY)
    (logNormalPDFReal_nonneg μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (studentTPDFReal_nonneg nY)
    (hasLaw_logNormal_withDensity hσX hX) (hasLaw_studentT_withDensity' hY)

/-- Almost-everywhere identification of `pdf (X * Y) P` with `logNormalStudentTPDFReal`. -/
theorem pdf_mul_logNormalStudentT_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hσX : 0 < σX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (logNormalStudentTPDFReal μX σX nY z) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  filter_upwards [IndepFun.pdf_mul_ae_eq hXY hXm hYm
    (measurable_logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (measurable_studentTPDFReal nY)
    (logNormalPDFReal_nonneg μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (studentTPDFReal_nonneg nY)
    (hasLaw_logNormal_withDensity hσX hX) (hasLaw_studentT_withDensity' hY)] with z hz
  rw [hz, rohatgiIndepPDF_logNormalStudentT μX hσX hnY z]

/-! ### 2. Log-Normal–Student's t Moments and Erratum #5 -/

private lemma memLp_two_of_hasLaw_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μX : ℝ} {v : ℝ≥0} (hX : HasLaw X (logNormalMeasure μX v) P) :
    MemLp X 2 P := by
  have hsq_id : Integrable (fun x : ℝ ↦ x ^ 2) (logNormalMeasure μX v) :=
    integrable_pow_logNormalMeasure μX v 2
  have hsq : Integrable (fun ω ↦ X ω ^ 2) P := by
    rw [← hX.map_eq] at hsq_id
    exact hsq_id.comp_aemeasurable hX.aemeasurable
  exact (memLp_two_iff_integrable_sq hX.aemeasurable.aestronglyMeasurable).mpr hsq

private lemma integrable_of_hasLaw_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μX : ℝ} {v : ℝ≥0} (hX : HasLaw X (logNormalMeasure μX v) P) :
    Integrable X P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (memLp_two_of_hasLaw_logNormal hX).integrable one_le_two

private lemma integrable_of_hasLaw_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {nY : ℝ} (hnY : 1 < nY) (hY : HasLaw Y (studentTMeasure nY) P) :
    Integrable Y P := by
  have hid : Integrable id (studentTMeasure nY) :=
    (integrable_id_studentTMeasure_iff (by linarith)).mpr hnY
  rw [← hY.map_eq] at hid
  exact hid.comp_aemeasurable hY.aemeasurable

private lemma memLp_two_of_hasLaw_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {nY : ℝ} (hnY : 2 < nY) (hY : HasLaw Y (studentTMeasure nY) P) :
    MemLp Y 2 P := by
  have hlp : MemLp id (2 : ℕ) (studentTMeasure nY) :=
    (memLp_id_natCast_studentTMeasure_iff (by linarith) 2).mpr (by exact_mod_cast hnY)
  have hsq_id : Integrable (fun y : ℝ ↦ y ^ 2) (studentTMeasure nY) := hlp.integrable_sq
  rw [← hY.map_eq] at hsq_id
  have hsq : Integrable (fun ω ↦ Y ω ^ 2) P := hsq_id.comp_aemeasurable hY.aemeasurable
  exact (memLp_two_iff_integrable_sq hY.aemeasurable.aestronglyMeasurable).mpr hsq

/-- Expectation of the product of independent log-normal and Student's t (`nY > 1`) random
variables is zero. -/
theorem integral_mul_logNormalStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hnY : 1 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  have hXint := integrable_of_hasLaw_logNormal hX
  have hYint := integrable_of_hasLaw_studentT hnY hY
  have hEY : ∫ ω, Y ω ∂P = 0 := by
    rw [hY.integral_eq, integral_id_studentTMeasure]
  rw [IndepFun.integral_mul_eq hXY hXint hYint, hEY, mul_zero]

/-- Repaired variance of the product of independent log-normal and Student's t (`nY > 2`) random
variables: `Var(X * Y) = nY / (nY - 2) * exp (2 * μX + 2 * σX ^ 2)`. -/
theorem variance_mul_logNormalStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX σX nY : ℝ} (hnY : 2 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    Var[fun ω ↦ X ω * Y ω; P] = nY / (nY - 2) * Real.exp (2 * μX + 2 * σX ^ 2) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_lp := memLp_two_of_hasLaw_logNormal hX
  have hY_lp := memLp_two_of_hasLaw_studentT hnY hY
  have hEY : ∫ ω, Y ω ∂P = 0 := by
    rw [hY.integral_eq, integral_id_studentTMeasure]
  have hEX2 : ∫ ω, X ω ^ 2 ∂P = Real.exp (2 * μX + 2 * σX ^ 2) := by
    have h := hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    simpa only [Function.comp_def, integral_sq_logNormalMeasure, NNReal.coe_mk] using h
  have hEY2 : ∫ ω, Y ω ^ 2 ∂P = nY / (nY - 2) := by
    have h := hY.integral_comp (f := fun y : ℝ ↦ y ^ 2) (continuous_pow 2).aestronglyMeasurable
    simpa only [Function.comp_def, integral_sq_studentTMeasure hnY] using h
  rw [IndepFun.variance_mul_eq hXY hX_lp hY_lp, hEX2, hEY2, hEY]
  ring

/-- The log-normal–Student's t product variance equals `(nY / (nY - 2)) * E[X²]`. -/
theorem variance_mul_logNormalStudentT_eq_mul_secondMoment (μX σX nY : ℝ) :
    nY / (nY - 2) * Real.exp (2 * μX + 2 * σX ^ 2) =
      nY / (nY - 2) *
        ∫ x : ℝ, x ^ 2 ∂logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)) := by
  rw [integral_sq_logNormalMeasure]
  rfl

private lemma tendsto_div_sub_two_atTop : Tendsto (fun n : ℝ ↦ n / (n - 2)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℝ ↦ 1 + 2 / (n - 2)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with n hn
  have hne : n - 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- As `nY → ∞`, the log-normal–Student's t product variance converges to
`E[X²] = exp (2 * μX + 2 * σX ^ 2)`. -/
theorem tendsto_logNormalStudentT_variance (μX σX : ℝ) :
    Tendsto (fun nY : ℝ ↦ nY / (nY - 2) * Real.exp (2 * μX + 2 * σX ^ 2)) atTop
      (𝓝 (Real.exp (2 * μX + 2 * σX ^ 2))) := by
  simpa only [one_mul] using tendsto_div_sub_two_atTop.mul tendsto_const_nhds

/-- The log-normal–Student's t product variance is strictly decreasing in `nY ∈ (2, ∞)`. -/
theorem strictAntiOn_logNormalStudentT_variance (μX σX : ℝ) :
    StrictAntiOn (fun nY : ℝ ↦ nY / (nY - 2) * Real.exp (2 * μX + 2 * σX ^ 2)) (Ioi (2 : ℝ)) := by
  intro a ha b hb hab
  have ha2 : 0 < a - 2 := sub_pos.mpr ha
  have hb2 : 0 < b - 2 := sub_pos.mpr hb
  have hdiv : b / (b - 2) < a / (a - 2) := by
    rw [div_lt_div_iff₀ hb2 ha2]
    nlinarith
  exact mul_lt_mul_of_pos_right hdiv (Real.exp_pos _)

/-- Erratum #5 (general parameter form): for every `μX`, `σX`, and `2 < nY`, the true variance
strictly exceeds the printed formula `nY / (nY - 2) * exp (σX^2 - 1) * exp (2 * μX + σX^2)`. -/
theorem erratum_logNormalStudentT_variance_printed_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {μX σX nY : ℝ} (hnY : 2 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (studentTMeasure nY) P) :
    Var[fun ω ↦ X ω * Y ω; P] ≠
      nY / (nY - 2) * Real.exp (σX ^ 2 - 1) * Real.exp (2 * μX + σX ^ 2) := by
  rw [variance_mul_logNormalStudentT hnY hXY hX hY, mul_assoc, ← Real.exp_add]
  have hr : 0 < nY / (nY - 2) := div_pos (by linarith) (by linarith)
  have hexp : Real.exp (σX ^ 2 - 1 + (2 * μX + σX ^ 2)) < Real.exp (2 * μX + 2 * σX ^ 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact (mul_lt_mul_of_pos_left hexp hr).ne'

/-- Erratum #5 (concrete product-space witness at `μX = 0, σX = 1, nY = 4`): on
`(logNormalMeasure 0 1).prod (studentTMeasure 4)`, the true product variance is `2 * exp 2`,
whereas the printed formula gives `2 * exp 1`. -/
theorem erratum_logNormalStudentT_variance_printed_false :
    Var[fun p : ℝ × ℝ ↦ p.1 * p.2; (logNormalMeasure 0 1).prod (studentTMeasure 4)] ≠
      (4 : ℝ) / (4 - 2) * Real.exp ((1 : ℝ) ^ 2 - 1) * Real.exp (2 * 0 + (1 : ℝ) ^ 2) := by
  let P : Measure (ℝ × ℝ) := (logNormalMeasure 0 1).prod (studentTMeasure 4)
  have _ : IsProbabilityMeasure (studentTMeasure 4) :=
    isProbabilityMeasure_studentTMeasure (by norm_num)
  have _ : IsProbabilityMeasure P := inferInstance
  have hX : HasLaw Prod.fst (logNormalMeasure 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) P := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
    rw [hv]
    simp [P]
  have hY : HasLaw Prod.snd (studentTMeasure 4) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hXY : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P])
  exact erratum_logNormalStudentT_variance_printed_ne (by norm_num) hXY hX hY

/-- Erratum #5 (asymptotic limit discrepancy): the `nY → ∞` limit `exp (2 * μX + 2 * σX ^ 2)` of
`Var(X * Y)` exceeds `Var(X)` by `E[X]² = exp (2 * μX + σX ^ 2) > 0`. -/
theorem erratum_logNormalStudentT_limit_gt_varX (μX σX : ℝ) :
    Var[id; logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))] <
      Real.exp (2 * μX + 2 * σX ^ 2) := by
  rw [variance_id_logNormalMeasure]
  change (Real.exp (σX ^ 2) - 1) * Real.exp (2 * μX + σX ^ 2) < Real.exp (2 * μX + 2 * σX ^ 2)
  have hsub :
      (Real.exp (σX ^ 2) - 1) * Real.exp (2 * μX + σX ^ 2) =
        Real.exp (2 * μX + 2 * σX ^ 2) - Real.exp (2 * μX + σX ^ 2) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hsub]
  linarith [Real.exp_pos (2 * μX + σX ^ 2)]

/-- Erratum #5 (limit refutation): the `nY → ∞` limit `exp (2 * μX + 2 * σX ^ 2)` of `Var(X * Y)`
is never equal to `Var(X)`. -/
theorem erratum_logNormalStudentT_limit_ne_varX (μX σX : ℝ) :
    Real.exp (2 * μX + 2 * σX ^ 2) ≠
      Var[id; logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))] :=
  (erratum_logNormalStudentT_limit_gt_varX μX σX).ne'

end LogNormalStudentT

/-! ### 3. Section 4.4 & Appendix B: Log-Normal and Pareto Product (Lemma 3) -/

section LogNormalPareto

/-- Printed 3-term probability density function of the product `Z = X * Y` of independent
`LogNormal(0, σX²)` and `Pareto(θY, aY)` random variables from Lemma 3. -/
def logNormalParetoPDFReal (σX aY θY z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else
    (θY / (σX * z)) * gaussianPDFReal 0 1 (Real.log (z / θY) / σX) +
      (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) *
        cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX) -
      (θY ^ (aY + 1) * Real.exp (aY ^ 2 * σX ^ 2 / 2) / (σX * z ^ (aY + 1))) *
        gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX)

/-- Definitional unfolding of `logNormalParetoPDFReal`. -/
theorem logNormalParetoPDFReal_def (σX aY θY z : ℝ) :
    logNormalParetoPDFReal σX aY θY z =
      if z ≤ 0 then 0
      else
        (θY / (σX * z)) * gaussianPDFReal 0 1 (Real.log (z / θY) / σX) +
          (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) *
            cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX) -
          (θY ^ (aY + 1) * Real.exp (aY ^ 2 * σX ^ 2 / 2) / (σX * z ^ (aY + 1))) *
            gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX) := by rfl

/-- Simplified 1-term closed form of the log-normal–Pareto product density obtained after
cancelling the outer two terms of `logNormalParetoPDFReal`. -/
def logNormalParetoPDFRealSimple (σX aY θY z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else
    (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) *
      cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX)

/-- Definitional unfolding of `logNormalParetoPDFRealSimple`. -/
theorem logNormalParetoPDFRealSimple_def (σX aY θY z : ℝ) :
    logNormalParetoPDFRealSimple σX aY θY z =
      if z ≤ 0 then 0
      else
        (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) *
          cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX) := by rfl

/-- On `(-∞, 0]`, `logNormalParetoPDFRealSimple` vanishes. -/
theorem logNormalParetoPDFRealSimple_of_nonpos (σX aY θY : ℝ) {z : ℝ} (hz : z ≤ 0) :
    logNormalParetoPDFRealSimple σX aY θY z = 0 := by
  rw [logNormalParetoPDFRealSimple_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

/-- On `(0, ∞)`, `logNormalParetoPDFRealSimple` equals its closed-form expression. -/
theorem logNormalParetoPDFRealSimple_of_pos (σX aY θY : ℝ) {z : ℝ} (hz : 0 < z) :
    logNormalParetoPDFRealSimple σX aY θY z =
      (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) *
        cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX) := by
  rw [logNormalParetoPDFRealSimple_def, ite_eq_right_iff.mpr (fun h ↦ absurd hz (not_lt.mpr h))]

/-- Core Gaussian PDF shift identity behind the cancellation of the first and third terms in
Lemma 3 and its CDF derivative. -/
private lemma gaussianPDFReal_shift_cancel {σX aY θY z : ℝ} (hσX : 0 < σX) (hθY : 0 < θY)
    (hz : 0 < z) :
    (θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / (σX * z ^ (aY + 1))) *
        gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX) =
      (1 / (σX * z)) * gaussianPDFReal 0 1 (Real.log (z / θY) / σX) := by
  have hzt : 0 < z / θY := div_pos hz hθY
  have hrpow : Real.exp (aY * Real.log (z / θY)) = z ^ aY / θY ^ aY := by
    rw [mul_comm, ← Real.rpow_def_of_pos hzt, Real.div_rpow hz.le hθY.le]
  have hpdf :
      gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX) =
        gaussianPDFReal 0 1 (Real.log (z / θY) / σX) *
          Real.exp (aY * Real.log (z / θY)) * Real.exp (-(aY ^ 2 * σX ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]
    dsimp only
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc _ (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hσX.ne']
    ring
  rw [hpdf, hrpow, Real.rpow_add hz, Real.rpow_one]
  have hexp : Real.exp (aY ^ 2 * σX ^ 2 / 2) * Real.exp (-(aY ^ 2 * σX ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hza : z ^ aY ≠ 0 := (Real.rpow_pos_of_pos hz aY).ne'
  have hθa : θY ^ aY ≠ 0 := (Real.rpow_pos_of_pos hθY aY).ne'
  field_simp [hσX.ne', hz.ne', hza, hθa]
  rw [mul_right_comm, hexp, one_mul]

/-- Exact algebraic cancellation: for `0 < σX` and `0 < θY`, the printed 3-term PDF of Lemma 3
equals the simplified 1-term closed form `logNormalParetoPDFRealSimple` for every `z : ℝ`. -/
theorem logNormalParetoPDFReal_eq_simple {σX θY : ℝ} (hσX : 0 < σX) (hθY : 0 < θY) (aY z : ℝ) :
    logNormalParetoPDFReal σX aY θY z = logNormalParetoPDFRealSimple σX aY θY z := by
  rw [logNormalParetoPDFReal_def, logNormalParetoPDFRealSimple_def]
  split_ifs with hz
  · rfl
  · have hz_pos : 0 < z := not_le.mp hz
    have hcancel :=
      congrArg (fun t ↦ θY * t) (gaussianPDFReal_shift_cancel hσX hθY hz_pos (aY := aY))
    have h1 :
        θY * ((θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / (σX * z ^ (aY + 1))) *
          gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX)) =
        (θY ^ (aY + 1) * Real.exp (aY ^ 2 * σX ^ 2 / 2) / (σX * z ^ (aY + 1))) *
          gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX) := by
      rw [Real.rpow_add hθY, Real.rpow_one]
      ring
    have h2 :
        θY * ((1 / (σX * z)) * gaussianPDFReal 0 1 (Real.log (z / θY) / σX)) =
        (θY / (σX * z)) * gaussianPDFReal 0 1 (Real.log (z / θY) / σX) := by
      ring
    rw [h1, h2] at hcancel
    linarith

/-- Nonnegativity of `logNormalParetoPDFRealSimple` for nonnegative `aY` and `θY`. -/
theorem logNormalParetoPDFRealSimple_nonneg (σX : ℝ) {aY θY : ℝ} (haY : 0 ≤ aY) (hθY : 0 ≤ θY)
    (z : ℝ) : 0 ≤ logNormalParetoPDFRealSimple σX aY θY z := by
  rw [logNormalParetoPDFRealSimple_def]
  split_ifs with hz
  · exact le_rfl
  · have hz_pos : 0 < z := not_le.mp hz
    have h1 : 0 ≤ aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) :=
      mul_nonneg (mul_nonneg haY (Real.rpow_nonneg hθY _)) (Real.exp_pos _).le
    have h2 : 0 ≤ z ^ (aY + 1) := Real.rpow_nonneg hz_pos.le _
    exact mul_nonneg (div_nonneg h1 h2) (cdf_nonneg _ _)

/-- Nonnegativity of `logNormalParetoPDFReal` for `0 < σX`, `0 ≤ aY`, and `0 < θY`. -/
theorem logNormalParetoPDFReal_nonneg {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 ≤ aY)
    (hθY : 0 < θY) (z : ℝ) : 0 ≤ logNormalParetoPDFReal σX aY θY z := by
  rw [logNormalParetoPDFReal_eq_simple hσX hθY]
  exact logNormalParetoPDFRealSimple_nonneg σX haY hθY.le z

/-- Borel measurability of `logNormalParetoPDFRealSimple`. -/
theorem measurable_logNormalParetoPDFRealSimple (σX aY θY : ℝ) :
    Measurable (logNormalParetoPDFRealSimple σX aY θY) := by
  have hset : MeasurableSet (Iic (0 : ℝ)) := measurableSet_Iic
  have hg : Measurable (fun z : ℝ ↦
      (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) *
        cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX)) := by
    have h1 : Measurable (fun z : ℝ ↦
        aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) :=
      measurable_const.div (measurable_id.pow_const (aY + 1))
    have harg : Measurable (fun z : ℝ ↦ (Real.log (z / θY) - aY * σX ^ 2) / σX) :=
      ((Real.measurable_log.comp (measurable_id.div_const θY)).sub measurable_const).div_const σX
    have h2 : Measurable (fun z : ℝ ↦
        cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX)) :=
      (monotone_cdf (gaussianReal 0 1)).measurable.comp harg
    exact h1.mul h2
  have heq : logNormalParetoPDFRealSimple σX aY θY =
      fun z : ℝ ↦ if z ∈ Iic (0 : ℝ) then 0 else
        (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)) *
          cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX) :=
    funext fun z ↦ by simp [logNormalParetoPDFRealSimple_def]
  rw [heq]
  exact Measurable.ite hset measurable_const hg

/-- Borel measurability of `logNormalParetoPDFReal` for `0 < σX` and `0 < θY`. -/
theorem measurable_logNormalParetoPDFReal {σX θY : ℝ} (hσX : 0 < σX) (hθY : 0 < θY) (aY : ℝ) :
    Measurable (logNormalParetoPDFReal σX aY θY) := by
  have heq : logNormalParetoPDFReal σX aY θY = logNormalParetoPDFRealSimple σX aY θY :=
    funext (logNormalParetoPDFReal_eq_simple hσX hθY aY)
  rw [heq]
  exact measurable_logNormalParetoPDFRealSimple σX aY θY

private lemma cdf_mul_logNormalPareto_disintegration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (hXY : IndepFun X Y P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) (z : ℝ) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      ∫ x in Ioi (0 : ℝ),
        logNormalPDFReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX)) x *
          cdf (paretoMeasure θY aY) (z / x) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hY_noAtoms : NullSingletonClass (P.map Y) := by
    rw [hY.map_eq, paretoMeasure_eq_withDensity_ofReal]
    infer_instance
  rw [cdf_mul_eq_setIntegral_Ioi_of_indepFun hXY hXm hYm
    (measurable_logNormalPDFReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (logNormalPDFReal_nonneg 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX)))
    (fun x hx ↦ logNormalPDFReal_of_nonpos hx _ _)
    (hasLaw_logNormal_withDensity hσX hX) hY_noAtoms z, hY.map_eq]

/-- For `z ≤ 0`, the CDF of the product of independent log-normal and Pareto random variables
vanishes. -/
theorem cdf_mul_logNormalPareto_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY z : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hz : z ≤ 0)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z = 0 := by
  rw [cdf_mul_logNormalPareto_disintegration hσX hXY hXm hYm hX hY z]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hzx : z / x < θY := (div_nonpos_of_nonpos_of_nonneg hz hx.le).trans_lt hθY
  rw [cdf_paretoMeasure_eq hθY haY, ite_eq_left_iff.mpr (fun h ↦ absurd hzx h), mul_zero]

/-- Auxiliary exponential substitution (Appendix B): the truncated `aY`-th moment integral of
`LogNormal(0, σX²)` on `(0, u]` equals
`exp (aY² σX² / 2) * Φ ((log u - aY σX²) / σX)`. -/
private lemma setIntegral_Ioc_logNormalPDFReal_mul_rpow {σX aY u : ℝ}
    (hσX : 0 < σX) (hu : 0 < u) :
    ∫ x in Ioc (0 : ℝ) u,
        logNormalPDFReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX)) x * x ^ aY =
      Real.exp (aY ^ 2 * σX ^ 2 / 2) *
        cdf (gaussianReal 0 1) ((Real.log u - aY * σX ^ 2) / σX) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := logNormalVar_ne_zero hσX
  have hpdf_ln : logNormalPDF 0 v = fun x ↦ ENNReal.ofReal (logNormalPDFReal 0 v x) :=
    funext (logNormalPDF_eq_ofReal 0 v)
  have hpdf_g : gaussianPDF 0 v = fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 v t) :=
    funext fun _ ↦ rfl
  have hmeas_rpow : Measurable (fun x : ℝ ↦ x ^ aY) := measurable_id.pow_const aY
  have hint_rpow : Integrable (fun x : ℝ ↦ x ^ aY) (logNormalMeasure 0 v) :=
    integrable_rpow_logNormalMeasure 0 v aY
  have hstep1 :
      (∫ x in Ioc (0 : ℝ) u, logNormalPDFReal 0 v x * x ^ aY) =
        ∫ x in Iic u, x ^ aY ∂(logNormalMeasure 0 v) := by
    have hIic_split :
        (∫ x in Iic u, logNormalPDFReal 0 v x * x ^ aY) =
          ∫ x in Ioc (0 : ℝ) u, logNormalPDFReal 0 v x * x ^ aY := by
      have hint_vol : Integrable (fun x : ℝ ↦ logNormalPDFReal 0 v x * x ^ aY) volume := by
        have h1 : Integrable (fun x : ℝ ↦ x ^ aY)
            (volume.withDensity fun x ↦ ENNReal.ofReal (logNormalPDFReal 0 v x)) := by
          rwa [logNormalMeasure_eq_withDensity 0 hv, hpdf_ln] at hint_rpow
        have h := (integrable_withDensity_ofReal_iff (ρ := logNormalPDFReal 0 v)
          (measurable_logNormalPDFReal 0 v).aemeasurable
          (ae_of_all _ (logNormalPDFReal_nonneg 0 v))).mp h1
        simpa only [smul_eq_mul] using h
      rw [← Iic_union_Ioc_eq_Iic hu.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint_vol.integrableOn hint_vol.integrableOn]
      have hzero : ∫ x in Iic (0 : ℝ), logNormalPDFReal 0 v x * x ^ aY = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [logNormalPDFReal_of_nonpos hx, zero_mul]
      rw [hzero, zero_add]
    rw [← hIic_split, logNormalMeasure_eq_withDensity 0 hv, hpdf_ln,
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      integral_withDensity_ofReal (measurable_logNormalPDFReal 0 v).aemeasurable
        (ae_of_all _ (logNormalPDFReal_nonneg 0 v))]
    congr 1
    ext x
    by_cases hx : x ∈ Iic u
    · simp [hx]
    · simp [hx]
  have hstep2 :
      (∫ x in Iic u, x ^ aY ∂(logNormalMeasure 0 v)) =
        ∫ t in Iic (Real.log u), Real.exp (aY * t) ∂(gaussianReal 0 v) := by
    rw [logNormalMeasure_map_exp 0 v, ← integral_indicator measurableSet_Iic,
      integral_map Real.measurable_exp.aemeasurable
        (hmeas_rpow.indicator measurableSet_Iic).aestronglyMeasurable,
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have hmem : Real.exp t ∈ Iic u ↔ t ∈ Iic (Real.log u) := by
      simp only [mem_Iic, (Real.le_log_iff_exp_le hu).symm]
    by_cases ht : t ∈ Iic (Real.log u)
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht,
        Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]
    · rw [indicator_of_notMem (fun h ↦ ht (hmem.mp h)), indicator_of_notMem ht]
  have hstep3 :
      (∫ t in Iic (Real.log u), Real.exp (aY * t) ∂(gaussianReal 0 v)) =
        ∫ t in Iic (Real.log u), gaussianPDFReal 0 v t * Real.exp (aY * t) := by
    rw [gaussianReal_of_var_ne_zero 0 hv, hpdf_g,
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      integral_withDensity_ofReal (measurable_gaussianPDFReal 0 v).aemeasurable
        (ae_of_all _ (gaussianPDFReal_nonneg 0 v))]
    congr 1
    ext t
    by_cases ht : t ∈ Iic (Real.log u)
    · simp [ht]
    · simp [ht]
  have hstep4 :
      (∫ t in Iic (Real.log u), gaussianPDFReal 0 v t * Real.exp (aY * t)) =
        Real.exp (aY ^ 2 * σX ^ 2 / 2) *
          ∫ t in Iic (Real.log u), gaussianPDFReal (aY * σX ^ 2) v t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only
    have hv_coe : (v : ℝ) = σX ^ 2 := rfl
    rw [hv_coe, sub_zero, mul_assoc _ (Real.exp _), ← Real.exp_add,
      mul_left_comm (Real.exp (aY ^ 2 * σX ^ 2 / 2)), ← Real.exp_add]
    congr 2
    field_simp [hσX.ne']
    ring
  rw [hstep1, hstep2, hstep3, hstep4, integral_Iic_gaussianPDFReal (aY * σX ^ 2) hv (Real.log u),
    ← cdf_gaussianReal_eq (aY * σX ^ 2) hv (Real.log u),
    cdf_gaussianReal_eq_cdf_zero_one (aY * σX ^ 2) hv (Real.log u)]
  have hsqrt : √(v : ℝ) = σX := Real.sqrt_sq hσX.le
  rw [hsqrt]

/-- Appendix B exact CDF formula: for `z > 0`, the CDF of the product `Z = X * Y` of independent
`LogNormal(0, σX²)` and `Pareto(θY, aY)` random variables is
`Φ(log(z / θY) / σX) - (θY ^ aY * exp (aY² σX² / 2) / z ^ aY) * Φ((log(z / θY) - aY σX²) / σX)`. -/
theorem cdf_mul_logNormalPareto_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY z : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hz : 0 < z)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      cdf (gaussianReal 0 1) (Real.log (z / θY) / σX) -
        (θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ aY) *
          cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX) := by
  let v : ℝ≥0 := NNReal.mk (σX ^ 2) (sq_nonneg σX)
  have hv : v ≠ 0 := logNormalVar_ne_zero hσX
  have hpdf_ln : logNormalPDF 0 v = fun x ↦ ENNReal.ofReal (logNormalPDFReal 0 v x) :=
    funext (logNormalPDF_eq_ofReal 0 v)
  have hu : 0 < z / θY := div_pos hz hθY
  rw [cdf_mul_logNormalPareto_disintegration hσX hXY hXm hYm hX hY z]
  have hint_fX : Integrable (logNormalPDFReal 0 v) volume := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (logNormalMeasure 0 v) := integrable_const 1
    rw [logNormalMeasure_eq_withDensity 0 hv, hpdf_ln] at h1
    have h2 := (integrable_withDensity_ofReal_iff
      (measurable_logNormalPDFReal 0 v).aemeasurable
      (ae_of_all _ (logNormalPDFReal_nonneg 0 v))).mp h1
    simpa only [smul_eq_mul, mul_one] using h2
  have hint_pos : IntegrableOn (fun x : ℝ ↦ logNormalPDFReal 0 v x *
      cdf (paretoMeasure θY aY) (z / x)) (Ioi (0 : ℝ)) volume := by
    refine hint_fX.integrableOn.mono'
      ((measurable_logNormalPDFReal 0 v).mul
        ((monotone_cdf (paretoMeasure θY aY)).measurable.comp
          (measurable_const.div measurable_id))).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (logNormalPDFReal_nonneg 0 v x),
      Real.norm_of_nonneg (cdf_nonneg _ _)]
    exact mul_le_of_le_one_right (logNormalPDFReal_nonneg 0 v x) (cdf_le_one _ _)
  have hIoi_split :
      (∫ x in Ioi (0 : ℝ), logNormalPDFReal 0 v x * cdf (paretoMeasure θY aY) (z / x)) =
        ∫ x in Ioc (0 : ℝ) (z / θY),
          logNormalPDFReal 0 v x * (1 - (θY / z) ^ aY * x ^ aY) := by
    rw [← Ioc_union_Ioi_eq_Ioi hu.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_pos.mono_set Ioc_subset_Ioi_self) (hint_pos.mono_set (Ioi_subset_Ioi hu.le))]
    have htail : ∫ x in Ioi (z / θY),
        logNormalPDFReal 0 v x * cdf (paretoMeasure θY aY) (z / x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hxpos : 0 < x := hu.trans hx
      have hzx : z / x < θY := (div_lt_iff₀ hxpos).mpr (by
        have := (div_lt_iff₀ hθY).mp hx; linarith)
      rw [cdf_paretoMeasure_eq hθY haY, ite_eq_left_iff.mpr (fun h ↦ absurd hzx h), mul_zero]
    rw [htail, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hxpos : 0 < x := hx.1
    have hzx : θY ≤ z / x := (le_div_iff₀ hxpos).mpr (by
      have := (le_div_iff₀ hθY).mp hx.2; linarith)
    rw [cdf_paretoMeasure_eq hθY haY, ite_eq_right_iff.mpr (fun h ↦ absurd hzx (not_le.mpr h)),
      show θY / (z / x) = (θY / z) * x by field_simp [hxpos.ne', hz.ne'],
      Real.mul_rpow (div_nonneg hθY.le hz.le) hxpos.le]
  have hint_rpow_vol : Integrable (fun x : ℝ ↦ logNormalPDFReal 0 v x * x ^ aY) volume := by
    have h1 := integrable_rpow_logNormalMeasure 0 v aY
    rw [logNormalMeasure_eq_withDensity 0 hv, hpdf_ln] at h1
    have h2 := (integrable_withDensity_ofReal_iff
      (measurable_logNormalPDFReal 0 v).aemeasurable
      (ae_of_all _ (logNormalPDFReal_nonneg 0 v))).mp h1
    simpa only [smul_eq_mul] using h2
  have hsub :
      (∫ x in Ioc (0 : ℝ) (z / θY),
          logNormalPDFReal 0 v x * (1 - (θY / z) ^ aY * x ^ aY)) =
        (∫ x in Ioc (0 : ℝ) (z / θY), logNormalPDFReal 0 v x) -
          (θY / z) ^ aY *
            ∫ x in Ioc (0 : ℝ) (z / θY), logNormalPDFReal 0 v x * x ^ aY := by
    have hfun :
        (fun x : ℝ ↦ logNormalPDFReal 0 v x * (1 - (θY / z) ^ aY * x ^ aY)) =
          fun x ↦ logNormalPDFReal 0 v x - (θY / z) ^ aY * (logNormalPDFReal 0 v x * x ^ aY) :=
      funext fun x ↦ by ring
    rw [hfun,
      integral_sub hint_fX.integrableOn (hint_rpow_vol.const_mul ((θY / z) ^ aY)).integrableOn,
      integral_const_mul]
  have hfirst :
      (∫ x in Ioc (0 : ℝ) (z / θY), logNormalPDFReal 0 v x) =
        cdf (gaussianReal 0 1) (Real.log (z / θY) / σX) := by
    have hIic :
        (∫ x in Iic (z / θY), logNormalPDFReal 0 v x) =
          ∫ x in Ioc (0 : ℝ) (z / θY), logNormalPDFReal 0 v x := by
      rw [← Iic_union_Ioc_eq_Iic hu.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint_fX.integrableOn hint_fX.integrableOn]
      have hzero : ∫ x in Iic (0 : ℝ), logNormalPDFReal 0 v x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ logNormalPDFReal_of_nonpos hx _ _
      rw [hzero, zero_add]
    rw [← hIic, ← measureReal_withDensity_ofReal
        (ae_of_all _ (logNormalPDFReal_nonneg 0 v)) measurableSet_Iic
        (measurable_logNormalPDFReal 0 v).aemeasurable.restrict]
    have hmeas_eq :
        volume.withDensity (fun x ↦ ENNReal.ofReal (logNormalPDFReal 0 v x)) =
          logNormalMeasure 0 v := by
      rw [logNormalMeasure_eq_withDensity 0 hv, hpdf_ln]
    rw [hmeas_eq, ← cdf_eq_real, cdf_logNormalMeasure_eq 0 hv (z / θY),
      ite_eq_right_iff.mpr (fun h ↦ absurd hu (not_lt.mpr h)), sub_zero, cdf_gaussianReal_zero_one]
    have hsqrt : √(2 * (v : ℝ)) = √2 * σX := by
      change √(2 * σX ^ 2) = √2 * σX
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσX.le]
    rw [hsqrt, div_div, mul_comm σX √2]
  rw [hIoi_split, hsub, hfirst, setIntegral_Ioc_logNormalPDFReal_mul_rpow hσX hu,
    Real.div_rpow hθY.le hz.le]
  ring

/-- Right-hand limit of the log-normal–Pareto product CDF at `0`: `lim_{z → 0⁺} F_Z(z) = 0`. -/
theorem tendsto_cdf_mul_logNormalPareto_nhdsWithin_Ioi_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Tendsto (cdf (P.map (fun ω ↦ X ω * Y ω))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hupper :
      Tendsto (fun z : ℝ ↦ cdf (gaussianReal 0 1) (Real.log (z / θY) / σX))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv : Tendsto (fun z : ℝ ↦ z / θY) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun z : ℝ ↦ z / θY) (𝓝 (0 : ℝ)) (𝓝 (0 / θY)) :=
          tendsto_id.div_const θY
        rw [zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact div_pos hz hθY
    have hlog : Tendsto (fun z : ℝ ↦ Real.log (z / θY)) (𝓝[>] (0 : ℝ)) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hdiv
    have harg : Tendsto (fun z : ℝ ↦ Real.log (z / θY) / σX) (𝓝[>] (0 : ℝ)) atBot :=
      hlog.atBot_div_const hσX
    exact (tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp harg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun z ↦ cdf_nonneg _ z
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [cdf_mul_logNormalPareto_of_pos hσX haY hθY hz hXY hXm hYm hX hY]
    have hsub_nn :
        0 ≤ (θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ aY) *
          cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX) :=
      mul_nonneg
        (div_nonneg (mul_nonneg (Real.rpow_nonneg hθY.le _) (Real.exp_pos _).le)
          (Real.rpow_nonneg hz.le _))
        (cdf_nonneg _ _)
    linarith

/-- Differentiation of the Appendix B closed-form CDF at every `z > 0`. -/
private lemma hasDerivAt_logNormalParetoCDF_pos {σX aY θY z : ℝ}
    (hσX : 0 < σX) (hθY : 0 < θY) (hz : 0 < z) :
    HasDerivAt
      (fun t : ℝ ↦
        cdf (gaussianReal 0 1) (Real.log (t / θY) / σX) -
          (θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / t ^ aY) *
            cdf (gaussianReal 0 1) ((Real.log (t / θY) - aY * σX ^ 2) / σX))
      (logNormalParetoPDFReal σX aY θY z) z := by
  have hzt : 0 < z / θY := div_pos hz hθY
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / θY)) z⁻¹ z := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / θY) (1 / θY) z :=
      (hasDerivAt_id z).div_const θY
    have hcomp := (Real.hasDerivAt_log hzt.ne').comp z hdiv
    refine hcomp.congr_deriv ?_
    field_simp [hθY.ne', hz.ne']
  have harg1 : HasDerivAt (fun t : ℝ ↦ Real.log (t / θY) / σX) (1 / (σX * z)) z := by
    refine (hlog.div_const σX).congr_deriv ?_
    field_simp [hσX.ne', hz.ne']
  have harg2 :
      HasDerivAt (fun t : ℝ ↦ (Real.log (t / θY) - aY * σX ^ 2) / σX) (1 / (σX * z)) z := by
    refine ((hlog.sub_const (aY * σX ^ 2)).div_const σX).congr_deriv ?_
    field_simp [hσX.ne', hz.ne']
  have hΦ1 :
      HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (Real.log (t / θY) / σX))
        (gaussianPDFReal 0 1 (Real.log (z / θY) / σX) * (1 / (σX * z))) z :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (Real.log (z / θY) / σX)).comp z harg1
  have hΦ2 :
      HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) ((Real.log (t / θY) - aY * σX ^ 2) / σX))
        (gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX) * (1 / (σX * z))) z :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      ((Real.log (z / θY) - aY * σX ^ 2) / σX)).comp z harg2
  let C : ℝ := θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2)
  have hpow : HasDerivAt (fun t : ℝ ↦ C / t ^ aY) (-(C * aY / z ^ (aY + 1))) z := by
    have hneg : HasDerivAt (fun t : ℝ ↦ t ^ (-aY)) ((-aY) * z ^ (-aY - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    have hmul : HasDerivAt (fun t : ℝ ↦ C * t ^ (-aY)) (C * ((-aY) * z ^ (-aY - 1))) z :=
      hneg.const_mul C
    have heq_fn : (fun t : ℝ ↦ C / t ^ aY) =ᶠ[𝓝 z] fun t ↦ C * t ^ (-aY) := by
      filter_upwards [Ioi_mem_nhds hz] with t ht
      rw [Real.rpow_neg ht.le, div_eq_mul_inv]
    refine (hmul.congr_of_eventuallyEq heq_fn).congr_deriv ?_
    have hexp : -aY - 1 = -(aY + 1) := by ring
    rw [hexp, Real.rpow_neg hz.le]
    ring
  have hprod := hpow.mul hΦ2
  have htot := hΦ1.sub hprod
  refine htot.congr_deriv ?_
  rw [logNormalParetoPDFReal_eq_simple hσX hθY, logNormalParetoPDFRealSimple_of_pos σX aY θY hz]
  have hcancel := gaussianPDFReal_shift_cancel hσX hθY hz (aY := aY)
  have hza1 : z ^ (aY + 1) = z ^ aY * z := by rw [Real.rpow_add hz, Real.rpow_one]
  have hterm :
      C / z ^ aY * (gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX) *
          (1 / (σX * z))) =
        (θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / (σX * z ^ (aY + 1))) *
          gaussianPDFReal 0 1 ((Real.log (z / θY) - aY * σX ^ 2) / σX) := by
    simp only [C]
    rw [hza1]
    ring
  rw [hterm, hcancel]
  simp only [C]
  ring

/-- Derivative of the log-normal–Pareto product CDF at every `z ≠ 0` equals
`logNormalParetoPDFReal σX aY θY z`. -/
theorem hasDerivAt_cdf_mul_logNormalPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY z : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hz : z ≠ 0)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    HasDerivAt (cdf (P.map (fun ω ↦ X ω * Y ω))) (logNormalParetoPDFReal σX aY θY z) z := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hzero : logNormalParetoPDFReal σX aY θY z = 0 := by
      rw [logNormalParetoPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hneg.le h)]
    rw [hzero]
    have heq : cdf (P.map (fun ω ↦ X ω * Y ω)) =ᶠ[𝓝 z] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      exact cdf_mul_logNormalPareto_of_nonpos hσX haY hθY ht.le hXY hXm hYm hX hY
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq
  · have hderiv := hasDerivAt_logNormalParetoCDF_pos hσX hθY hpos (aY := aY)
    have heq : cdf (P.map (fun ω ↦ X ω * Y ω)) =ᶠ[𝓝 z] fun t : ℝ ↦
        cdf (gaussianReal 0 1) (Real.log (t / θY) / σX) -
          (θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / t ^ aY) *
            cdf (gaussianReal 0 1) ((Real.log (t / θY) - aY * σX ^ 2) / σX) := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      exact cdf_mul_logNormalPareto_of_pos hσX haY hθY ht hXY hXm hYm hX hY
    exact hderiv.congr_of_eventuallyEq heq

/-- Continuity of the log-normal–Pareto product CDF on all of `ℝ`. -/
theorem continuous_cdf_mul_logNormalPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Continuous (cdf (P.map (fun ω ↦ X ω * Y ω))) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hval0 : cdf (P.map (fun ω ↦ X ω * Y ω)) 0 = 0 :=
      cdf_mul_logNormalPareto_of_nonpos hσX haY hθY le_rfl hXY hXm hYm hX hY
    have hleft : Tendsto (cdf (P.map (fun ω ↦ X ω * Y ω))) (𝓝[≤] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (cdf_mul_logNormalPareto_of_nonpos hσX haY hθY ht hXY hXm hYm hX hY).symm
    have hright : Tendsto (cdf (P.map (fun ω ↦ X ω * Y ω))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_cdf_mul_logNormalPareto_nhdsWithin_Ioi_zero hσX haY hθY hXY hXm hYm hX hY
    have hnhds : 𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) = 𝓝 (0 : ℝ) := by
      rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ]
    have hboth : Tendsto (cdf (P.map (fun ω ↦ X ω * Y ω))) (𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hleft.sup hright
    rw [hnhds] at hboth
    simpa only [ContinuousAt, hval0] using hboth
  · exact (hasDerivAt_cdf_mul_logNormalPareto hσX haY hθY hz hXY hXm hYm hX hY).continuousAt

/-- Lemma 3 (integrability): `logNormalParetoPDFReal σX aY θY` is Lebesgue integrable. -/
theorem lemma3_logNormalPareto_integrable {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY)
    (hθY : 0 < θY) :
    Integrable (logNormalParetoPDFReal σX aY θY) volume := by
  let P : Measure (ℝ × ℝ) :=
    (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))).prod (paretoMeasure θY aY)
  have _ : IsProbabilityMeasure (paretoMeasure θY aY) :=
    isProbabilityMeasure_paretoMeasure hθY haY
  have _ : IsProbabilityMeasure P := inferInstance
  have _ : IsProbabilityMeasure (P.map fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.mul measurable_snd).aemeasurable).mpr
      inferInstance
  have hX : HasLaw Prod.fst (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hY : HasLaw Prod.snd (paretoMeasure θY aY) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hXY : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P])
  exact (eq_withDensity_of_cdf_hasDerivAt_point (c := (0 : ℝ))
    (continuous_cdf_mul_logNormalPareto hσX haY hθY hXY measurable_fst measurable_snd hX hY)
    (logNormalParetoPDFReal_nonneg hσX haY.le hθY)
    (fun z hz ↦ hasDerivAt_cdf_mul_logNormalPareto hσX haY hθY hz hXY measurable_fst measurable_snd
      hX hY)).1

/-- Lemma 3 (law with printed 3-term density): the product `X * Y` of independent
`LogNormal(0, σX²)` and `Pareto(θY, aY)` random variables has Lebesgue density
`logNormalParetoPDFReal σX aY θY`. -/
theorem lemma3_logNormalPareto_map_mul_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (logNormalParetoPDFReal σX aY θY z)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map fun ω ↦ X ω * Y ω) :=
    (Measure.isProbabilityMeasure_map_iff (hXm.mul hYm).aemeasurable).mpr inferInstance
  exact (eq_withDensity_of_cdf_hasDerivAt_point (c := (0 : ℝ))
    (continuous_cdf_mul_logNormalPareto hσX haY hθY hXY hXm hYm hX hY)
    (logNormalParetoPDFReal_nonneg hσX haY.le hθY)
    (fun z hz ↦ hasDerivAt_cdf_mul_logNormalPareto hσX haY hθY hz hXY hXm hYm hX hY)).2

/-- Lemma 3 (law with simplified 1-term density): the product `X * Y` has Lebesgue density
`logNormalParetoPDFRealSimple σX aY θY`. -/
theorem lemma3_logNormalPareto_map_mul_eq_withDensity_simple {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (logNormalParetoPDFRealSimple σX aY θY z)) := by
  rw [lemma3_logNormalPareto_map_mul_eq_withDensity hσX haY hθY hXY hXm hYm hX hY]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [logNormalParetoPDFReal_eq_simple hσX hθY]

/-- Lemma 3 (`HasPDF`): the product of independent log-normal and Pareto random variables admits a
Lebesgue probability density function. -/
theorem lemma3_logNormalPareto_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlaw : HasLaw (fun ω ↦ X ω * Y ω)
      (volume.withDensity fun z ↦ ENNReal.ofReal (logNormalParetoPDFReal σX aY θY z)) P :=
    ⟨(hXm.mul hYm).aemeasurable,
      lemma3_logNormalPareto_map_mul_eq_withDensity hσX haY hθY hXY hXm hYm hX hY⟩
  exact hasPDF_of_hasLaw_withDensity
    (measurable_logNormalParetoPDFReal hσX hθY aY).ennreal_ofReal.aemeasurable hlaw

/-- Lemma 3 (a.e. density with printed 3-term formula): `pdf (X * Y) P` agrees almost everywhere
with `logNormalParetoPDFReal σX aY θY`. -/
theorem lemma3_logNormalPareto_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (logNormalParetoPDFReal σX aY θY z) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlaw : HasLaw (fun ω ↦ X ω * Y ω)
      (volume.withDensity fun z ↦ ENNReal.ofReal (logNormalParetoPDFReal σX aY θY z)) P :=
    ⟨(hXm.mul hYm).aemeasurable,
      lemma3_logNormalPareto_map_mul_eq_withDensity hσX haY hθY hXY hXm hYm hX hY⟩
  exact pdf_eq_of_hasLaw_withDensity
    (measurable_logNormalParetoPDFReal hσX hθY aY).ennreal_ofReal.aemeasurable hlaw

/-- Lemma 3 (a.e. density with simplified 1-term formula): `pdf (X * Y) P` agrees almost everywhere
with `logNormalParetoPDFRealSimple σX aY θY`. -/
theorem lemma3_logNormalPareto_pdf_ae_eq_simple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (logNormalParetoPDFRealSimple σX aY θY z) := by
  filter_upwards [lemma3_logNormalPareto_pdf_ae_eq hσX haY hθY hXY hXm hYm hX hY] with z hz
  rw [hz, logNormalParetoPDFReal_eq_simple hσX hθY]

/-- Power-law tail asymptotic as `z → +∞`:
`f_Z(z) / (aY * θY ^ aY * exp (aY² σX² / 2) / z ^ (aY + 1)) → 1`. -/
theorem tendsto_logNormalParetoPDFReal_div_powerLaw {σX aY θY : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) :
    Tendsto
      (fun z : ℝ ↦
        logNormalParetoPDFReal σX aY θY z /
          (aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1)))
      atTop (𝓝 1) := by
  have harg : Tendsto (fun z : ℝ ↦ (Real.log (z / θY) - aY * σX ^ 2) / σX) atTop atTop := by
    have h1 : Tendsto (fun z : ℝ ↦ z / θY) atTop atTop :=
      tendsto_id.atTop_div_const hθY
    have h2 : Tendsto (fun z : ℝ ↦ Real.log (z / θY)) atTop atTop :=
      Real.tendsto_log_atTop.comp h1
    have h3 : Tendsto (fun z : ℝ ↦ Real.log (z / θY) - aY * σX ^ 2) atTop atTop := by
      simpa only [sub_eq_add_neg] using h2.atTop_add tendsto_const_nhds
    exact h3.atTop_div_const hσX
  have hcdf :
      Tendsto (fun z : ℝ ↦ cdf (gaussianReal 0 1) ((Real.log (z / θY) - aY * σX ^ 2) / σX))
        atTop (𝓝 1) :=
    (tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp harg
  refine hcdf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [logNormalParetoPDFReal_eq_simple hσX hθY, logNormalParetoPDFRealSimple_of_pos σX aY θY hz]
  have hden : aY * θY ^ aY * Real.exp (aY ^ 2 * σX ^ 2 / 2) / z ^ (aY + 1) ≠ 0 := by
    have h1 : 0 < θY ^ aY := Real.rpow_pos_of_pos hθY aY
    have h2 : 0 < z ^ (aY + 1) := Real.rpow_pos_of_pos hz (aY + 1)
    positivity
  rw [mul_div_cancel_left₀ _ hden]

/-! ### 4. Log-Normal–Pareto Moments and Erratum #6 -/

private lemma integrable_of_hasLaw_pareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θY aY : ℝ} (hθY : 0 < θY) (haY : 1 < aY)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Integrable Y P := by
  have hid : Integrable id (paretoMeasure θY aY) :=
    (integrable_id_paretoMeasure_iff hθY (by linarith)).mpr haY
  rw [← hY.map_eq] at hid
  exact hid.comp_aemeasurable hY.aemeasurable

private lemma memLp_two_of_hasLaw_pareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θY aY : ℝ} (hθY : 0 < θY) (haY : 2 < aY)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    MemLp Y 2 P := by
  have hsq_id : Integrable (fun y : ℝ ↦ y ^ 2) (paretoMeasure θY aY) :=
    (integrable_sq_paretoMeasure_iff hθY (by linarith)).mpr haY
  rw [← hY.map_eq] at hsq_id
  have hsq : Integrable (fun ω ↦ Y ω ^ 2) P := hsq_id.comp_aemeasurable hY.aemeasurable
  exact (memLp_two_iff_integrable_sq hY.aemeasurable.aestronglyMeasurable).mpr hsq

/-- Expectation of the product of independent `LogNormal(0, σX²)` and `Pareto(θY, aY)` (`aY > 1`)
random variables: `E[X * Y] = θY * aY / (aY - 1) * exp (σX² / 2)`. -/
theorem integral_mul_logNormalPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hθY : 0 < θY) (haY : 1 < aY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    ∫ ω, X ω * Y ω ∂P = θY * aY / (aY - 1) * Real.exp (σX ^ 2 / 2) := by
  have hXint := integrable_of_hasLaw_logNormal hX
  have hYint := integrable_of_hasLaw_pareto hθY haY hY
  have hEX : ∫ ω, X ω ∂P = Real.exp (σX ^ 2 / 2) := by
    rw [hX.integral_eq, integral_id_logNormalMeasure]
    simp
  have hEY : ∫ ω, Y ω ∂P = aY * θY / (aY - 1) := by
    rw [hY.integral_eq, integral_id_paretoMeasure hθY haY]
  rw [IndepFun.integral_mul_eq hXY hXint hYint, hEX, hEY]
  ring

/-- Positivity of the expectation `E[X * Y] > 0` for independent log-normal and Pareto (`aY > 1`)
random variables. -/
theorem integral_mul_logNormalPareto_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hθY : 0 < θY) (haY : 1 < aY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    0 < ∫ ω, X ω * Y ω ∂P := by
  rw [integral_mul_logNormalPareto hθY haY hXY hX hY]
  have haY1 : 0 < aY - 1 := by linarith
  have haY0 : 0 < aY := by linarith
  positivity

/-- Repaired variance of the product of independent `LogNormal(0, σX²)` and `Pareto(θY, aY)`
(`aY > 2`) random variables:
`Var(X * Y) = θY² * aY * exp (σX²) * (exp (σX²) / (aY - 2) - aY / (aY - 1)²)`. -/
theorem variance_mul_logNormalPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hθY : 0 < θY) (haY : 2 < aY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Var[fun ω ↦ X ω * Y ω; P] =
      θY ^ 2 * aY * Real.exp (σX ^ 2) *
        (Real.exp (σX ^ 2) / (aY - 2) - aY / (aY - 1) ^ 2) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_lp := memLp_two_of_hasLaw_logNormal hX
  have hY_lp := memLp_two_of_hasLaw_pareto hθY haY hY
  have hEX : ∫ ω, X ω ∂P = Real.exp (σX ^ 2 / 2) := by
    rw [hX.integral_eq, integral_id_logNormalMeasure]
    simp
  have hEY : ∫ ω, Y ω ∂P = aY * θY / (aY - 1) := by
    rw [hY.integral_eq, integral_id_paretoMeasure hθY (by linarith)]
  have hEX2 : ∫ ω, X ω ^ 2 ∂P = Real.exp (2 * σX ^ 2) := by
    have h := hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    simpa only [Function.comp_def, integral_sq_logNormalMeasure, NNReal.coe_mk, mul_zero,
      zero_add] using h
  have hEY2 : ∫ ω, Y ω ^ 2 ∂P = aY * θY ^ 2 / (aY - 2) := by
    have h := hY.integral_comp (f := fun y : ℝ ↦ y ^ 2) (continuous_pow 2).aestronglyMeasurable
    simpa only [Function.comp_def, integral_sq_paretoMeasure hθY haY] using h
  rw [IndepFun.variance_mul_eq hXY hX_lp hY_lp, hEX, hEY, hEX2, hEY2]
  have hexp1 : Real.exp (2 * σX ^ 2) = Real.exp (σX ^ 2) * Real.exp (σX ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (σX ^ 2 / 2) ^ 2 = Real.exp (σX ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have ha1 : aY - 1 ≠ 0 := by linarith
  have ha2 : aY - 2 ≠ 0 := by linarith
  rw [hexp1, mul_pow, hexp2]
  field_simp [ha1, ha2]

/-- Erratum #6 (general parameter discrepancy for `1 ≤ θY`): whenever `2 < aY` and `1 ≤ θY`,
the true variance strictly exceeds the printed formula
`(θY * aY / (aY - 2)) * (exp (σX²) - 1) * exp (σX²)`. -/
theorem erratum_logNormalPareto_variance_printed_gt_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {σX aY θY : ℝ} (haY : 2 < aY) (hθY : 1 ≤ θY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    (θY * aY / (aY - 2)) * (Real.exp (σX ^ 2) - 1) * Real.exp (σX ^ 2) <
      Var[fun ω ↦ X ω * Y ω; P] := by
  have hθY_pos : 0 < θY := lt_of_lt_of_le zero_lt_one hθY
  rw [variance_mul_logNormalPareto hθY_pos haY hXY hX hY]
  have ha1 : 0 < aY - 1 := by linarith
  have ha2 : 0 < aY - 2 := by linarith
  have hfrac : aY / (aY - 1) ^ 2 < 1 / (aY - 2) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos ha1) ha2]
    nlinarith
  have hinner_lt :
      (Real.exp (σX ^ 2) - 1) / (aY - 2) <
        Real.exp (σX ^ 2) / (aY - 2) - aY / (aY - 1) ^ 2 := by
    rw [sub_div]
    linarith
  have hinner_nn : 0 ≤ (Real.exp (σX ^ 2) - 1) / (aY - 2) := by
    have hexp : 1 ≤ Real.exp (σX ^ 2) := Real.one_le_exp (sq_nonneg σX)
    exact div_nonneg (by linarith) ha2.le
  have hcoef : θY * aY * Real.exp (σX ^ 2) ≤ θY ^ 2 * aY * Real.exp (σX ^ 2) := by
    have hθsq : θY ≤ θY ^ 2 := by nlinarith
    have hae : 0 ≤ aY * Real.exp (σX ^ 2) := by positivity
    nlinarith
  have hcoef_pos : 0 < θY ^ 2 * aY * Real.exp (σX ^ 2) := by positivity
  calc
    (θY * aY / (aY - 2)) * (Real.exp (σX ^ 2) - 1) * Real.exp (σX ^ 2)
        = (θY * aY * Real.exp (σX ^ 2)) * ((Real.exp (σX ^ 2) - 1) / (aY - 2)) := by ring
    _ ≤ (θY ^ 2 * aY * Real.exp (σX ^ 2)) * ((Real.exp (σX ^ 2) - 1) / (aY - 2)) :=
        mul_le_mul_of_nonneg_right hcoef hinner_nn
    _ < (θY ^ 2 * aY * Real.exp (σX ^ 2)) *
          (Real.exp (σX ^ 2) / (aY - 2) - aY / (aY - 1) ^ 2) :=
        mul_lt_mul_of_pos_left hinner_lt hcoef_pos

/-- Erratum #6 (concrete product-space witness at `σX = 1, θY = 1, aY = 3`): on
`(logNormalMeasure 0 1).prod (paretoMeasure 1 3)`, the true product variance is
`e * (3 * e - 9 / 4)`, whereas the printed formula gives `e * (3 * e - 3)`. -/
theorem erratum_logNormalPareto_variance_printed_false :
    Var[fun p : ℝ × ℝ ↦ p.1 * p.2; (logNormalMeasure 0 1).prod (paretoMeasure 1 3)] ≠
      ((1 : ℝ) * 3 / (3 - 2)) * (Real.exp ((1 : ℝ) ^ 2) - 1) * Real.exp ((1 : ℝ) ^ 2) := by
  let P : Measure (ℝ × ℝ) := (logNormalMeasure 0 1).prod (paretoMeasure 1 3)
  have _ : IsProbabilityMeasure (paretoMeasure 1 3) :=
    isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure P := inferInstance
  have hX : HasLaw Prod.fst (logNormalMeasure 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) P := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
    rw [hv]
    simp [P]
  have hY : HasLaw Prod.snd (paretoMeasure 1 3) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hXY : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P])
  exact (erratum_logNormalPareto_variance_printed_gt_of_one_le (by norm_num) le_rfl
    hXY hX hY).ne'

/-- Erratum #6 (scaling mismatch when `θY ≠ 1`): doubling `θY` from `1` to `2` quadruples the
true product variance on `(logNormalMeasure 0 1).prod (paretoMeasure θY 3)`, whereas the printed
formula scales only linearly in `θY`. -/
theorem erratum_logNormalPareto_variance_scaling_false :
    Var[fun p : ℝ × ℝ ↦ p.1 * p.2; (logNormalMeasure 0 1).prod (paretoMeasure 2 3)] =
      4 * Var[fun p : ℝ × ℝ ↦ p.1 * p.2; (logNormalMeasure 0 1).prod (paretoMeasure 1 3)] ∧
    Var[fun p : ℝ × ℝ ↦ p.1 * p.2; (logNormalMeasure 0 1).prod (paretoMeasure 2 3)] ≠
      ((2 : ℝ) * 3 / (3 - 2)) * (Real.exp ((1 : ℝ) ^ 2) - 1) * Real.exp ((1 : ℝ) ^ 2) := by
  let P1 : Measure (ℝ × ℝ) := (logNormalMeasure 0 1).prod (paretoMeasure 1 3)
  let P2 : Measure (ℝ × ℝ) := (logNormalMeasure 0 1).prod (paretoMeasure 2 3)
  have _ : IsProbabilityMeasure (paretoMeasure 1 3) :=
    isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure (paretoMeasure 2 3) :=
    isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure P1 := inferInstance
  have _ : IsProbabilityMeasure P2 := inferInstance
  have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
  have hX1 : HasLaw Prod.fst (logNormalMeasure 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) P1 :=
    ⟨measurable_fst.aemeasurable, by rw [hv]; simp [P1]⟩
  have hY1 : HasLaw Prod.snd (paretoMeasure 1 3) P1 :=
    ⟨measurable_snd.aemeasurable, by simp [P1]⟩
  have hXY1 : IndepFun Prod.fst Prod.snd P1 :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P1])
  have hX2 : HasLaw Prod.fst (logNormalMeasure 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) P2 :=
    ⟨measurable_fst.aemeasurable, by rw [hv]; simp [P2]⟩
  have hY2 : HasLaw Prod.snd (paretoMeasure 2 3) P2 :=
    ⟨measurable_snd.aemeasurable, by simp [P2]⟩
  have hXY2 : IndepFun Prod.fst Prod.snd P2 :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P2])
  refine ⟨?_, (erratum_logNormalPareto_variance_printed_gt_of_one_le (by norm_num) (by norm_num)
    hXY2 hX2 hY2).ne'⟩
  change Var[fun p : ℝ × ℝ ↦ p.1 * p.2; P2] = 4 * Var[fun p : ℝ × ℝ ↦ p.1 * p.2; P1]
  rw [variance_mul_logNormalPareto (by norm_num) (by norm_num) hXY2 hX2 hY2,
    variance_mul_logNormalPareto (by norm_num) (by norm_num) hXY1 hX1 hY1]
  ring

/-- Erratum #6 (strict inequality vs. product of marginal variances): for every `0 < σX`,
`0 < θY`, and `2 < aY`, `Var(X * Y) > Var(X) * Var(Y)`. -/
theorem erratum_logNormalPareto_variance_gt_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (hθY : 0 < θY) (haY : 2 < aY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Var[X; P] * Var[Y; P] < Var[fun ω ↦ X ω * Y ω; P] := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_lp := memLp_two_of_hasLaw_logNormal hX
  have hY_lp := memLp_two_of_hasLaw_pareto hθY haY hY
  rw [IndepFun.variance_mul_eq_add hXY hX_lp hY_lp]
  have hEX : ∫ ω, X ω ∂P = Real.exp (σX ^ 2 / 2) := by
    rw [hX.integral_eq, integral_id_logNormalMeasure]
    simp
  have hEY : ∫ ω, Y ω ∂P = aY * θY / (aY - 1) := by
    rw [hY.integral_eq, integral_id_paretoMeasure hθY (by linarith)]
  have hVX : Var[X; P] = (Real.exp (σX ^ 2) - 1) * Real.exp (σX ^ 2) := by
    rw [hX.variance_eq, variance_id_logNormalMeasure]
    change (Real.exp (σX ^ 2) - 1) * Real.exp (2 * 0 + σX ^ 2) = _
    simp
  have hVY : Var[Y; P] = aY * θY ^ 2 / ((aY - 1) ^ 2 * (aY - 2)) := by
    rw [hY.variance_eq, variance_id_paretoMeasure hθY haY]
  have hVX_pos : 0 < Var[X; P] := by
    rw [hVX]
    have hexp : 1 < Real.exp (σX ^ 2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hσX)
    exact mul_pos (by linarith) (Real.exp_pos _)
  have hVY_pos : 0 < Var[Y; P] := by
    rw [hVY]
    have ha0 : 0 < aY := by linarith
    have ha1 : 0 < aY - 1 := by linarith
    have ha2 : 0 < aY - 2 := by linarith
    positivity
  have hEX_pos : 0 < (∫ ω, X ω ∂P) ^ 2 := by
    rw [hEX]
    positivity
  have hEY_pos : 0 < (∫ ω, Y ω ∂P) ^ 2 := by
    rw [hEY]
    have ha0 : 0 < aY := by linarith
    have ha1 : 0 < aY - 1 := by linarith
    positivity
  nlinarith

/-- Erratum #6 (refutation of product-of-variances prose claim): for every `0 < σX`, `0 < θY`,
and `2 < aY`, `Var(X * Y) ≠ Var(X) * Var(Y)`. -/
theorem erratum_logNormalPareto_variance_ne_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX aY θY : ℝ} (hσX : 0 < σX) (hθY : 0 < θY) (haY : 2 < aY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (logNormalMeasure 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Var[fun ω ↦ X ω * Y ω; P] ≠ Var[X; P] * Var[Y; P] :=
  (erratum_logNormalPareto_variance_gt_prod hσX hθY haY hXY hX hY).ne'

end LogNormalPareto

end Papers.arxiv_2111_13487

end
