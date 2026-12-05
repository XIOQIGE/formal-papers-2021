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

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Probability.Kernel.BivariateDensity
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2111_13487.GeneralProduct
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.MultivariateT.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.MultivariateT.Moments
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Products of Student's t Random Variables

This module formalizes Section 3.1 of Adamska–Bielak–Janczura–Wyłomańska (`arXiv:2111.13487`):
the bivariate Student's t distribution constructed from a bivariate standard Gaussian vector and
an independent chi-squared variable, its joint density, marginal Student's t laws, covariance and
non-independence at zero correlation, the dependent and independent product density formulas, and
the moments, monotonicity, and asymptotic variance limits of the independent product.

All results are proved under standard Lean axioms using the canonical `TauCeti` Student's t,
multivariate t, and chi-squared measures together with `ProbabilityTheory.corrMatrix`.

## Main declarations

* `Papers.arxiv_2111_13487.bivStudentTPDFReal`: bivariate Student's t joint density formula.
* `Papers.arxiv_2111_13487.hasLaw_bivStudentT_of_gaussian_chiSquared`: construction of the
  bivariate Student's t vector as `(N₁, N₂) / √(χ² / n)`.
* `Papers.arxiv_2111_13487.multivariateTPDFReal_corrMatrix_eq_bivStudentTPDFReal`,
  `Papers.arxiv_2111_13487.hasBivariatePDF_of_hasLaw_bivStudentT`: explicit bivariate Student's t
  density identification (Eq. (14)).
* `Papers.arxiv_2111_13487.map_eval_bivStudentT`,
  `Papers.arxiv_2111_13487.hasLaw_coord_bivStudentT`,
  `Papers.arxiv_2111_13487.hasPDF_coord_bivStudentT`,
  `Papers.arxiv_2111_13487.pdf_coord_bivStudentT_ae_eq`: univariate Student's t marginal laws
  and densities (Eq. (15)).
* `Papers.arxiv_2111_13487.covariance_bivStudentT`,
  `Papers.arxiv_2111_13487.covariance_bivStudentT_zero`,
  `Papers.arxiv_2111_13487.not_indepFun_bivStudentT_zero`: covariance formula `n / (n - 2) * ρ`
  (Eq. (16)) and failure of independence when `ρ = 0`.
* `Papers.arxiv_2111_13487.bivStudentTProductPDFReal`,
  `Papers.arxiv_2111_13487.rohatgiProductPDF_bivStudentTPDFReal`,
  `Papers.arxiv_2111_13487.map_mul_eq_withDensity_bivStudentT`,
  `Papers.arxiv_2111_13487.hasPDF_mul_bivStudentT`,
  `Papers.arxiv_2111_13487.pdf_mul_bivStudentT_ae_eq`,
  `Papers.arxiv_2111_13487.bivStudentTProductPDFReal_zero_neg`: dependent Student's t product
  density (Eq. (17)) and symmetry at `ρ = 0`.
* `Papers.arxiv_2111_13487.indepStudentTProductPDFReal`,
  `Papers.arxiv_2111_13487.rohatgiIndepPDF_studentTPDFReal`,
  `Papers.arxiv_2111_13487.map_mul_eq_withDensity_indepStudentT`,
  `Papers.arxiv_2111_13487.hasPDF_mul_indepStudentT`,
  `Papers.arxiv_2111_13487.pdf_mul_indepStudentT_ae_eq`,
  `Papers.arxiv_2111_13487.indepStudentTProductPDFReal_neg`: independent Student's t product
  density (Eq. (18)) and symmetry.
* `Papers.arxiv_2111_13487.integral_mul_indepStudentT`,
  `Papers.arxiv_2111_13487.variance_mul_indepStudentT_eq_mul`,
  `Papers.arxiv_2111_13487.variance_mul_indepStudentT`,
  `Papers.arxiv_2111_13487.tendsto_indepStudentTProduct_variance_right`,
  `Papers.arxiv_2111_13487.tendsto_indepStudentTProduct_variance_left`,
  `Papers.arxiv_2111_13487.tendsto_indepStudentTProduct_variance_prod`,
  `Papers.arxiv_2111_13487.strictAntiOn_indepStudentTProduct_variance_left`,
  `Papers.arxiv_2111_13487.strictAntiOn_indepStudentTProduct_variance_right`: independent product
  expectation, variance (Eq. (19)), strict decrease, and asymptotic limits.

## Source correspondence

* `main.tex` (`arXiv:2111.13487`), Section 3.1:
  - Construction (Eq. (13), `main.tex:373-376`): `hasLaw_bivStudentT_of_gaussian_chiSquared`.
  - Eq. (14) (`main.tex:378-380`): `bivStudentTPDFReal`,
    `multivariateTPDFReal_corrMatrix_eq_bivStudentTPDFReal`,
    `hasBivariatePDF_of_hasLaw_bivStudentT`.
  - Eq. (15) (`main.tex:381-385`): `map_eval_bivStudentT`,
    `hasLaw_coord_bivStudentT`, `hasPDF_coord_bivStudentT`, `pdf_coord_bivStudentT_ae_eq`.
  - Covariance & zero-correlation non-independence (Eq. (16), `main.tex:389-393`):
    `covariance_bivStudentT`, `covariance_bivStudentT_zero`,
    `bivStudentTPDFReal_zero_ne_mul_studentTPDFReal`, `not_indepFun_bivStudentT_zero`.
  - Eq. (17) (`main.tex:395-399`): `bivStudentTProductPDFReal`,
    `rohatgiProductPDF_bivStudentTPDFReal`, `map_mul_eq_withDensity_bivStudentT`,
    `hasPDF_mul_bivStudentT`, `pdf_mul_bivStudentT_ae_eq`, `bivStudentTProductPDFReal_zero_neg`.
  - Eq. (18) (`main.tex:402-412`): `indepStudentTProductPDFReal`,
    `rohatgiIndepPDF_studentTPDFReal`, `map_mul_eq_withDensity_indepStudentT`,
    `hasPDF_mul_indepStudentT`, `pdf_mul_indepStudentT_ae_eq`, `indepStudentTProductPDFReal_neg`.
  - Moments, monotonicity & asymptotic limits (Eq. (19), `main.tex:417-424`):
    `integral_mul_indepStudentT`,
    `variance_mul_indepStudentT_eq_mul`, `variance_mul_indepStudentT`,
    `tendsto_indepStudentTProduct_variance_right`, `tendsto_indepStudentTProduct_variance_left`,
    `tendsto_indepStudentTProduct_variance_prod`, `strictAntiOn_indepStudentTProduct_variance_left`,
    `strictAntiOn_indepStudentTProduct_variance_right`, `one_lt_indepStudentTProduct_variance`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_13487

/-! ### 1. Bivariate Student's t Construction, Joint Density, and Marginals -/

section BivariateStudentT

/-- Explicit joint probability density function of the standard bivariate Student's t distribution
with `n` degrees of freedom and correlation parameter `ρ`. -/
def bivStudentTPDFReal (n ρ x y : ℝ) : ℝ :=
  (2 * π * √(1 - ρ ^ 2))⁻¹ *
    (1 + (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (n * (1 - ρ ^ 2))) ^ (-(n + 2) / 2)

/-- Definitional unfolding of `bivStudentTPDFReal`. -/
theorem bivStudentTPDFReal_def (n ρ x y : ℝ) :
    bivStudentTPDFReal n ρ x y =
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        (1 + (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (n * (1 - ρ ^ 2))) ^ (-(n + 2) / 2) := by rfl

private lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg ρ]

private lemma quad_nonneg_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    0 ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := (one_sub_sq_pos_of_abs_lt_one hρ).le
  nlinarith [sq_nonneg (x - ρ * y), sq_nonneg y]

private lemma inv_corrMatrix_quad {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    ⟪WithLp.toLp 2 ![x, y], (corrMatrix ρ)⁻¹.toEuclideanLin (WithLp.toLp 2 ![x, y])⟫ =
      (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (1 - ρ ^ 2) := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  rw [inv_corrMatrix hρ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
  field_simp [h1]
  ring

/-- Positivity of `bivStudentTPDFReal` for `0 < n` and `|ρ| < 1`. -/
theorem bivStudentTPDFReal_pos {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1) (x y : ℝ) :
    0 < bivStudentTPDFReal n ρ x y := by
  rw [bivStudentTPDFReal_def]
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hq : 0 ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := quad_nonneg_of_abs_lt_one hρ x y
  have hbase : 0 < 1 + (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (n * (1 - ρ ^ 2)) := by positivity
  positivity

/-- Nonnegativity of `bivStudentTPDFReal` for `0 < n` and `|ρ| < 1`. -/
theorem bivStudentTPDFReal_nonneg {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1) (x y : ℝ) :
    0 ≤ bivStudentTPDFReal n ρ x y :=
  (bivStudentTPDFReal_pos hn hρ x y).le

/-- Continuity of `(x, y) ↦ bivStudentTPDFReal n ρ x y` for `0 < n` and `|ρ| < 1`. -/
theorem continuous_bivStudentTPDFReal {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1) :
    Continuous (Function.uncurry (bivStudentTPDFReal n ρ)) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hinner : Continuous fun p : ℝ × ℝ ↦
      1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (n * (1 - ρ ^ 2)) := by
    fun_prop
  have hne : ∀ p : ℝ × ℝ,
      1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (n * (1 - ρ ^ 2)) ≠ 0 := by
    intro p
    have hq : 0 ≤ p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2 := quad_nonneg_of_abs_lt_one hρ p.1 p.2
    positivity
  have hfun : Function.uncurry (bivStudentTPDFReal n ρ) = fun p : ℝ × ℝ ↦
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        (1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (n * (1 - ρ ^ 2))) ^ (-(n + 2) / 2) := by
    ext p; exact bivStudentTPDFReal_def n ρ p.1 p.2
  rw [hfun]
  exact continuous_const.mul (hinner.rpow continuous_const fun p ↦ Or.inl (hne p))

/-- Construction of a bivariate Student's t vector from a centred bivariate standard Gaussian vector
and an independent chi-squared variable via `(N₁, N₂) / √(W / n)`. -/
theorem hasLaw_bivStudentT_of_gaussian_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → EuclideanSpace ℝ (Fin 2)} {W : Ω → ℝ} {n ρ : ℝ}
    (hn : 0 < n) (hρ : |ρ| < 1) (hNW : IndepFun N W P)
    (hN : HasLaw N (multivariateGaussian 0 (corrMatrix ρ)) P)
    (hW : HasLaw W (chiSquaredMeasure n) P) :
    HasLaw (fun ω ↦ (√(W ω / n))⁻¹ • N ω) (multivariateTMeasure 0 (corrMatrix ρ) n) P := by
  have hS : (corrMatrix ρ).PosSemidef := posSemidef_corrMatrix_iff.mpr hρ.le
  have hlaw := hasLaw_multivariateT_of_gaussian_chiSquared (0 : EuclideanSpace ℝ (Fin 2))
    hn hS hNW hN hW
  have heq : (fun ω ↦ (0 : EuclideanSpace ℝ (Fin 2)) + √(n / W ω) • N ω) =
      fun ω ↦ (√(W ω / n))⁻¹ • N ω := by
    ext ω i
    simp [← Real.sqrt_inv, inv_div]
  rwa [heq] at hlaw

/-- Identification of `multivariateTPDFReal 0 (corrMatrix ρ) n` with `bivStudentTPDFReal n ρ`. -/
theorem multivariateTPDFReal_corrMatrix_eq_bivStudentTPDFReal {n ρ : ℝ}
    (hn : 0 < n) (hρ : |ρ| < 1) (x y : ℝ) :
    multivariateTPDFReal 0 (corrMatrix ρ) n (WithLp.toLp 2 ![x, y]) =
      bivStudentTPDFReal n ρ x y := by
  have hS : (corrMatrix ρ).PosDef := posDef_corrMatrix_iff.mpr hρ
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hgn : Real.Gamma (n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgam : Real.Gamma ((n + 2) / 2) = (n / 2) * Real.Gamma (n / 2) := by
    have hadd : (n + 2) / 2 = n / 2 + 1 := by ring
    rw [hadd, Real.Gamma_add_one (by positivity)]
  rw [multivariateTPDFReal_of_posDef 0 hn hS, bivStudentTPDFReal_def, det_corrMatrix, sub_zero,
    inv_corrMatrix_quad hρ x y]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [div_self two_ne_zero, rpow_one, hgam, div_div, mul_comm (1 - ρ ^ 2) n, neg_div]
  congr 1
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsq : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  field_simp [hn.ne', hgn, hpi, hsq]

/-- Any `EuclideanSpace ℝ (Fin 2)` random vector with law `multivariateTMeasure 0 (corrMatrix ρ) n`
admits the bivariate Lebesgue density `bivStudentTPDFReal n ρ`. -/
theorem hasBivariatePDF_of_hasLaw_bivStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1)
    (hV_meas : Measurable V) (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) :
    HasBivariatePDF (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P (bivStudentTPDFReal n ρ) := by
  have hS : (corrMatrix ρ).PosDef := posDef_corrMatrix_iff.mpr hρ
  have hlaw : HasLaw V (volume.withDensity fun w ↦
      ENNReal.ofReal (multivariateTPDFReal 0 (corrMatrix ρ) n w)) P := by
    have hwd : multivariateTMeasure 0 (corrMatrix ρ) n =
        volume.withDensity fun w ↦ ENNReal.ofReal (multivariateTPDFReal 0 (corrMatrix ρ) n w) := by
      rw [multivariateTMeasure_eq_withDensity (0 : EuclideanSpace ℝ (Fin 2)) hn hS]
      congr 1
      ext w
      exact multivariateTPDF_eq_ofReal 0 (corrMatrix ρ) n w
    rwa [hwd] at hV
  have hb := hasBivariatePDF_of_hasLaw_euclidean hV_meas
    (measurable_multivariateTPDFReal 0 (corrMatrix ρ) n)
    (multivariateTPDFReal_nonneg 0 (corrMatrix ρ) n) hlaw
  have heq : (fun x y : ℝ ↦ multivariateTPDFReal 0 (corrMatrix ρ) n (WithLp.toLp 2 ![x, y])) =
      bivStudentTPDFReal n ρ := by
    ext x y
    exact multivariateTPDFReal_corrMatrix_eq_bivStudentTPDFReal hn hρ x y
  rwa [heq] at hb

/-- Each coordinate marginal of the standard bivariate Student's t measure is the univariate
Student's t measure with the same degrees of freedom `n`. -/
theorem map_eval_bivStudentT {n ρ : ℝ} (hρ : |ρ| ≤ 1) (i : Fin 2) :
    (multivariateTMeasure 0 (corrMatrix ρ) n).map (fun x ↦ x i) = studentTMeasure n := by
  have hS : (corrMatrix ρ).PosSemidef := posSemidef_corrMatrix_iff.mpr hρ
  rw [map_eval_multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2)) hS n i]
  have hii : corrMatrix ρ i i = 1 := by
    fin_cases i
    · exact corrMatrix_zero_zero ρ
    · exact corrMatrix_one_one ρ
  simp [hii]

/-- Each coordinate of a standard bivariate Student's t vector has law `studentTMeasure n`. -/
theorem hasLaw_coord_bivStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) (i : Fin 2) :
    HasLaw (fun ω ↦ V ω i) (studentTMeasure n) P := by
  have heval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  refine ⟨heval.comp_aemeasurable hV.aemeasurable, ?_⟩
  change P.map ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ∘ V) = studentTMeasure n
  rw [← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hV.aemeasurable,
    hV.map_eq, map_eval_bivStudentT hρ i]

/-- Each coordinate of a standard bivariate Student's t vector admits a Lebesgue density. -/
theorem hasPDF_coord_bivStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) (i : Fin 2) :
    HasPDF (fun ω ↦ V ω i) P volume :=
  hasPDF_of_hasLaw_studentTMeasure (hasLaw_coord_bivStudentT hρ hV i)

/-- Identification of the marginal Lebesgue density of each coordinate with `studentTPDF n`. -/
theorem pdf_coord_bivStudentT_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) (i : Fin 2) :
    pdf (fun ω ↦ V ω i) P volume =ᵐ[volume] studentTPDF n :=
  pdf_eq_studentTPDF_of_hasLaw_studentTMeasure (hasLaw_coord_bivStudentT hρ hV i)

end BivariateStudentT

/-! ### 2. Covariance and Non-Independence at Zero Correlation -/

section CovarianceAndNonIndependence

private lemma inner_single_one (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
  simp [EuclideanSpace.inner_single_left]

/-- Covariance of the coordinates of a standard bivariate Student's t vector:
`cov(X, Y) = n / (n - 2) * ρ` for `n > 2` and `|ρ| ≤ 1`. -/
theorem covariance_bivStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hn : 2 < n) (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) :
    cov[fun ω ↦ V ω 0, fun ω ↦ V ω 1; P] = n / (n - 2) * ρ := by
  have hS : (corrMatrix ρ).PosSemidef := posSemidef_corrMatrix_iff.mpr hρ
  have hcov := covariance_inner_of_hasLaw_multivariateTMeasure hn hS hV
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have h0 : (fun ω ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), V ω⟫) = fun ω ↦ V ω 0 :=
    funext fun ω ↦ inner_single_one 0 (V ω)
  have h1 : (fun ω ↦ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), V ω⟫) = fun ω ↦ V ω 1 :=
    funext fun ω ↦ inner_single_one 1 (V ω)
  rw [h0, h1] at hcov
  rw [hcov]
  congr 1
  rw [inner_single_one 0]
  simp [Matrix.toLpLin_apply, corrMatrix_zero_one]

/-- When `ρ = 0` and `n > 2`, the coordinates of the bivariate Student's t vector are uncorrelated.
-/
theorem covariance_bivStudentT_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n : ℝ} (hn : 2 < n)
    (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix 0) n) P) :
    cov[fun ω ↦ V ω 0, fun ω ↦ V ω 1; P] = 0 := by
  rw [covariance_bivStudentT hn (by simp) hV, mul_zero]

/-- At `ρ = 0`, the bivariate Student's t joint density does not factor as the product of the
univariate Student's t marginal densities. -/
theorem bivStudentTPDFReal_zero_ne_mul_studentTPDFReal {n : ℝ} (hn : 0 < n) :
    ¬ ∀ x y : ℝ, bivStudentTPDFReal n 0 x y = studentTPDFReal n x * studentTPDFReal n y := by
  intro hfac
  have hprod : bivStudentTPDFReal n 0 0 0 * bivStudentTPDFReal n 0 1 1 =
      bivStudentTPDFReal n 0 1 0 * bivStudentTPDFReal n 0 0 1 := by
    rw [hfac 0 0, hfac 1 1, hfac 1 0, hfac 0 1]
    ring
  simp only [bivStudentTPDFReal_def] at hprod
  have hconst : (2 * π * √(1 - (0 : ℝ) ^ 2))⁻¹ ≠ 0 := by
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    simp [hpi]
  have hrpow : (1 + (0 ^ 2 - 2 * 0 * 0 * 0 + 0 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2) *
      (1 + (1 ^ 2 - 2 * 0 * 1 * 1 + 1 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2) =
      (1 + (1 ^ 2 - 2 * 0 * 1 * 0 + 0 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2) *
      (1 + (0 ^ 2 - 2 * 0 * 0 * 1 + 1 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2) := by
    have hmul : ((2 * π * √(1 - (0 : ℝ) ^ 2))⁻¹ * (2 * π * √(1 - (0 : ℝ) ^ 2))⁻¹) *
        ((1 + (0 ^ 2 - 2 * 0 * 0 * 0 + 0 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2) *
          (1 + (1 ^ 2 - 2 * 0 * 1 * 1 + 1 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2)) =
        ((2 * π * √(1 - (0 : ℝ) ^ 2))⁻¹ * (2 * π * √(1 - (0 : ℝ) ^ 2))⁻¹) *
        ((1 + (1 ^ 2 - 2 * 0 * 1 * 0 + 0 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2) *
          (1 + (0 ^ 2 - 2 * 0 * 0 * 1 + 1 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2)) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero hconst hconst) hmul
  have h1 : (1 + 2 / n) ^ (-(n + 2) / 2) = ((1 + 1 / n) ^ 2) ^ (-(n + 2) / 2) := by
    have hsimp : (1 + (0 ^ 2 - 2 * 0 * 0 * 0 + 0 ^ 2) / (n * (1 - 0 ^ 2))) ^ (-(n + 2) / 2) = 1 :=
      by norm_num
    have ha : 1 + (1 ^ 2 - 2 * 0 * 1 * 1 + 1 ^ 2) / (n * (1 - 0 ^ 2)) = 1 + 2 / n := by ring
    have hb : 1 + (1 ^ 2 - 2 * 0 * 1 * 0 + 0 ^ 2) / (n * (1 - 0 ^ 2)) = 1 + 1 / n := by ring
    have hc : 1 + (0 ^ 2 - 2 * 0 * 0 * 1 + 1 ^ 2) / (n * (1 - 0 ^ 2)) = 1 + 1 / n := by ring
    rw [hsimp, one_mul, ha, hb, hc, ← Real.mul_rpow (by positivity) (by positivity), ← sq] at hrpow
    exact hrpow
  have hexp : -(n + 2) / 2 ≠ 0 := by linarith
  have hbase : 1 + 2 / n = (1 + 1 / n) ^ 2 :=
    Real.rpow_left_injOn hexp (by positivity : (0 : ℝ) ≤ 1 + 2 / n)
      (by positivity : (0 : ℝ) ≤ (1 + 1 / n) ^ 2) h1
  have hdiff : (1 / n) ^ 2 = 0 := by
    linarith [show (1 + 1 / n) ^ 2 = 1 + 2 / n + (1 / n) ^ 2 by ring]
  have hpos : 0 < (1 / n) ^ 2 := by positivity
  linarith

/-- For every `n > 0`, the coordinates of an uncorrelated (`ρ = 0`) bivariate Student's t vector
are not independent. -/
theorem not_indepFun_bivStudentT_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n : ℝ} (hn : 0 < n)
    (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix 0) n) P) :
    ¬ IndepFun (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P := by
  intro hind
  have hρ : |(0 : ℝ)| < 1 := by simp
  have hS : (corrMatrix 0).PosDef := posDef_corrMatrix_iff.mpr hρ
  have _ : IsProbabilityMeasure (multivariateTMeasure 0 (corrMatrix 0) n) :=
    isProbabilityMeasure_multivariateTMeasure 0 hn hS.posSemidef
  have _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have _ : IsProbabilityMeasure (studentTMeasure n) := isProbabilityMeasure_studentTMeasure hn
  have hX_ae : AEMeasurable (fun ω ↦ V ω 0) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp_aemeasurable hV.aemeasurable
  have hY_ae : AEMeasurable (fun ω ↦ V ω 1) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp_aemeasurable hV.aemeasurable
  have hX_law : HasLaw (fun ω ↦ V ω 0) (studentTMeasure n) P :=
    hasLaw_coord_bivStudentT hρ.le hV 0
  have hY_law : HasLaw (fun ω ↦ V ω 1) (studentTMeasure n) P :=
    hasLaw_coord_bivStudentT hρ.le hV 1
  have hpair_prod : P.map (fun ω ↦ (V ω 0, V ω 1)) =
      (studentTMeasure n).prod (studentTMeasure n) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_ae hY_ae).mp hind, hX_law.map_eq, hY_law.map_eq]
  let e1 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ := e1.trans MeasurableEquiv.finTwoArrow
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map e = volume := by
    have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map e1 = volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).map_eq
    have hvol2 : (volume : Measure (Fin 2 → ℝ)).map MeasurableEquiv.finTwoArrow = volume :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).map_eq
    change (volume : Measure (EuclideanSpace ℝ (Fin 2))).map (MeasurableEquiv.finTwoArrow ∘ e1) =
      volume
    rw [← Measure.map_map MeasurableEquiv.finTwoArrow.measurable e1.measurable, hvol1, hvol2]
  have hpair_biv : P.map (fun ω ↦ (V ω 0, V ω 1)) =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivStudentTPDFReal n 0 p.1 p.2)) := by
    have hcomp : (fun ω ↦ (V ω 0, V ω 1)) = e ∘ V := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hV.aemeasurable,
      hV.map_eq, multivariateTMeasure_eq_withDensity 0 hn hS, MeasurableEquiv.map_withDensity, hvol]
    refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
    have he_symm : e.symm p = WithLp.toLp 2 ![p.1, p.2] := by
      ext i; fin_cases i <;> rfl
    dsimp only
    rw [he_symm, multivariateTPDF_eq_ofReal,
      multivariateTPDFReal_corrMatrix_eq_bivStudentTPDFReal hn hρ p.1 p.2]
  have hprod_wd : (studentTMeasure n).prod (studentTMeasure n) =
      volume.withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (studentTPDFReal n p.1 * studentTPDFReal n p.2)) := by
    ext s hs
    rw [Measure.prod_apply hs, studentTMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_studentTPDF n)
        (measurable_measure_prodMk_left hs),
      withDensity_apply _ hs, Measure.volume_eq_prod, ← lintegral_indicator hs]
    have hpm : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (studentTPDFReal n p.1 * studentTPDFReal n p.2)) :=
      (((measurable_studentTPDFReal n).comp measurable_fst).mul
        ((measurable_studentTPDFReal n).comp measurable_snd)).ennreal_ofReal
    rw [lintegral_prod _ (hpm.indicator hs).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, studentTPDF_eq_ofReal]
    rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
      ← lintegral_indicator (hs.preimage measurable_prodMk_left),
      ← lintegral_const_mul _ ((measurable_studentTPDF n).indicator
        (hs.preimage measurable_prodMk_left))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ s
    · rw [indicator_of_mem (show y ∈ Prod.mk x ⁻¹' s from hxy), indicator_of_mem hxy,
        studentTPDF_eq_ofReal, ENNReal.ofReal_mul (studentTPDFReal_nonneg n x)]
    · rw [indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' s from hxy), indicator_of_notMem hxy]
      simp
  have hwd_eq : volume.withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivStudentTPDFReal n 0 p.1 p.2)) =
      volume.withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (studentTPDFReal n p.1 * studentTPDFReal n p.2)) := by
    rw [← hpair_biv, hpair_prod, hprod_wd]
  have hf1_m : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivStudentTPDFReal n 0 p.1 p.2)) :=
    (continuous_bivStudentTPDFReal hn hρ).measurable.ennreal_ofReal
  have hf2_m : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (studentTPDFReal n p.1 * studentTPDFReal n p.2)) :=
    (((measurable_studentTPDFReal n).comp measurable_fst).mul
      ((measurable_studentTPDFReal n).comp measurable_snd)).ennreal_ofReal
  have hae_enn : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivStudentTPDFReal n 0 p.1 p.2)) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (studentTPDFReal n p.1 * studentTPDFReal n p.2) :=
    (withDensity_eq_iff_of_sigmaFinite hf1_m.aemeasurable hf2_m.aemeasurable).mp hwd_eq
  have hae_real : (fun p : ℝ × ℝ ↦ bivStudentTPDFReal n 0 p.1 p.2) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ studentTPDFReal n p.1 * studentTPDFReal n p.2 := by
    filter_upwards [hae_enn] with p hp
    have := congrArg ENNReal.toReal hp
    rwa [ENNReal.toReal_ofReal (bivStudentTPDFReal_nonneg hn hρ p.1 p.2),
      ENNReal.toReal_ofReal (mul_nonneg (studentTPDFReal_nonneg n p.1)
        (studentTPDFReal_nonneg n p.2))] at this
  have hcont_t : Continuous (studentTPDFReal n) := by
    have hfun : studentTPDFReal n = fun x : ℝ ↦
        Real.Gamma ((n + 1) / 2) / (√(n * π) * Real.Gamma (n / 2)) *
          (1 + x ^ 2 / n) ^ (-((n + 1) / 2)) :=
      funext (studentTPDFReal_of_pos hn)
    rw [hfun]
    have hinner : Continuous (fun x : ℝ ↦ 1 + x ^ 2 / n) := by fun_prop
    exact continuous_const.mul (hinner.rpow continuous_const fun x ↦ Or.inl (by positivity))
  have hcont2 : Continuous (fun p : ℝ × ℝ ↦ studentTPDFReal n p.1 * studentTPDFReal n p.2) :=
    (hcont_t.comp continuous_fst).mul (hcont_t.comp continuous_snd)
  have hpt : (fun p : ℝ × ℝ ↦ bivStudentTPDFReal n 0 p.1 p.2) =
      fun p : ℝ × ℝ ↦ studentTPDFReal n p.1 * studentTPDFReal n p.2 :=
    (Continuous.ae_eq_iff_eq volume (continuous_bivStudentTPDFReal hn hρ) hcont2).mp hae_real
  exact bivStudentTPDFReal_zero_ne_mul_studentTPDFReal hn fun x y ↦ congrFun hpt (x, y)

end CovarianceAndNonIndependence

/-! ### 3. Dependent Student's t Product Density -/

section DependentProduct

/-- Dependent bivariate Student's t product density integral formula for `Z = X * Y`. -/
def bivStudentTProductPDFReal (n ρ z : ℝ) : ℝ :=
  (2 * π * √(1 - ρ ^ 2))⁻¹ *
    ∫ x : ℝ, |x|⁻¹ *
      (1 + (x ^ 2 - 2 * ρ * z + z ^ 2 / x ^ 2) / (n * (1 - ρ ^ 2))) ^ (-(n + 2) / 2)

/-- Definitional unfolding of `bivStudentTProductPDFReal`. -/
theorem bivStudentTProductPDFReal_def (n ρ z : ℝ) :
    bivStudentTProductPDFReal n ρ z =
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        ∫ x : ℝ, |x|⁻¹ *
          (1 + (x ^ 2 - 2 * ρ * z + z ^ 2 / x ^ 2) / (n * (1 - ρ ^ 2))) ^ (-(n + 2) / 2) := by
  rfl

/-- The dependent Rohatgi integral of `bivStudentTPDFReal n ρ` equals
`bivStudentTProductPDFReal n ρ`. -/
theorem rohatgiProductPDF_bivStudentTPDFReal (n ρ z : ℝ) :
    rohatgiProductPDF (bivStudentTPDFReal n ρ) z = bivStudentTProductPDFReal n ρ z := by
  rw [rohatgiProductPDF_def, bivStudentTProductPDFReal_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [bivStudentTPDFReal_def]
  by_cases hx : x = 0
  · simp [hx]
  · have hmul : 2 * ρ * x * (z / x) = 2 * ρ * z := by
      rw [mul_assoc, mul_div_cancel₀ z hx]
    rw [hmul, div_pow]
    ring

/-- Nonnegativity of `bivStudentTProductPDFReal` for `0 < n` and `|ρ| < 1`. -/
theorem bivStudentTProductPDFReal_nonneg {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1) (z : ℝ) :
    0 ≤ bivStudentTProductPDFReal n ρ z := by
  rw [← rohatgiProductPDF_bivStudentTPDFReal]
  exact rohatgiProductPDF_nonneg (bivStudentTPDFReal_nonneg hn hρ) z

/-- Law of the product `X * Y` of the coordinates of a standard bivariate Student's t vector. -/
theorem map_mul_eq_withDensity_bivStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1)
    (hV_meas : Measurable V) (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) :
    P.map (fun ω ↦ V ω 0 * V ω 1) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (bivStudentTProductPDFReal n ρ z)) := by
  have _ : IsProbabilityMeasure (multivariateTMeasure 0 (corrMatrix ρ) n) :=
    isProbabilityMeasure_multivariateTMeasure 0 hn (posSemidef_corrMatrix_iff.mpr hρ.le)
  have _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hb := hasBivariatePDF_of_hasLaw_bivStudentT hn hρ hV_meas hV
  simpa only [rohatgiProductPDF_bivStudentTPDFReal] using HasBivariatePDF.map_mul_eq_withDensity hb

/-- Existence of a Lebesgue density for `X * Y` when `(X, Y)` is bivariate Student's t. -/
theorem hasPDF_mul_bivStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1)
    (hV_meas : Measurable V) (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) :
    HasPDF (fun ω ↦ V ω 0 * V ω 1) P volume := by
  have _ : IsProbabilityMeasure (multivariateTMeasure 0 (corrMatrix ρ) n) :=
    isProbabilityMeasure_multivariateTMeasure 0 hn (posSemidef_corrMatrix_iff.mpr hρ.le)
  have _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  exact HasBivariatePDF.hasPDF_mul (hasBivariatePDF_of_hasLaw_bivStudentT hn hρ hV_meas hV)

/-- Almost-everywhere identification of `pdf (X * Y) P` with `bivStudentTProductPDFReal n ρ`. -/
theorem pdf_mul_bivStudentT_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {n ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1)
    (hV_meas : Measurable V) (hV : HasLaw V (multivariateTMeasure 0 (corrMatrix ρ) n) P) :
    pdf (fun ω ↦ V ω 0 * V ω 1) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (bivStudentTProductPDFReal n ρ z) := by
  have _ : IsProbabilityMeasure (multivariateTMeasure 0 (corrMatrix ρ) n) :=
    isProbabilityMeasure_multivariateTMeasure 0 hn (posSemidef_corrMatrix_iff.mpr hρ.le)
  have _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hb := hasBivariatePDF_of_hasLaw_bivStudentT hn hρ hV_meas hV
  simpa only [rohatgiProductPDF_bivStudentTPDFReal] using HasBivariatePDF.pdf_mul_ae_eq hb

/-- At `ρ = 0`, the dependent Student's t product density is an even function of `z`. -/
theorem bivStudentTProductPDFReal_zero_neg (n z : ℝ) :
    bivStudentTProductPDFReal n 0 (-z) = bivStudentTProductPDFReal n 0 z := by
  simp only [bivStudentTProductPDFReal_def, mul_zero, zero_mul, neg_sq]

end DependentProduct

/-! ### 4. Independent Student's t Product Density -/

section IndependentProduct

/-- Independent Student's t product density integral formula for `Z = X * Y` with degrees of
freedom `nX` and `nY`. -/
def indepStudentTProductPDFReal (nX nY z : ℝ) : ℝ :=
  (2 * Real.Gamma ((nX + 1) / 2) * Real.Gamma ((nY + 1) / 2)) /
    (√(nX * nY) * π * Real.Gamma (nX / 2) * Real.Gamma (nY / 2)) *
    ∫ x in Ioi (0 : ℝ),
      x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2)) *
        (1 + z ^ 2 / (x ^ 2 * nY)) ^ (-((nY + 1) / 2))

/-- Definitional unfolding of `indepStudentTProductPDFReal`. -/
theorem indepStudentTProductPDFReal_def (nX nY z : ℝ) :
    indepStudentTProductPDFReal nX nY z =
      (2 * Real.Gamma ((nX + 1) / 2) * Real.Gamma ((nY + 1) / 2)) /
        (√(nX * nY) * π * Real.Gamma (nX / 2) * Real.Gamma (nY / 2)) *
        ∫ x in Ioi (0 : ℝ),
          x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2)) *
            (1 + z ^ 2 / (x ^ 2 * nY)) ^ (-((nY + 1) / 2)) := by rfl

private lemma studentTPDFReal_le_at_zero {n : ℝ} (hn : 0 < n) (x : ℝ) :
    studentTPDFReal n x ≤ studentTPDFReal n 0 := by
  rw [studentTPDFReal_of_pos hn x, studentTPDFReal_of_pos hn 0]
  have hc : 0 < Real.Gamma ((n + 1) / 2) / (√(n * π) * Real.Gamma (n / 2)) :=
    studentT_const_pos hn
  have hrpow : (1 + x ^ 2 / n) ^ (-((n + 1) / 2)) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 1 + x ^ 2 / n := by
      have : 0 ≤ x ^ 2 / n := by positivity
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  simpa using mul_le_mul_of_nonneg_left hrpow hc.le

private lemma integrable_rohatgi_studentT_of_ne_zero {nX nY z : ℝ}
    (hnX : 0 < nX) (hnY : 0 < nY) (hz : z ≠ 0) :
    Integrable (fun x : ℝ ↦ |x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (z / x)) volume := by
  let cX := studentTPDFReal nX 0
  let cY := studentTPDFReal nY 0
  let M := cX * cY * (z ^ 2 / nY) ^ (-((nY + 1) / 2))
  have hcX_pos : 0 < cX := studentTPDFReal_pos hnX 0
  have hcY_pos : 0 < cY := studentTPDFReal_pos hnY 0
  have hM_nn : 0 ≤ M := by positivity
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ |x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (z / x)) volume :=
    ((continuous_abs.measurable.inv.mul (measurable_studentTPDFReal nX)).mul
      ((measurable_studentTPDFReal nY).comp (measurable_const.div measurable_id))
      ).aestronglyMeasurable
  have hdom_int : Integrable (fun x : ℝ ↦
      cY * studentTPDFReal nX x + (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M) x) volume :=
    ((integrable_studentTPDFReal nX).const_mul cY).add
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
  refine hdom_int.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hval_nn : 0 ≤ |x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (z / x) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) (studentTPDFReal_nonneg nX x))
      (studentTPDFReal_nonneg nY (z / x))
  rw [Real.norm_of_nonneg hval_nn]
  by_cases hx1 : |x| ≤ 1
  · have hmem : x ∈ Icc (-1 : ℝ) 1 := abs_le.mp hx1
    rw [indicator_of_mem hmem]
    have hfirst_nn : 0 ≤ cY * studentTPDFReal nX x :=
      mul_nonneg hcY_pos.le (studentTPDFReal_nonneg nX x)
    suffices |x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (z / x) ≤ M by linarith
    by_cases hx0 : x = 0
    · simp [hx0, hM_nn]
    · have habs_pos : 0 < |x| := abs_pos.mpr hx0
      have hX_le : studentTPDFReal nX x ≤ cX := studentTPDFReal_le_at_zero hnX x
      have hY_eq : studentTPDFReal nY (z / x) =
          cY * (1 + (z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) := by
        simp [cY, studentTPDFReal_of_pos hnY]
      have hpow_le : (1 + (z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) ≤
          ((z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) := by
        have hpos : 0 < (z / x) ^ 2 / nY := by positivity
        exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
      have hpow_eq : ((z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) =
          (z ^ 2 / nY) ^ (-((nY + 1) / 2)) * |x| ^ (nY + 1) := by
        have hrew : (z / x) ^ 2 / nY = (z ^ 2 / nY) * (|x| ^ 2)⁻¹ := by
          rw [sq_abs, div_pow]
          ring
        rw [hrew, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          ← Real.rpow_natCast |x| 2, ← Real.rpow_mul habs_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * ((nY + 1) / 2) = nY + 1 by ring]
      have hxpow : |x|⁻¹ * |x| ^ (nY + 1) ≤ 1 := by
        rw [Real.rpow_add habs_pos, Real.rpow_one, mul_comm (|x| ^ nY) |x|, ← mul_assoc,
          inv_mul_cancel₀ habs_pos.ne', one_mul]
        exact Real.rpow_le_one habs_pos.le hx1 hnY.le
      calc
        |x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (z / x)
            ≤ |x|⁻¹ * cX * (cY * ((z ^ 2 / nY) ^ (-((nY + 1) / 2)) * |x| ^ (nY + 1))) := by
              rw [hY_eq]
              have h1 : |x|⁻¹ * studentTPDFReal nX x ≤ |x|⁻¹ * cX :=
                mul_le_mul_of_nonneg_left hX_le (inv_nonneg.mpr habs_pos.le)
              have h2 : cY * (1 + (z / x) ^ 2 / nY) ^ (-((nY + 1) / 2)) ≤
                  cY * ((z ^ 2 / nY) ^ (-((nY + 1) / 2)) * |x| ^ (nY + 1)) := by
                rw [← hpow_eq]
                exact mul_le_mul_of_nonneg_left hpow_le hcY_pos.le
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = M * (|x|⁻¹ * |x| ^ (nY + 1)) := by simp only [M]; ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hxpow hM_nn
        _ = M := mul_one M
  · have hgt : 1 < |x| := not_le.mp hx1
    have hnotmem : x ∉ Icc (-1 : ℝ) 1 := fun h ↦ hx1 (abs_le.mpr h)
    rw [indicator_of_notMem hnotmem, add_zero]
    have hinv_le : |x|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
    have hY_le : studentTPDFReal nY (z / x) ≤ cY := studentTPDFReal_le_at_zero hnY (z / x)
    calc
      |x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (z / x)
          ≤ 1 * studentTPDFReal nX x * cY := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (studentTPDFReal_nonneg nX x))
              hY_le (studentTPDFReal_nonneg nY (z / x))
              (mul_nonneg zero_le_one (studentTPDFReal_nonneg nX x))
      _ = cY * studentTPDFReal nX x := by ring

private lemma not_integrableOn_inv_t_Ioi {nX : ℝ} (hnX : 0 < nX) :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2)))
      (Ioi (0 : ℝ)) volume := by
  intro hint
  have hIoc : IntegrableOn (fun x : ℝ ↦ x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2)))
      (Ioc (0 : ℝ) 1) volume :=
    hint.mono_set (fun x hx ↦ hx.1)
  let c : ℝ := (1 + 1 / nX) ^ (-((nX + 1) / 2))
  have hc_pos : 0 < c := by positivity
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc (0 : ℝ) 1) volume := by
    have hscaled : IntegrableOn (fun x : ℝ ↦ c⁻¹ * (x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2))))
        (Ioc (0 : ℝ) 1) volume := hIoc.const_mul c⁻¹
    refine hscaled.mono' (measurable_id.inv.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hx_pos : 0 < x := hx.1
    have hx_le : x ≤ 1 := hx.2
    have h1 : 1 + x ^ 2 / nX ≤ 1 + 1 / nX := by
      have hsq : x ^ 2 ≤ 1 := by nlinarith
      gcongr
    have hc_le : c ≤ (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    calc
      x⁻¹ = c⁻¹ * (x⁻¹ * c) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2))) := by
            gcongr
  have hinterval : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int
  have hnot := intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)
  have hzero_mem : (0 : ℝ) ∈ uIcc 0 1 := by simp
  rcases hnot.mp hinterval with h01 | hmem
  · norm_num at h01
  · exact hmem hzero_mem

/-- Identification of the independent Rohatgi integral of two Student's t densities with
`indepStudentTProductPDFReal nX nY`. -/
theorem rohatgiIndepPDF_studentTPDFReal {nX nY : ℝ} (hnX : 0 < nX) (hnY : 0 < nY) (z : ℝ) :
    rohatgiIndepPDF (studentTPDFReal nX) (studentTPDFReal nY) z =
      indepStudentTProductPDFReal nX nY z := by
  by_cases hz : z = 0
  · subst hz
    have hnot_rhs : ¬ IntegrableOn (fun x : ℝ ↦
        x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2)) *
          (1 + (0 : ℝ) ^ 2 / (x ^ 2 * nY)) ^ (-((nY + 1) / 2))) (Ioi (0 : ℝ)) volume := by
      simpa using not_integrableOn_inv_t_Ioi hnX
    have hnot_lhs : ¬ Integrable (fun x : ℝ ↦
        |x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (0 / x)) volume := by
      intro hint
      have hIoi := hint.integrableOn (s := Ioi (0 : ℝ))
      let cX := Real.Gamma ((nX + 1) / 2) / (√(nX * π) * Real.Gamma (nX / 2))
      let k := cX * studentTPDFReal nY 0
      have hcX_pos : 0 < cX := studentT_const_pos hnX
      have hk_pos : 0 < k := mul_pos hcX_pos (studentTPDFReal_pos hnY 0)
      have hscaled : IntegrableOn (fun x : ℝ ↦
          k⁻¹ * (|x|⁻¹ * studentTPDFReal nX x * studentTPDFReal nY (0 / x)))
          (Ioi (0 : ℝ)) volume := hIoi.const_mul k⁻¹
      have hcongr : IntegrableOn (fun x : ℝ ↦
          x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2))) (Ioi (0 : ℝ)) volume := by
        refine hscaled.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
        simp only [zero_div, abs_of_pos hx, studentTPDFReal_of_pos hnX x]
        have hmul : k⁻¹ * (x⁻¹ * (cX * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2))) *
            studentTPDFReal nY 0) =
            (k⁻¹ * k) * (x⁻¹ * (1 + x ^ 2 / nX) ^ (-((nX + 1) / 2))) := by
          simp only [k]; ring
        rw [hmul, inv_mul_cancel₀ hk_pos.ne', one_mul]
      exact not_integrableOn_inv_t_Ioi hnX hcongr
    rw [rohatgiIndepPDF_def, indepStudentTProductPDFReal_def, integral_undef hnot_lhs,
      integral_undef hnot_rhs, mul_zero]
  · have hint := integrable_rohatgi_studentT_of_ne_zero hnX hnY hz
    rw [rohatgiIndepPDF_eq_two_mul_Ioi_of_even (studentTPDFReal_neg nX) (studentTPDFReal_neg nY)
      hint, indepStudentTProductPDFReal_def]
    let cX := Real.Gamma ((nX + 1) / 2) / (√(nX * π) * Real.Gamma (nX / 2))
    let cY := Real.Gamma ((nY + 1) / 2) / (√(nY * π) * Real.Gamma (nY / 2))
    have hconst : 2 * (cX * cY) =
        (2 * Real.Gamma ((nX + 1) / 2) * Real.Gamma ((nY + 1) / 2)) /
          (√(nX * nY) * π * Real.Gamma (nX / 2) * Real.Gamma (nY / 2)) := by
      have hsqrt : √(nX * π) * √(nY * π) = √(nX * nY) * π := by
        rw [← Real.sqrt_mul (by positivity),
          show nX * π * (nY * π) = (nX * nY) * (π * π) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul_self Real.pi_pos.le]
      calc
        2 * (cX * cY) =
            (2 * Real.Gamma ((nX + 1) / 2) * Real.Gamma ((nY + 1) / 2)) /
              ((√(nX * π) * √(nY * π)) * Real.Gamma (nX / 2) * Real.Gamma (nY / 2)) := by
          simp only [cX, cY]
          ring
        _ = (2 * Real.Gamma ((nX + 1) / 2) * Real.Gamma ((nY + 1) / 2)) /
              (√(nX * nY) * π * Real.Gamma (nX / 2) * Real.Gamma (nY / 2)) := by
          rw [hsqrt]
    rw [← hconst, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [studentTPDFReal_of_pos hnX x, studentTPDFReal_of_pos hnY (z / x), div_pow, div_div]
    simp only [cX, cY]
    ring

/-- Nonnegativity of `indepStudentTProductPDFReal` for `0 < nX` and `0 < nY`. -/
theorem indepStudentTProductPDFReal_nonneg {nX nY : ℝ} (hnX : 0 < nX) (hnY : 0 < nY) (z : ℝ) :
    0 ≤ indepStudentTProductPDFReal nX nY z := by
  rw [← rohatgiIndepPDF_studentTPDFReal hnX hnY]
  exact rohatgiIndepPDF_nonneg (studentTPDFReal_nonneg nX) (studentTPDFReal_nonneg nY) z

private lemma studentTMeasure_eq_withDensity_ofReal (n : ℝ) :
    studentTMeasure n = volume.withDensity (fun x ↦ ENNReal.ofReal (studentTPDFReal n x)) := by
  rw [studentTMeasure_def]
  congr 1
  ext x
  exact studentTPDF_eq_ofReal n x

private lemma hasBivariatePDF_indepStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {nX nY : ℝ} (hnX : 0 < nX) (hXY : IndepFun X Y P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (studentTMeasure nX) P) (hY : HasLaw Y (studentTMeasure nY) P) :
    HasBivariatePDF X Y P (fun x y ↦ studentTPDFReal nX x * studentTPDFReal nY y) := by
  have _ : IsProbabilityMeasure (studentTMeasure nX) := isProbabilityMeasure_studentTMeasure hnX
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX' : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (studentTPDFReal nX x)) P := by
    rwa [studentTMeasure_eq_withDensity_ofReal] at hX
  have hY' : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (studentTPDFReal nY y)) P := by
    rwa [studentTMeasure_eq_withDensity_ofReal] at hY
  exact hasBivariatePDF_of_indepFun hXY hXm hYm (measurable_studentTPDFReal nX)
    (measurable_studentTPDFReal nY) (studentTPDFReal_nonneg nX) (studentTPDFReal_nonneg nY) hX' hY'

/-- Law of the product `X * Y` of two independent Student's t random variables. -/
theorem map_mul_eq_withDensity_indepStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {nX nY : ℝ} (hnX : 0 < nX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (studentTMeasure nX) P) (hY : HasLaw Y (studentTMeasure nY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (indepStudentTProductPDFReal nX nY z)) := by
  have _ : IsProbabilityMeasure (studentTMeasure nX) := isProbabilityMeasure_studentTMeasure hnX
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hb := hasBivariatePDF_indepStudentT hnX hXY hXm hYm hX hY
  simpa only [← rohatgiIndepPDF_eq_rohatgiProductPDF, rohatgiIndepPDF_studentTPDFReal hnX hnY] using
    HasBivariatePDF.map_mul_eq_withDensity hb

/-- Existence of a Lebesgue density for the product `X * Y` of independent Student's t variables. -/
theorem hasPDF_mul_indepStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {nX nY : ℝ} (hnX : 0 < nX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (studentTMeasure nX) P) (hY : HasLaw Y (studentTMeasure nY) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume := by
  have hb := hasBivariatePDF_indepStudentT hnX hXY hXm hYm hX hY
  have hmeas : Measurable (indepStudentTProductPDFReal nX nY) := by
    have hfun : indepStudentTProductPDFReal nX nY =
        rohatgiProductPDF (fun x y ↦ studentTPDFReal nX x * studentTPDFReal nY y) := by
      ext z
      rw [← rohatgiIndepPDF_eq_rohatgiProductPDF, rohatgiIndepPDF_studentTPDFReal hnX hnY z]
    rw [hfun]
    exact HasBivariatePDF.measurable_rohatgiProductPDF hb
  exact hasPDF_of_hasLaw_withDensity hmeas.ennreal_ofReal.aemeasurable
    ⟨(hXm.mul hYm).aemeasurable,
      map_mul_eq_withDensity_indepStudentT hnX hnY hXY hXm hYm hX hY⟩

/-- Almost-everywhere identification of `pdf (X * Y) P` with `indepStudentTProductPDFReal nX nY`.
-/
theorem pdf_mul_indepStudentT_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {nX nY : ℝ} (hnX : 0 < nX) (hnY : 0 < nY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (studentTMeasure nX) P) (hY : HasLaw Y (studentTMeasure nY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (indepStudentTProductPDFReal nX nY z) := by
  have _ : IsProbabilityMeasure (studentTMeasure nX) := isProbabilityMeasure_studentTMeasure hnX
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hb := hasBivariatePDF_indepStudentT hnX hXY hXm hYm hX hY
  simpa only [← rohatgiIndepPDF_eq_rohatgiProductPDF, rohatgiIndepPDF_studentTPDFReal hnX hnY] using
    HasBivariatePDF.pdf_mul_ae_eq hb

/-- The independent Student's t product density is an even function of `z`. -/
theorem indepStudentTProductPDFReal_neg (nX nY z : ℝ) :
    indepStudentTProductPDFReal nX nY (-z) = indepStudentTProductPDFReal nX nY z := by
  simp only [indepStudentTProductPDFReal_def, neg_sq]

end IndependentProduct

/-! ### 5. Moments, Monotonicity, and Asymptotic Variance Limits -/

section MomentsAndLimits

/-- Expectation of the product of two independent Student's t random variables with `nX, nY > 1`.
-/
theorem integral_mul_indepStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {nX nY : ℝ} (hnX : 1 < nX) (hnY : 1 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (studentTMeasure nX) P) (hY : HasLaw Y (studentTMeasure nY) P) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  have hX_int : Integrable X P := by
    have h1 : Integrable id (P.map X) := by
      rw [hX.map_eq]
      exact (integrable_id_studentTMeasure_iff (by linarith)).mpr hnX
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).mp h1
  have hY_int : Integrable Y P := by
    have h1 : Integrable id (P.map Y) := by
      rw [hY.map_eq]
      exact (integrable_id_studentTMeasure_iff (by linarith)).mpr hnY
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hY.aemeasurable).mp h1
  have hEX : ∫ ω, X ω ∂P = 0 := by
    have hc := hX.integral_comp (f := id) measurable_id.aestronglyMeasurable
    simpa [integral_id_studentTMeasure] using hc
  rw [IndepFun.integral_mul_eq hXY hX_int hY_int, hEX, zero_mul]

/-- The variance of the product of two independent Student's t variables with `nX, nY > 2` equals
the product of their individual variances. -/
theorem variance_mul_indepStudentT_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {nX nY : ℝ} (hnX : 2 < nX) (hnY : 2 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (studentTMeasure nX) P) (hY : HasLaw Y (studentTMeasure nY) P) :
    Var[fun ω ↦ X ω * Y ω; P] = Var[X; P] * Var[Y; P] := by
  have _ : IsProbabilityMeasure (studentTMeasure nX) :=
    isProbabilityMeasure_studentTMeasure (by linarith)
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_lp : MemLp X 2 P := by
    have h1 : MemLp id 2 (P.map X) := by
      rw [hX.map_eq]
      simpa using (memLp_id_natCast_studentTMeasure_iff (by linarith) 2).mpr (by simpa using hnX)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).mp h1
  have hY_lp : MemLp Y 2 P := by
    have h1 : MemLp id 2 (P.map Y) := by
      rw [hY.map_eq]
      simpa using (memLp_id_natCast_studentTMeasure_iff (by linarith) 2).mpr (by simpa using hnY)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hY.aemeasurable).mp h1
  have hEX : ∫ ω, X ω ∂P = 0 := by
    have hc := hX.integral_comp (f := id) measurable_id.aestronglyMeasurable
    simpa [integral_id_studentTMeasure] using hc
  have hEY : ∫ ω, Y ω ∂P = 0 := by
    have hc := hY.integral_comp (f := id) measurable_id.aestronglyMeasurable
    simpa [integral_id_studentTMeasure] using hc
  rw [IndepFun.variance_mul_eq_add hXY hX_lp hY_lp, hEX, hEY]
  ring

/-- Variance of the product of two independent Student's t random variables with `nX, nY > 2`. -/
theorem variance_mul_indepStudentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {nX nY : ℝ} (hnX : 2 < nX) (hnY : 2 < nY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (studentTMeasure nX) P) (hY : HasLaw Y (studentTMeasure nY) P) :
    Var[fun ω ↦ X ω * Y ω; P] = (nX * nY) / ((nX - 2) * (nY - 2)) := by
  rw [variance_mul_indepStudentT_eq_mul hnX hnY hXY hX hY,
    hX.variance_eq, hY.variance_eq,
    variance_id_studentTMeasure hnX, variance_id_studentTMeasure hnY, div_mul_div_comm]

private lemma tendsto_div_sub_two : Tendsto (fun n : ℝ ↦ n / (n - 2)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℝ ↦ 1 + 2 / (n - 2)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with n hn
  have hne : n - 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- As `nY → ∞`, the product variance tends to the variance `nX / (nX - 2)` of `X`. -/
theorem tendsto_indepStudentTProduct_variance_right (nX : ℝ) :
    Tendsto (fun nY : ℝ ↦ (nX * nY) / ((nX - 2) * (nY - 2))) atTop (𝓝 (nX / (nX - 2))) := by
  have hrew : (fun nY : ℝ ↦ (nX * nY) / ((nX - 2) * (nY - 2))) =
      fun nY ↦ (nX / (nX - 2)) * (nY / (nY - 2)) := by
    ext nY; rw [div_mul_div_comm]
  rw [hrew]
  simpa only [mul_one] using tendsto_const_nhds.mul tendsto_div_sub_two

/-- As `nX → ∞`, the product variance tends to the variance `nY / (nY - 2)` of `Y`. -/
theorem tendsto_indepStudentTProduct_variance_left (nY : ℝ) :
    Tendsto (fun nX : ℝ ↦ (nX * nY) / ((nX - 2) * (nY - 2))) atTop (𝓝 (nY / (nY - 2))) := by
  have hrew : (fun nX : ℝ ↦ (nX * nY) / ((nX - 2) * (nY - 2))) =
      fun nX ↦ (nX / (nX - 2)) * (nY / (nY - 2)) := by
    ext nX; rw [div_mul_div_comm]
  rw [hrew]
  simpa only [one_mul] using tendsto_div_sub_two.mul tendsto_const_nhds

/-- As both `nX, nY → ∞`, the product variance tends to `1`. -/
theorem tendsto_indepStudentTProduct_variance_prod :
    Tendsto (fun p : ℝ × ℝ ↦ (p.1 * p.2) / ((p.1 - 2) * (p.2 - 2))) (atTop ×ˢ atTop) (𝓝 1) := by
  have hrew : (fun p : ℝ × ℝ ↦ (p.1 * p.2) / ((p.1 - 2) * (p.2 - 2))) =
      fun p ↦ (p.1 / (p.1 - 2)) * (p.2 / (p.2 - 2)) := by
    ext p; rw [div_mul_div_comm]
  rw [hrew]
  simpa only [mul_one, Function.comp_def] using
    (tendsto_div_sub_two.comp tendsto_fst).mul (tendsto_div_sub_two.comp tendsto_snd)

/-- For `n > 2`, the univariate Student's t variance `n ↦ n / (n - 2)` is strictly decreasing. -/
theorem strictAntiOn_studentT_variance : StrictAntiOn (fun n : ℝ ↦ n / (n - 2)) (Ioi (2 : ℝ)) := by
  intro a ha b hb hab
  have ha2 : 0 < a - 2 := sub_pos.mpr ha
  have hb2 : 0 < b - 2 := sub_pos.mpr hb
  rw [div_lt_div_iff₀ hb2 ha2]
  nlinarith

/-- For fixed `nY > 2`, the independent Student's t product variance is strictly decreasing in
`nX ∈ (2, ∞)`. -/
theorem strictAntiOn_indepStudentTProduct_variance_left {nY : ℝ} (hnY : 2 < nY) :
    StrictAntiOn (fun nX : ℝ ↦ (nX * nY) / ((nX - 2) * (nY - 2))) (Ioi (2 : ℝ)) := by
  intro a ha b hb hab
  have hpos : 0 < nY / (nY - 2) := div_pos (by linarith) (by linarith)
  simpa only [div_mul_div_comm] using
    mul_lt_mul_of_pos_right (strictAntiOn_studentT_variance ha hb hab) hpos

/-- For fixed `nX > 2`, the independent Student's t product variance is strictly decreasing in
`nY ∈ (2, ∞)`. -/
theorem strictAntiOn_indepStudentTProduct_variance_right {nX : ℝ} (hnX : 2 < nX) :
    StrictAntiOn (fun nY : ℝ ↦ (nX * nY) / ((nX - 2) * (nY - 2))) (Ioi (2 : ℝ)) := by
  intro a ha b hb hab
  have hpos : 0 < nX / (nX - 2) := div_pos (by linarith) (by linarith)
  simpa only [div_mul_div_comm] using
    mul_lt_mul_of_pos_left (strictAntiOn_studentT_variance ha hb hab) hpos

/-- For all `nX, nY > 2`, the independent Student's t product variance strictly exceeds `1`. -/
theorem one_lt_indepStudentTProduct_variance {nX nY : ℝ} (hnX : 2 < nX) (hnY : 2 < nY) :
    1 < (nX * nY) / ((nX - 2) * (nY - 2)) := by
  have hden : 0 < (nX - 2) * (nY - 2) := mul_pos (by linarith) (by linarith)
  rw [one_lt_div hden]
  nlinarith

end MomentsAndLimits

end Papers.arxiv_2111_13487

end
