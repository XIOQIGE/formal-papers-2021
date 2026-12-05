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

public import PaperLib.Probability.Distributions.MultivariatePareto
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2111_13487.GeneralProduct

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Products of Dependent and Independent Pareto Random Variables

This module formalizes Section 3.2 and the conditional Pareto factorization in Section 5 of
Adamska–Bielak–Janczura–Wyłomańska (`arXiv:2111.13487`): the Mardia bivariate Pareto Type I
distribution, its marginals, joint survival function, conditional density and CDF factorization,
exact covariance and correlation (with a disproof of the printed covariance denominator typo),
the dependent product density integral, Lemma 1 for the product of independent Pareto random
variables (with a disproof and repair of the missing exponent in the equal-shape formula), and
the mean and variance of the independent Pareto product. All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_13487.mardiaParetoPDFReal`,
  `Papers.arxiv_2111_13487.mardiaParetoMeasure`,
  `Papers.arxiv_2111_13487.isProbabilityMeasure_mardiaParetoMeasure`,
  `Papers.arxiv_2111_13487.mardiaParetoMeasure_eq_withDensity`,
  `Papers.arxiv_2111_13487.hasBivariatePDF_of_hasLaw_mardiaPareto`,
  `Papers.arxiv_2111_13487.map_fst_mardiaParetoMeasure`,
  `Papers.arxiv_2111_13487.map_snd_mardiaParetoMeasure`,
  `Papers.arxiv_2111_13487.measureReal_Ici_mardiaParetoMeasure`:
  Mardia bivariate Pareto Type I density, law, marginals, and joint survival function.
* `Papers.arxiv_2111_13487.mardiaParetoCondPDFReal`,
  `Papers.arxiv_2111_13487.mardiaParetoCondCDF`,
  `Papers.arxiv_2111_13487.mardiaParetoPDFReal_div_paretoPDFReal`,
  `Papers.arxiv_2111_13487.setIntegral_Ioi_mardiaParetoCondPDFReal_eq_one`,
  `Papers.arxiv_2111_13487.intervalIntegral_mardiaParetoCondPDFReal`,
  `Papers.arxiv_2111_13487.jointCDF_mardiaParetoMeasure_eq_integral`:
  conditional Pareto Type II density, conditional CDF, and joint CDF integral factorization.
* `Papers.arxiv_2111_13487.covariance_mardiaPareto`,
  `Papers.arxiv_2111_13487.correlation_mardiaPareto`,
  `Papers.arxiv_2111_13487.erratum_mardiaPareto_covariance_printed_ne`,
  `Papers.arxiv_2111_13487.erratum_mardiaPareto_covariance_printed_false`:
  Mardia covariance, correlation `1 / a`, and Note #1 disproof.
* `Papers.arxiv_2111_13487.mardiaParetoProductPDFReal`,
  `Papers.arxiv_2111_13487.rohatgiProductPDF_mardiaPareto_eq`,
  `Papers.arxiv_2111_13487.map_mul_eq_withDensity_mardiaPareto`,
  `Papers.arxiv_2111_13487.hasPDF_mul_mardiaPareto`,
  `Papers.arxiv_2111_13487.pdf_mul_mardiaPareto_ae_eq`:
  dependent Mardia Pareto product density.
* `Papers.arxiv_2111_13487.indepParetoProductPDFReal`,
  `Papers.arxiv_2111_13487.rohatgiIndepPDF_pareto_eq`,
  `Papers.arxiv_2111_13487.lemma1_indepPareto_map_mul_eq_withDensity`,
  `Papers.arxiv_2111_13487.lemma1_indepPareto_hasPDF`,
  `Papers.arxiv_2111_13487.lemma1_indepPareto_pdf_ae_eq`,
  `Papers.arxiv_2111_13487.printedEqualParetoProductPDFReal`,
  `Papers.arxiv_2111_13487.erratum_lemma1_equal_shape_printed_general`,
  `Papers.arxiv_2111_13487.erratum_lemma1_equal_shape_printed_false`:
  Lemma 1 for independent Pareto products and Note #2 disproof and repair.
* `Papers.arxiv_2111_13487.integral_mul_indepPareto`,
  `Papers.arxiv_2111_13487.variance_mul_indepPareto`:
  expectation and variance of independent Pareto products.

## Source correspondence

* `main.tex` (`arXiv:2111.13487`), Section 3.2 & Section 5:
  - Eqs. (20) and (21): Mardia joint density and Pareto Type I marginals.
  - Covariance and correlation display (Section 3.2, Eq. (22)): `covariance_mardiaPareto`,
    `correlation_mardiaPareto`, and Note #1 (`erratum_mardiaPareto_covariance_printed_false`).
  - Eq. (23): `mardiaParetoProductPDFReal` and `map_mul_eq_withDensity_mardiaPareto`.
  - Lemma 1 (Eqs. (24)–(25)) and equal-shape case: `indepParetoProductPDFReal`,
    `lemma1_indepPareto_map_mul_eq_withDensity`, and Note #2
    (`erratum_lemma1_equal_shape_printed_false`).
  - Independent product moments (Eqs. (26)–(27)): `integral_mul_indepPareto`,
    `variance_mul_indepPareto`.
  - Section 5 conditional simulation factorization: `mardiaParetoCondPDFReal`,
    `mardiaParetoCondCDF`, `jointCDF_mardiaParetoMeasure_eq_integral`.

## Formalization notes

* Erratum #1: the printed covariance denominator `(a - 1)^2 (a - 2)^2` has a spurious square on
  `(a - 2)`; the true covariance is `θX * θY / ((a - 1)^2 * (a - 2))`.
* Erratum #2: in Lemma 1 when `aX = aY = a`, the printed factor `θX * θY` omits the exponent `a`;
  the true density carries `(θX * θY) ^ a` and otherwise integrates to `(θX * θY) ^ (1 - a) ≠ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2111_13487

/-! ### 1. Mardia Bivariate Pareto Type I Distribution -/

section MardiaPareto

/-- Joint probability density function of the Mardia bivariate Pareto Type I distribution with
shape `a > 0` and scale thresholds `θX, θY > 0`. -/
def mardiaParetoPDFReal (a θX θY x y : ℝ) : ℝ :=
  if θX < x ∧ θY < y then
    a * (a + 1) * (θX * θY) ^ (a + 1) / (x * θY + y * θX - θX * θY) ^ (a + 2)
  else 0

/-- Definitional unfolding of `mardiaParetoPDFReal`. -/
theorem mardiaParetoPDFReal_def (a θX θY x y : ℝ) :
    mardiaParetoPDFReal a θX θY x y =
      if θX < x ∧ θY < y then
        a * (a + 1) * (θX * θY) ^ (a + 1) / (x * θY + y * θX - θX * θY) ^ (a + 2)
      else 0 := by rfl

/-- Evaluation of `mardiaParetoPDFReal` on the open quadrant `(θX, ∞) × (θY, ∞)`. -/
theorem mardiaParetoPDFReal_of_lt {a θX θY x y : ℝ} (hx : θX < x) (hy : θY < y) :
    mardiaParetoPDFReal a θX θY x y =
      a * (a + 1) * (θX * θY) ^ (a + 1) / (x * θY + y * θX - θX * θY) ^ (a + 2) := by
  rw [mardiaParetoPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h]

/-- Vanishing of `mardiaParetoPDFReal` outside `(θX, ∞) × (θY, ∞)`. -/
theorem mardiaParetoPDFReal_of_not_lt {a θX θY x y : ℝ} (h : ¬ (θX < x ∧ θY < y)) :
    mardiaParetoPDFReal a θX θY x y = 0 := by
  rw [mardiaParetoPDFReal_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma mardia_denom_pos {θX θY x y : ℝ} (hθX : 0 < θX) (hθY : 0 < θY)
    (hx : θX < x) (hy : θY < y) :
    0 < x * θY + y * θX - θX * θY := by
  have h1 : 0 < (x - θX) * θY := mul_pos (sub_pos.mpr hx) hθY
  have h2 : 0 < y * θX := mul_pos (hθY.trans hy) hθX
  linarith

private lemma inv_vec_pos {θX θY : ℝ} (hθX : 0 < θX) (hθY : 0 < θY) :
    ∀ i : Fin 2, 0 < (![θX⁻¹, θY⁻¹] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i
  · exact inv_pos.mpr hθX
  · exact inv_pos.mpr hθY

/-- Nonnegativity of `mardiaParetoPDFReal` for positive parameters `a, θX, θY`. -/
theorem mardiaParetoPDFReal_nonneg {a θX θY : ℝ} (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (x y : ℝ) : 0 ≤ mardiaParetoPDFReal a θX θY x y := by
  rw [mardiaParetoPDFReal_def]
  split_ifs with h
  · have hden : 0 < x * θY + y * θX - θX * θY := mardia_denom_pos hθX hθY h.1 h.2
    positivity
  · exact le_rfl

/-- Joint Borel measurability of `mardiaParetoPDFReal`. -/
theorem measurable_uncurry_mardiaParetoPDFReal (a θX θY : ℝ) :
    Measurable (Function.uncurry (mardiaParetoPDFReal a θX θY)) := by
  have hset : MeasurableSet {p : ℝ × ℝ | θX < p.1 ∧ θY < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hden : Measurable (fun p : ℝ × ℝ ↦ (p.1 * θY + p.2 * θX - θX * θY) ^ (a + 2)) :=
    (((measurable_fst.mul measurable_const).add (measurable_snd.mul measurable_const)).sub
      measurable_const).pow_const (a + 2)
  have heq : Function.uncurry (mardiaParetoPDFReal a θX θY) =
      fun p : ℝ × ℝ ↦ if p ∈ {q : ℝ × ℝ | θX < q.1 ∧ θY < q.2} then
        a * (a + 1) * (θX * θY) ^ (a + 1) / (p.1 * θY + p.2 * θX - θX * θY) ^ (a + 2)
      else 0 := funext fun p ↦ mardiaParetoPDFReal_def a θX θY p.1 p.2
  rw [heq]
  exact Measurable.ite hset (measurable_const.div hden) measurable_const

/-- Exact identification between the shifted bivariate Pareto Type II density
`multivariateParetoPDFReal a ![θX⁻¹, θY⁻¹] ![x - θX, y - θY]` and `mardiaParetoPDFReal`. -/
theorem multivariateParetoPDFReal_shift_eq_mardiaParetoPDFReal {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (x y : ℝ) :
    multivariateParetoPDFReal a ![θX⁻¹, θY⁻¹] ![x - θX, y - θY] =
      mardiaParetoPDFReal a θX θY x y := by
  have hh : ∀ i : Fin 2, 0 < (![θX⁻¹, θY⁻¹] : Fin 2 → ℝ) i := inv_vec_pos hθX hθY
  by_cases hxy : θX < x ∧ θY < y
  · have hz : ∀ i : Fin 2, 0 < (![x - θX, y - θY] : Fin 2 → ℝ) i := by
      intro i; fin_cases i
      · exact sub_pos.mpr hxy.1
      · exact sub_pos.mpr hxy.2
    rw [multivariateParetoPDFReal_of_pos ha hh hz, mardiaParetoPDFReal_of_lt hxy.1 hxy.2]
    have hden : 0 < x * θY + y * θX - θX * θY := mardia_denom_pos hθX hθY hxy.1 hxy.2
    have hprod_pos : 0 < θX * θY := mul_pos hθX hθY
    have hsum : 1 + ∑ i : Fin 2, (![θX⁻¹, θY⁻¹] : Fin 2 → ℝ) i *
        (![x - θX, y - θY] : Fin 2 → ℝ) i =
        (x * θY + y * θX - θX * θY) / (θX * θY) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hθX.ne', hθY.ne']
      ring
    have hprod_h : (∏ i : Fin 2, (![θX⁻¹, θY⁻¹] : Fin 2 → ℝ) i) = (θX * θY)⁻¹ := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_inv]
    rw [risingFactorialReal_two, hprod_h, hsum, Nat.cast_ofNat,
      Real.div_rpow hden.le hprod_pos.le, Real.rpow_neg hden.le, Real.rpow_neg hprod_pos.le]
    have hpow : (θX * θY)⁻¹ * (θX * θY) ^ (a + 2) = (θX * θY) ^ (a + 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hprod_pos]
      congr 1; ring
    rw [div_inv_eq_mul, inv_mul_eq_div]
    calc
      a * (a + 1) * (θX * θY)⁻¹ * ((θX * θY) ^ (a + 2) / (x * θY + y * θX - θX * θY) ^ (a + 2))
          = a * (a + 1) * ((θX * θY)⁻¹ * (θX * θY) ^ (a + 2)) /
              (x * θY + y * θX - θX * θY) ^ (a + 2) := by ring
      _ = a * (a + 1) * (θX * θY) ^ (a + 1) / (x * θY + y * θX - θX * θY) ^ (a + 2) := by
            rw [hpow]
  · have hnot : ¬ ∀ i : Fin 2, 0 < (![x - θX, y - θY] : Fin 2 → ℝ) i := fun hall ↦
      hxy ⟨sub_pos.mp (hall 0), sub_pos.mp (hall 1)⟩
    rw [multivariateParetoPDFReal_of_not_forall_pos hnot, mardiaParetoPDFReal_of_not_lt hxy]

/-- Mardia bivariate Pareto Type I probability law on `ℝ × ℝ`, defined as the coordinate shift of
the bivariate Pareto Type II distribution `multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]`. -/
def mardiaParetoMeasure (a θX θY : ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]).map
    (fun u ↦ (u 0 + θX, u 1 + θY))

/-- Definitional unfolding of `mardiaParetoMeasure`. -/
theorem mardiaParetoMeasure_def (a θX θY : ℝ) :
    mardiaParetoMeasure a θX θY =
      (ProbabilityTheory.multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]).map
        (fun u ↦ (u 0 + θX, u 1 + θY)) := by rfl

private lemma measurable_shift_pair (θX θY : ℝ) :
    Measurable (fun u : Fin 2 → ℝ ↦ (u 0 + θX, u 1 + θY)) :=
  ((measurable_pi_apply (0 : Fin 2)).add measurable_const).prodMk
    ((measurable_pi_apply (1 : Fin 2)).add measurable_const)

/-- `mardiaParetoMeasure a θX θY` is a probability measure for `a, θX, θY > 0`. -/
theorem isProbabilityMeasure_mardiaParetoMeasure {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    IsProbabilityMeasure (mardiaParetoMeasure a θX θY) := by
  have _ : IsProbabilityMeasure (multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]) :=
    isProbabilityMeasure_multivariateParetoMeasure ha (inv_vec_pos hθX hθY)
  rw [mardiaParetoMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_shift_pair θX θY).aemeasurable).mpr
    inferInstance

/-- Gamma–exponential scale-mixture representation of `mardiaParetoMeasure a θX θY`:
`X = θX + θX * E₀ / G`, `Y = θY + θY * E₁ / G` with independent `E₀, E₁ ~ Exp(1)` and
`G ~ Gamma(a, 1)`. -/
theorem mardiaParetoMeasure_eq_map_div_gammaMeasure {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    mardiaParetoMeasure a θX θY =
      ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod (gammaMeasure a 1)).map
        (fun p ↦ (p.1 0 / (θX⁻¹ * p.2) + θX, p.1 1 / (θY⁻¹ * p.2) + θY)) := by
  rw [mardiaParetoMeasure_def,
    ← map_div_gammaMeasure_multivariateParetoMeasure ha (inv_vec_pos hθX hθY)]
  have hmeas_div : Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ fun i : Fin 2 ↦
      p.1 i / ((![θX⁻¹, θY⁻¹] : Fin 2 → ℝ) i * p.2)) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).div (measurable_const.mul measurable_snd)
  rw [Measure.map_map (measurable_shift_pair θX θY) hmeas_div]
  rfl

/-- Lebesgue density characterization of `mardiaParetoMeasure a θX θY`. -/
theorem mardiaParetoMeasure_eq_withDensity {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    mardiaParetoMeasure a θX θY =
      volume.withDensity
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (mardiaParetoPDFReal a θX θY p.1 p.2)) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow.trans (MeasurableEquiv.addRight (θX, θY))
  have he_apply : (fun u : Fin 2 → ℝ ↦ (u 0 + θX, u 1 + θY)) = e := rfl
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = ![p.1 - θX, p.2 - θY] := by
    intro p; ext i; fin_cases i <;> simp [e, MeasurableEquiv.finTwoArrow, sub_eq_add_neg]
  have hvol : (volume : Measure (Fin 2 → ℝ)).map e = volume := by
    have h1 : (volume : Measure (Fin 2 → ℝ)).map MeasurableEquiv.finTwoArrow = volume :=
      (volume_preserving_finTwoArrow ℝ).map_eq
    have h2 : (volume : Measure (ℝ × ℝ)).map (MeasurableEquiv.addRight (θX, θY)) = volume := by
      rw [Measure.volume_eq_prod]
      exact ((measurePreserving_add_right (volume : Measure ℝ) θX).prod
        (measurePreserving_add_right (volume : Measure ℝ) θY)).map_eq
    change (volume : Measure (Fin 2 → ℝ)).map
      (MeasurableEquiv.addRight (θX, θY) ∘ MeasurableEquiv.finTwoArrow) = volume
    rw [← Measure.map_map (MeasurableEquiv.addRight (θX, θY)).measurable
      MeasurableEquiv.finTwoArrow.measurable, h1, h2]
  rw [mardiaParetoMeasure_def, multivariateParetoMeasure_eq_withDensity, he_apply,
    MeasurableEquiv.map_withDensity, hvol]
  refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [he_symm p, multivariateParetoPDF_def,
    multivariateParetoPDFReal_shift_eq_mardiaParetoPDFReal ha hθX hθY]

/-- The canonical coordinate projections on `mardiaParetoMeasure a θX θY` satisfy `HasBivariatePDF`.
-/
theorem hasBivariatePDF_mardiaParetoMeasure {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    HasBivariatePDF Prod.fst Prod.snd (mardiaParetoMeasure a θX θY)
      (mardiaParetoPDFReal a θX θY) := by
  refine ⟨measurable_fst, measurable_snd, measurable_uncurry_mardiaParetoPDFReal a θX θY,
    mardiaParetoPDFReal_nonneg ha hθX hθY, ?_⟩
  rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id,
    mardiaParetoMeasure_eq_withDensity ha hθX hθY]

/-- Any measurable random vector `(X, Y)` with law `mardiaParetoMeasure a θX θY` satisfies
`HasBivariatePDF X Y P (mardiaParetoPDFReal a θX θY)`. -/
theorem hasBivariatePDF_of_hasLaw_mardiaPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a θX θY : ℝ} (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    HasBivariatePDF X Y P (mardiaParetoPDFReal a θX θY) := by
  refine ⟨hXm, hYm, measurable_uncurry_mardiaParetoPDFReal a θX θY,
    mardiaParetoPDFReal_nonneg ha hθX hθY, ?_⟩
  rw [hXY.map_eq, mardiaParetoMeasure_eq_withDensity ha hθX hθY]

private lemma map_add_paretoTypeIIMeasure_eq_paretoMeasure {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    (paretoTypeIIMeasure a θ⁻¹).map (fun t ↦ t + θ) = paretoMeasure θ a := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight θ
  have he_vol : (volume : Measure ℝ).map e = volume :=
    (measurePreserving_add_right (volume : Measure ℝ) θ).map_eq
  rw [paretoTypeIIMeasure_eq_withDensity, show (fun t : ℝ ↦ t + θ) = e from rfl,
    MeasurableEquiv.map_withDensity, he_vol,
    TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [volume.ae_ne θ] with x hx
  change paretoTypeIIPDF a θ⁻¹ (x - θ) = ENNReal.ofReal (paretoPDFReal θ a x)
  by_cases hgt : θ < x
  · have hpos : 0 < x - θ := sub_pos.mpr hgt
    have hxpos : 0 < x := hθ.trans hgt
    rw [paretoTypeIIPDF_of_pos ha (inv_pos.mpr hθ) hpos,
      show paretoPDFReal θ a x = a * θ ^ a * x ^ (-(a + 1)) by
        rw [paretoPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]]
    congr 1
    have h1 : 1 + θ⁻¹ * (x - θ) = x / θ := by field_simp [hθ.ne']; ring
    have hθpow : θ⁻¹ * θ ^ (a + 1) = θ ^ a := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hθ]; congr 1; ring
    rw [h1, Real.div_rpow hxpos.le hθ.le, Real.rpow_neg hxpos.le, Real.rpow_neg hθ.le,
      div_inv_eq_mul]
    calc
      a * θ⁻¹ * ((x ^ (a + 1))⁻¹ * θ ^ (a + 1))
          = a * (θ⁻¹ * θ ^ (a + 1)) * (x ^ (a + 1))⁻¹ := by ring
      _ = a * θ ^ a * (x ^ (a + 1))⁻¹ := by rw [hθpow]
  · have hlt : x < θ := lt_of_le_of_ne (not_lt.mp hgt) hx
    rw [paretoTypeIIPDF_of_nonpos (sub_nonpos.mpr hlt.le),
      show paretoPDFReal θ a x = 0 by
        rw [paretoPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)],
      ENNReal.ofReal_zero]

/-- First marginal of `mardiaParetoMeasure a θX θY` is `paretoMeasure θX a`. -/
theorem map_fst_mardiaParetoMeasure {a θX θY : ℝ} (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    (mardiaParetoMeasure a θX θY).map Prod.fst = paretoMeasure θX a := by
  rw [mardiaParetoMeasure_def, Measure.map_map measurable_fst (measurable_shift_pair θX θY)]
  have hcomp : Prod.fst ∘ (fun u : Fin 2 → ℝ ↦ (u 0 + θX, u 1 + θY)) =
      (fun t : ℝ ↦ t + θX) ∘ (fun u : Fin 2 → ℝ ↦ u 0) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const θX) (measurable_pi_apply (0 : Fin 2)),
    map_eval_multivariateParetoMeasure ha (inv_vec_pos hθX hθY) 0]
  exact map_add_paretoTypeIIMeasure_eq_paretoMeasure ha hθX

/-- Second marginal of `mardiaParetoMeasure a θX θY` is `paretoMeasure θY a`. -/
theorem map_snd_mardiaParetoMeasure {a θX θY : ℝ} (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    (mardiaParetoMeasure a θX θY).map Prod.snd = paretoMeasure θY a := by
  rw [mardiaParetoMeasure_def, Measure.map_map measurable_snd (measurable_shift_pair θX θY)]
  have hcomp : Prod.snd ∘ (fun u : Fin 2 → ℝ ↦ (u 0 + θX, u 1 + θY)) =
      (fun t : ℝ ↦ t + θY) ∘ (fun u : Fin 2 → ℝ ↦ u 1) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const θY) (measurable_pi_apply (1 : Fin 2)),
    map_eval_multivariateParetoMeasure ha (inv_vec_pos hθX hθY) 1]
  exact map_add_paretoTypeIIMeasure_eq_paretoMeasure ha hθY

/-- If `(X, Y)` has law `mardiaParetoMeasure a θX θY`, then `X` has law `paretoMeasure θX a`. -/
theorem hasLaw_fst_mardiaPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a θX θY : ℝ} (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    HasLaw X (paretoMeasure θX a) P := by
  refine ⟨measurable_fst.comp_aemeasurable hXY.aemeasurable, ?_⟩
  rw [show X = Prod.fst ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY.aemeasurable,
    hXY.map_eq, map_fst_mardiaParetoMeasure ha hθX hθY]

/-- If `(X, Y)` has law `mardiaParetoMeasure a θX θY`, then `Y` has law `paretoMeasure θY a`. -/
theorem hasLaw_snd_mardiaPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a θX θY : ℝ} (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    HasLaw Y (paretoMeasure θY a) P := by
  refine ⟨measurable_snd.comp_aemeasurable hXY.aemeasurable, ?_⟩
  rw [show Y = Prod.snd ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY.aemeasurable,
    hXY.map_eq, map_snd_mardiaParetoMeasure ha hθX hθY]

/-- Joint survival function of `mardiaParetoMeasure a θX θY` on `[θX, ∞) × [θY, ∞)`:
`P(X ≥ x, Y ≥ y) = (x / θX + y / θY - 1) ^ (-a)`. -/
theorem measureReal_Ici_mardiaParetoMeasure {a θX θY x y : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (hx : θX ≤ x) (hy : θY ≤ y) :
    (mardiaParetoMeasure a θX θY).real {p : ℝ × ℝ | x ≤ p.1 ∧ y ≤ p.2} =
      (x / θX + y / θY - 1) ^ (-a) := by
  have hs : MeasurableSet {p : ℝ × ℝ | x ≤ p.1 ∧ y ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  rw [mardiaParetoMeasure_def, measureReal_def,
    Measure.map_apply (measurable_shift_pair θX θY) hs]
  have hpre : (fun u : Fin 2 → ℝ ↦ (u 0 + θX, u 1 + θY)) ⁻¹' {p : ℝ × ℝ | x ≤ p.1 ∧ y ≤ p.2} =
      {w : Fin 2 → ℝ | ∀ i : Fin 2, (![x - θX, y - θY] : Fin 2 → ℝ) i ≤ w i} := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_le_iff_le_add]
  rw [hpre, ← measureReal_def,
    measureReal_Ici_multivariateParetoMeasure ha (inv_vec_pos hθX hθY)
      (fun i ↦ by fin_cases i <;> simp [sub_nonneg, hx, hy])]
  congr 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hθX.ne', hθY.ne']
  ring

/-! #### Conditional density and CDF factorization -/

/-- Conditional density `f_{Y|X}(y | x)` of the Mardia bivariate Pareto Type I distribution,
which is a shifted Pareto Type II density with shape `a + 1`. -/
def mardiaParetoCondPDFReal (a θX θY x y : ℝ) : ℝ :=
  if θY < y then
    (a + 1) * (x * θY / θX) ^ (a + 1) / (y + (x / θX - 1) * θY) ^ (a + 2)
  else 0

/-- Definitional unfolding of `mardiaParetoCondPDFReal`. -/
theorem mardiaParetoCondPDFReal_def (a θX θY x y : ℝ) :
    mardiaParetoCondPDFReal a θX θY x y =
      if θY < y then
        (a + 1) * (x * θY / θX) ^ (a + 1) / (y + (x / θX - 1) * θY) ^ (a + 2)
      else 0 := by rfl

/-- Identification of `mardiaParetoCondPDFReal` with a shifted Pareto Type II density. -/
theorem mardiaParetoCondPDFReal_eq_paretoTypeIIPDFReal {a θX θY x : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (hx : θX < x) (y : ℝ) :
    mardiaParetoCondPDFReal a θX θY x y =
      paretoTypeIIPDFReal (a + 1) (θX / (x * θY)) (y - θY) := by
  have hxpos : 0 < x := hθX.trans hx
  have hh : 0 < θX / (x * θY) := div_pos hθX (mul_pos hxpos hθY)
  have ha1 : 0 < a + 1 := by linarith
  by_cases hy : θY < y
  · rw [mardiaParetoCondPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h,
      paretoTypeIIPDFReal_of_pos ha1 hh (sub_pos.mpr hy)]
    have hnum_pos : 0 < x * θY / θX := div_pos (mul_pos hxpos hθY) hθX
    have hden_pos : 0 < y + (x / θX - 1) * θY := by
      have h1 : 0 < x / θX - 1 := sub_pos.mpr ((one_lt_div hθX).mpr hx)
      have h2 : 0 < y := hθY.trans hy
      positivity
    have harg : 1 + θX / (x * θY) * (y - θY) = (y + (x / θX - 1) * θY) / (x * θY / θX) := by
      field_simp [hθX.ne', hθY.ne', hxpos.ne']; ring
    rw [harg, show -(a + 1 + 1) = -(a + 2) by ring, Real.div_rpow hden_pos.le hnum_pos.le,
      Real.rpow_neg hden_pos.le, Real.rpow_neg hnum_pos.le, div_inv_eq_mul]
    have hpow : (θX / (x * θY)) * (x * θY / θX) ^ (a + 2) = (x * θY / θX) ^ (a + 1) := by
      rw [show θX / (x * θY) = (x * θY / θX) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, inv_div],
        ← Real.rpow_add hnum_pos]
      congr 1; ring
    calc
      (a + 1) * (x * θY / θX) ^ (a + 1) / (y + (x / θX - 1) * θY) ^ (a + 2)
          = (a + 1) * ((θX / (x * θY)) * (x * θY / θX) ^ (a + 2)) *
              ((y + (x / θX - 1) * θY) ^ (a + 2))⁻¹ := by rw [hpow, div_eq_mul_inv]
      _ = (a + 1) * (θX / (x * θY)) *
            (((y + (x / θX - 1) * θY) ^ (a + 2))⁻¹ * (x * θY / θX) ^ (a + 2)) := by ring
  · rw [mardiaParetoCondPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy,
      paretoTypeIIPDFReal_of_nonpos (sub_nonpos.mpr (not_lt.mp hy))]

/-- Conditional density identity `f_{X,Y}(x, y) / f_X(x) = f_{Y|X}(y | x)` for `θX < x`. -/
theorem mardiaParetoPDFReal_div_paretoPDFReal {a θX θY x : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (hx : θX < x) (y : ℝ) :
    mardiaParetoPDFReal a θX θY x y / paretoPDFReal θX a x =
      mardiaParetoCondPDFReal a θX θY x y := by
  have hxpos : 0 < x := hθX.trans hx
  have hmar : paretoPDFReal θX a x = a * θX ^ a * x ^ (-(a + 1)) := by
    rw [paretoPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
  by_cases hy : θY < y
  · rw [mardiaParetoPDFReal_of_lt hx hy, hmar, mardiaParetoCondPDFReal_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hden_pos : 0 < x * θY + y * θX - θX * θY := mardia_denom_pos hθX hθY hx hy
    have hden_eq : y + (x / θX - 1) * θY = (x * θY + y * θX - θX * θY) / θX := by
      field_simp [hθX.ne']; ring
    have hθa1 : θX ^ (a + 1) = θX ^ a * θX := Real.rpow_add_one hθX.ne' a
    have hθa2 : θX ^ (a + 2) = θX ^ (a + 1) * θX := by
      rw [← Real.rpow_add_one hθX.ne']; congr 1; ring
    rw [hden_eq, Real.div_rpow hden_pos.le hθX.le,
      Real.div_rpow (mul_pos hxpos hθY).le hθX.le,
      Real.mul_rpow hxpos.le hθY.le, Real.mul_rpow hθX.le hθY.le,
      Real.rpow_neg hxpos.le, hθa2, hθa1]
    field_simp [ha.ne', hθX.ne', (Real.rpow_pos_of_pos hθX _).ne',
      (Real.rpow_pos_of_pos hxpos _).ne', (Real.rpow_pos_of_pos hden_pos _).ne']
  · rw [mardiaParetoPDFReal_of_not_lt (fun h ↦ hy h.2), zero_div,
      mardiaParetoCondPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy]

/-- Product factorization `f_{X,Y}(x, y) = f_X(x) * f_{Y|X}(y | x)` for `θX < x`. -/
theorem mardiaParetoPDFReal_eq_mul_condPDFReal {a θX θY x : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (hx : θX < x) (y : ℝ) :
    mardiaParetoPDFReal a θX θY x y =
      paretoPDFReal θX a x * mardiaParetoCondPDFReal a θX θY x y := by
  have hfpos : 0 < paretoPDFReal θX a x := paretoPDFReal_pos hθX ha hx.le
  rw [← mardiaParetoPDFReal_div_paretoPDFReal ha hθX hθY hx y, mul_div_cancel₀ _ hfpos.ne']

/-- The conditional density `mardiaParetoCondPDFReal a θX θY x` integrates to `1` over `(θY, ∞)`.
-/
theorem setIntegral_Ioi_mardiaParetoCondPDFReal_eq_one {a θX θY x : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (hx : θX < x) :
    ∫ y in Ioi θY, mardiaParetoCondPDFReal a θX θY x y = 1 := by
  have hh : 0 < θX / (x * θY) := div_pos hθX (mul_pos (hθX.trans hx) hθY)
  have ha1 : 0 < a + 1 := by linarith
  have h1 : (∫ y in Ioi θY, mardiaParetoCondPDFReal a θX θY x y) =
      ∫ y in Ioi θY, paretoTypeIIPDFReal (a + 1) (θX / (x * θY)) (y - θY) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦
      mardiaParetoCondPDFReal_eq_paretoTypeIIPDFReal ha hθX hθY hx y
  rw [h1]
  have hcomp := (measurePreserving_add_right (volume : Measure ℝ) θY).setIntegral_preimage_emb
    (measurableEmbedding_addRight θY)
    (fun y : ℝ ↦ paretoTypeIIPDFReal (a + 1) (θX / (x * θY)) (y - θY)) (Ioi θY)
  rw [show (fun t : ℝ ↦ t + θY) ⁻¹' Ioi θY = Ioi (0 : ℝ) by ext t; simp] at hcomp
  rw [← hcomp]
  simp only [add_sub_cancel_right]
  rw [setIntegral_paretoTypeIIPDFReal_Ioi ha1 hh le_rfl,
    paretoTypeIISurvival_of_nonpos ha1 hh le_rfl]

/-- Conditional CDF `F_{Y|X}(y | x)` of the Mardia bivariate Pareto Type I distribution. -/
def mardiaParetoCondCDF (a θX θY x y : ℝ) : ℝ :=
  if θY < y then 1 - (x * θY / (y * θX + (x - θX) * θY)) ^ (a + 1) else 0

/-- Definitional unfolding of `mardiaParetoCondCDF`. -/
theorem mardiaParetoCondCDF_def (a θX θY x y : ℝ) :
    mardiaParetoCondCDF a θX θY x y =
      if θY < y then 1 - (x * θY / (y * θX + (x - θX) * θY)) ^ (a + 1) else 0 := by rfl

/-- Exact interval integral of the conditional density yielding `mardiaParetoCondCDF`. -/
theorem intervalIntegral_mardiaParetoCondPDFReal {a θX θY x y : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (hx : θX < x) (hy : θY ≤ y) :
    ∫ v in θY..y, mardiaParetoCondPDFReal a θX θY x v =
      mardiaParetoCondCDF a θX θY x y := by
  have hxpos : 0 < x := hθX.trans hx
  have hh : 0 < θX / (x * θY) := div_pos hθX (mul_pos hxpos hθY)
  have ha1 : 0 < a + 1 := by linarith
  have h1 : (∫ v in θY..y, mardiaParetoCondPDFReal a θX θY x v) =
      ∫ v in θY..y, paretoTypeIIPDFReal (a + 1) (θX / (x * θY)) (v - θY) :=
    intervalIntegral.integral_congr fun v _ ↦
      mardiaParetoCondPDFReal_eq_paretoTypeIIPDFReal ha hθX hθY hx v
  rw [h1, intervalIntegral.integral_comp_sub_right
    (fun t ↦ paretoTypeIIPDFReal (a + 1) (θX / (x * θY)) t) θY, sub_self,
    intervalIntegral_paretoTypeIIPDFReal ha1 hh le_rfl (sub_nonneg.mpr hy),
    paretoTypeIISurvival_of_nonpos ha1 hh le_rfl,
    paretoTypeIISurvival_of_nonneg ha1 hh (sub_nonneg.mpr hy), mardiaParetoCondCDF_def]
  by_cases hlt : θY < y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hnum : 0 < x * θY := mul_pos hxpos hθY
    have hden : 0 < y * θX + (x - θX) * θY := by
      rw [show y * θX + (x - θX) * θY = x * θY + y * θX - θX * θY by ring]
      exact mardia_denom_pos hθX hθY hx hlt
    have hbase : 1 + θX / (x * θY) * (y - θY) = (y * θX + (x - θX) * θY) / (x * θY) := by
      field_simp [hθX.ne', hθY.ne', hxpos.ne']; ring
    rw [hbase, Real.rpow_neg (div_nonneg hden.le hnum.le),
      ← Real.inv_rpow (div_nonneg hden.le hnum.le), inv_div]
  · have heq : y = θY := le_antisymm (not_lt.mp hlt) hy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, heq, sub_self, mul_zero, add_zero,
      Real.one_rpow, sub_self]

/-- Joint CDF integral factorization for the Mardia bivariate Pareto Type I distribution:
`F_{X,Y}(x, y) = ∫ t in θX..x, f_X(t) * F_{Y|X}(y | t)` for `θX ≤ x` and `θY ≤ y`. -/
theorem jointCDF_mardiaParetoMeasure_eq_integral {a θX θY x y : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) (hx : θX ≤ x) (hy : θY ≤ y) :
    (mardiaParetoMeasure a θX θY).real {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} =
      ∫ t in θX..x, paretoPDFReal θX a t * mardiaParetoCondCDF a θX θY t y := by
  have _ : IsProbabilityMeasure (mardiaParetoMeasure a θX θY) :=
    isProbabilityMeasure_mardiaParetoMeasure ha hθX hθY
  have hb := hasBivariatePDF_mardiaParetoMeasure ha hθX hθY
  rw [measureReal_def, hb.toReal_measure_le_and_le x y]
  have houter : (∫ u in Iic x, ∫ v in Iic y, mardiaParetoPDFReal a θX θY u v) =
      ∫ u in Ioc θX x, ∫ v in Iic y, mardiaParetoPDFReal a θX θY u v := by
    have hint_outer : IntegrableOn (fun u ↦ ∫ v in Iic y, mardiaParetoPDFReal a θX θY u v)
        (Iic x) volume := by
      have hmeas_in : AEStronglyMeasurable
          (fun u ↦ ∫ v in Iic y, mardiaParetoPDFReal a θX θY u v) volume := by
        have hm : Measurable (fun p : ℝ × ℝ ↦
            (Iic y).indicator (fun v ↦ mardiaParetoPDFReal a θX θY p.1 v) p.2) := by
          have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ y} :=
            measurableSet_le measurable_snd measurable_const
          have heq : (fun p : ℝ × ℝ ↦
              (Iic y).indicator (fun v ↦ mardiaParetoPDFReal a θX θY p.1 v) p.2) =
              fun p ↦ if p ∈ {q : ℝ × ℝ | q.2 ≤ y} then
                mardiaParetoPDFReal a θX θY p.1 p.2 else 0 := by
            ext p; by_cases hp : p.2 ≤ y <;> simp [hp]
          rw [heq]
          exact Measurable.ite hset (measurable_uncurry_mardiaParetoPDFReal a θX θY)
            measurable_const
        rw [show (fun u ↦ ∫ v in Iic y, mardiaParetoPDFReal a θX θY u v) =
            fun u ↦ ∫ v, (Iic y).indicator (fun v ↦ mardiaParetoPDFReal a θX θY u v) v from
          funext fun u ↦ (integral_indicator measurableSet_Iic).symm]
        exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      refine (hb.integrable_marginal_fst.mono' hmeas_in ?_).integrableOn
      filter_upwards [hb.ae_integrable_right] with u hu
      have hnn := mardiaParetoPDFReal_nonneg ha hθX hθY u
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Iic fun v _ ↦ hnn v)]
      exact setIntegral_le_integral hu (ae_of_all _ hnn)
    rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint_outer.mono_set (Iic_subset_Iic.mpr hx)) (hint_outer.mono_set Ioc_subset_Iic_self)]
    have hzero : ∫ u in Iic θX, ∫ v in Iic y, mardiaParetoPDFReal a θX θY u v = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        setIntegral_eq_zero_of_forall_eq_zero fun v _ ↦
          mardiaParetoPDFReal_of_not_lt fun h ↦ not_lt.mpr hu h.1
    rw [hzero, zero_add]
  rw [houter, ← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [uIoc_of_le hx] at ht
  have ht_gt : θX < t := ht.1
  have hinner : (∫ v in Iic y, mardiaParetoPDFReal a θX θY t v) =
      ∫ v in Ioc θY y, mardiaParetoPDFReal a θX θY t v := by
    have hint_t : Integrable (fun v ↦ mardiaParetoPDFReal a θX θY t v) volume := by
      have heq : (fun v ↦ mardiaParetoPDFReal a θX θY t v) =
          fun v ↦ paretoPDFReal θX a t *
            paretoTypeIIPDFReal (a + 1) (θX / (t * θY)) (v - θY) := funext fun v ↦ by
        rw [mardiaParetoPDFReal_eq_mul_condPDFReal ha hθX hθY ht_gt v,
          mardiaParetoCondPDFReal_eq_paretoTypeIIPDFReal ha hθX hθY ht_gt v]
      rw [heq]
      exact ((integrable_paretoTypeIIPDFReal (a + 1) (θX / (t * θY))).comp_sub_right θY).const_mul _
    rw [← Iic_union_Ioc_eq_Iic hy, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint_t.integrableOn hint_t.integrableOn]
    have hzero : ∫ v in Iic θY, mardiaParetoPDFReal a θX θY t v = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦
        mardiaParetoPDFReal_of_not_lt fun h ↦ not_lt.mpr hv h.2
    rw [hzero, zero_add]
  rw [hinner, ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_congr fun v _ ↦
      mardiaParetoPDFReal_eq_mul_condPDFReal ha hθX hθY ht_gt v,
    intervalIntegral.integral_const_mul,
    intervalIntegral_mardiaParetoCondPDFReal ha hθX hθY ht_gt hy]

end MardiaPareto

/-! ### 2. Mardia Covariance, Correlation, and Erratum #1 -/

section MardiaMoments

/-- Marginal variance of `Prod.fst` under `mardiaParetoMeasure a θX θY` for `2 < a`. -/
theorem variance_fst_mardiaPareto {a θX θY : ℝ} (ha : 2 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    Var[Prod.fst; mardiaParetoMeasure a θX θY] = a * θX ^ 2 / ((a - 1) ^ 2 * (a - 2)) := by
  rw [← variance_id_map measurable_fst.aemeasurable,
    map_fst_mardiaParetoMeasure (by linarith) hθX hθY,
    TauCeti.Probability.variance_id_paretoMeasure hθX ha]

/-- Marginal variance of `Prod.snd` under `mardiaParetoMeasure a θX θY` for `2 < a`. -/
theorem variance_snd_mardiaPareto {a θX θY : ℝ} (ha : 2 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    Var[Prod.snd; mardiaParetoMeasure a θX θY] = a * θY ^ 2 / ((a - 1) ^ 2 * (a - 2)) := by
  rw [← variance_id_map measurable_snd.aemeasurable,
    map_snd_mardiaParetoMeasure (by linarith) hθX hθY,
    TauCeti.Probability.variance_id_paretoMeasure hθY ha]

/-- Exact covariance of the Mardia bivariate Pareto Type I distribution for `2 < a`:
`cov(X, Y) = θX * θY / ((a - 1) ^ 2 * (a - 2))`. -/
theorem covariance_mardiaPareto {a θX θY : ℝ} (ha : 2 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    cov[Prod.fst, Prod.snd; mardiaParetoMeasure a θX θY] =
      θX * θY / ((a - 1) ^ 2 * (a - 2)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have hh := inv_vec_pos hθX hθY
  have _ : IsProbabilityMeasure (multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]) :=
    isProbabilityMeasure_multivariateParetoMeasure ha0 hh
  have hint : ∀ i : Fin 2, Integrable (fun u : Fin 2 → ℝ ↦ u i)
      (multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]) := fun i ↦ by
    have h1 : Integrable id ((multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]).map (fun u ↦ u i)) := by
      rw [map_eval_multivariateParetoMeasure ha0 hh i]
      exact (integrable_id_paretoTypeIIMeasure_iff ha0 (hh i)).mpr ha1
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_pi_apply i).aemeasurable).mp h1
  rw [mardiaParetoMeasure_def,
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      (measurable_shift_pair θX θY).aemeasurable]
  change cov[fun u : Fin 2 → ℝ ↦ u 0 + θX, fun u : Fin 2 → ℝ ↦ u 1 + θY;
      multivariateParetoMeasure a ![θX⁻¹, θY⁻¹]] = _
  rw [covariance_add_const_left (hint 0) θX, covariance_add_const_right (hint 1) θY,
    covariance_eval_multivariateParetoMeasure ha hh (show (0 : Fin 2) ≠ 1 by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha1' : a - 1 ≠ 0 := by linarith
  have ha2' : a - 2 ≠ 0 := by linarith
  field_simp [hθX.ne', hθY.ne', ha1', ha2']

/-- `HasLaw` form of `covariance_mardiaPareto`. -/
theorem covariance_mardiaPareto_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a θX θY : ℝ} (ha : 2 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    cov[X, Y; P] = θX * θY / ((a - 1) ^ 2 * (a - 2)) := by
  rw [← covariance_mardiaPareto ha hθX hθY, ← hXY.map_eq,
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      hXY.aemeasurable]
  rfl

/-- Exact Pearson correlation of the Mardia bivariate Pareto Type I distribution for `2 < a`:
`corr(X, Y) = 1 / a`, which is strictly positive and independent of `θX, θY`. -/
theorem correlation_mardiaPareto {a θX θY : ℝ} (ha : 2 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    cov[Prod.fst, Prod.snd; mardiaParetoMeasure a θX θY] /
        Real.sqrt (Var[Prod.fst; mardiaParetoMeasure a θX θY] *
          Var[Prod.snd; mardiaParetoMeasure a θX θY]) =
      1 / a := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have ha2 : 0 < a - 2 := by linarith
  rw [covariance_mardiaPareto ha hθX hθY, variance_fst_mardiaPareto ha hθX hθY,
    variance_snd_mardiaPareto ha hθX hθY]
  have hprod : a * θX ^ 2 / ((a - 1) ^ 2 * (a - 2)) * (a * θY ^ 2 / ((a - 1) ^ 2 * (a - 2))) =
      (a * θX * θY / ((a - 1) ^ 2 * (a - 2))) ^ 2 := by field_simp
  rw [hprod, Real.sqrt_sq (by positivity)]
  field_simp

/-- `HasLaw` form of `correlation_mardiaPareto`. -/
theorem correlation_mardiaPareto_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a θX θY : ℝ} (ha : 2 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    cov[X, Y; P] / Real.sqrt (Var[X; P] * Var[Y; P]) = 1 / a := by
  have hvarX : Var[X; P] = Var[Prod.fst; mardiaParetoMeasure a θX θY] := by
    rw [← hXY.map_eq, variance_map measurable_fst.aemeasurable hXY.aemeasurable]; rfl
  have hvarY : Var[Y; P] = Var[Prod.snd; mardiaParetoMeasure a θX θY] := by
    rw [← hXY.map_eq, variance_map measurable_snd.aemeasurable hXY.aemeasurable]; rfl
  rw [covariance_mardiaPareto_of_hasLaw ha hθX hθY hXY, hvarX, hvarY,
    ← covariance_mardiaPareto ha hθX hθY, correlation_mardiaPareto ha hθX hθY]

/-- Erratum #1 (general parameter form): for every `2 < a` with `a ≠ 3` and `0 < θX, θY`,
the printed covariance formula `θX * θY / ((a - 1) ^ 2 * (a - 2) ^ 2)` disagrees with the true
covariance of `mardiaParetoMeasure a θX θY`. -/
theorem erratum_mardiaPareto_covariance_printed_ne {a θX θY : ℝ}
    (ha : 2 < a) (ha3 : a ≠ 3) (hθX : 0 < θX) (hθY : 0 < θY) :
    cov[Prod.fst, Prod.snd; mardiaParetoMeasure a θX θY] ≠
      θX * θY / ((a - 1) ^ 2 * (a - 2) ^ 2) := by
  rw [covariance_mardiaPareto ha hθX hθY]
  intro heq
  have ha1 : a - 1 ≠ 0 := by linarith
  have ha2 : a - 2 ≠ 0 := by linarith
  have hmul : θX * θY * ((a - 1) ^ 2 * (a - 2) ^ 2) = θX * θY * ((a - 1) ^ 2 * (a - 2)) :=
    (div_eq_div_iff (by positivity) (by positivity)).mp heq
  have hsq : (a - 2) ^ 2 = a - 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 ha1) (mul_left_cancel₀ (mul_pos hθX hθY).ne' hmul)
  have hsub : (a - 2) * (a - 3) = 0 := by nlinarith
  rcases mul_eq_zero.mp hsub with h | h
  · exact ha2 h
  · exact ha3 (by linarith)

/-- Erratum #1 (concrete witness at `a = 4, θX = 1, θY = 1`): the true Mardia bivariate Pareto
covariance equals `1 / 18`, whereas the printed formula gives `1 / 36`. -/
theorem erratum_mardiaPareto_covariance_printed_false :
    cov[Prod.fst, Prod.snd; mardiaParetoMeasure 4 1 1] ≠
      (1 * 1) / ((4 - 1) ^ 2 * (4 - 2) ^ 2) :=
  erratum_mardiaPareto_covariance_printed_ne (by norm_num) (by norm_num) one_pos one_pos

end MardiaMoments

/-! ### 3. Dependent Mardia Pareto Product Density -/

section DependentProduct

/-- Integral expression for the product probability density function of the Mardia bivariate
Pareto Type I distribution on `(θX * θY, ∞)`. -/
def mardiaParetoProductPDFReal (a θX θY z : ℝ) : ℝ :=
  if θX * θY < z then
    (a + 1) * a * (θX * θY) ^ (a + 1) *
      ∫ x in θX..(z / θY), x⁻¹ * (θY * x + θX * (z / x) - θX * θY) ^ (-(a + 2))
  else 0

/-- Definitional unfolding of `mardiaParetoProductPDFReal`. -/
theorem mardiaParetoProductPDFReal_def (a θX θY z : ℝ) :
    mardiaParetoProductPDFReal a θX θY z =
      if θX * θY < z then
        (a + 1) * a * (θX * θY) ^ (a + 1) *
          ∫ x in θX..(z / θY), x⁻¹ * (θY * x + θX * (z / x) - θX * θY) ^ (-(a + 2))
      else 0 := by rfl

/-- Evaluation of `mardiaParetoProductPDFReal` for `θX * θY < z`. -/
theorem mardiaParetoProductPDFReal_of_gt {a θX θY z : ℝ} (hz : θX * θY < z) :
    mardiaParetoProductPDFReal a θX θY z =
      (a + 1) * a * (θX * θY) ^ (a + 1) *
        ∫ x in θX..(z / θY), x⁻¹ * (θY * x + θX * (z / x) - θX * θY) ^ (-(a + 2)) := by
  rw [mardiaParetoProductPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

/-- Vanishing of `mardiaParetoProductPDFReal` for `z ≤ θX * θY`. -/
theorem mardiaParetoProductPDFReal_of_le {a θX θY z : ℝ} (hz : z ≤ θX * θY) :
    mardiaParetoProductPDFReal a θX θY z = 0 := by
  rw [mardiaParetoProductPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)]

/-- Evaluation of the Rohatgi dependent product integral on `mardiaParetoPDFReal`. -/
theorem rohatgiProductPDF_mardiaPareto_eq {a θX θY : ℝ}
    (hθX : 0 < θX) (hθY : 0 < θY) (z : ℝ) :
    rohatgiProductPDF (mardiaParetoPDFReal a θX θY) z =
      mardiaParetoProductPDFReal a θX θY z := by
  rw [rohatgiProductPDF_def]
  by_cases hz : θX * θY < z
  · rw [mardiaParetoProductPDFReal_of_gt hz]
    have hlt : θX < z / θY := (lt_div_iff₀ hθY).mpr hz
    have hind : (fun x : ℝ ↦ |x|⁻¹ * mardiaParetoPDFReal a θX θY x (z / x)) =
        (Ioo θX (z / θY)).indicator (fun x : ℝ ↦
          ((a + 1) * a * (θX * θY) ^ (a + 1)) *
            (x⁻¹ * (θY * x + θX * (z / x) - θX * θY) ^ (-(a + 2)))) := by
      ext x
      by_cases hx : x ∈ Ioo θX (z / θY)
      · have hxpos : 0 < x := hθX.trans hx.1
        have hzx : θY < z / x := (lt_div_iff₀ hxpos).mpr (by
          have := (lt_div_iff₀ hθY).mp hx.2; linarith)
        have hden : 0 < x * θY + (z / x) * θX - θX * θY := mardia_denom_pos hθX hθY hx.1 hzx
        rw [indicator_of_mem hx, abs_of_pos hxpos, mardiaParetoPDFReal_of_lt hx.1 hzx,
          show θY * x + θX * (z / x) - θX * θY = x * θY + (z / x) * θX - θX * θY by ring,
          Real.rpow_neg hden.le, div_eq_mul_inv]
        ring
      · have hnot : ¬ (θX < x ∧ θY < z / x) := by
          rintro ⟨h1, h2⟩
          have h3 : x < z / θY := (lt_div_iff₀ hθY).mpr (by
            have := (lt_div_iff₀ (hθX.trans h1)).mp h2; linarith)
          exact hx ⟨h1, h3⟩
        rw [indicator_of_notMem hx, mardiaParetoPDFReal_of_not_lt hnot, mul_zero]
    rw [hind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul]
  · rw [mardiaParetoProductPDFReal_of_le (not_lt.mp hz)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    have hnot : ¬ (θX < x ∧ θY < z / x) := by
      rintro ⟨h1, h2⟩
      have hmul : θY * x < z := (lt_div_iff₀ (hθX.trans h1)).mp h2
      exact hz ((by nlinarith : θX * θY < θY * x).trans hmul)
    dsimp only
    rw [Pi.zero_apply, mardiaParetoPDFReal_of_not_lt hnot, mul_zero]

/-- Law of the product `X * Y` for a Mardia bivariate Pareto Type I random vector `(X, Y)`. -/
theorem map_mul_eq_withDensity_mardiaPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (mardiaParetoProductPDFReal a θX θY z)) := by
  rw [HasBivariatePDF.map_mul_eq_withDensity
    (hasBivariatePDF_of_hasLaw_mardiaPareto ha hθX hθY hXm hYm hXY)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [rohatgiProductPDF_mardiaPareto_eq hθX hθY z]

/-- Existence of a Lebesgue density (`HasPDF`) for the product `X * Y` of a Mardia bivariate
Pareto Type I random vector. -/
theorem hasPDF_mul_mardiaPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume :=
  HasBivariatePDF.hasPDF_mul (hasBivariatePDF_of_hasLaw_mardiaPareto ha hθX hθY hXm hYm hXY)

/-- Almost-everywhere identification of `pdf (X * Y) P` with `mardiaParetoProductPDFReal`. -/
theorem pdf_mul_mardiaPareto_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (mardiaParetoMeasure a θX θY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (mardiaParetoProductPDFReal a θX θY z) := by
  filter_upwards [HasBivariatePDF.pdf_mul_ae_eq
    (hasBivariatePDF_of_hasLaw_mardiaPareto ha hθX hθY hXm hYm hXY)] with z hz
  rw [hz, rohatgiProductPDF_mardiaPareto_eq hθX hθY z]

end DependentProduct

/-! ### 4. Lemma 1: Independent Pareto Product PDF and Erratum #2 -/

section IndependentPareto

/-- Closed-form probability density function of the product of independent Pareto Type I random
variables with shapes `aX, aY > 0` and scales `θX, θY > 0`, including the repaired equal-shape
formula carrying `(θX * θY) ^ aX`. -/
def indepParetoProductPDFReal (aX aY θX θY z : ℝ) : ℝ :=
  if θX * θY < z then
    if aX = aY then
      aX ^ 2 * (θX * θY) ^ aX * z ^ (-aX - 1) * Real.log (z / (θX * θY))
    else
      aX * aY * (z ^ (-aX - 1) * (θX * θY) ^ aX / (aY - aX) +
        z ^ (-aY - 1) * (θX * θY) ^ aY / (aX - aY))
  else 0

/-- Definitional unfolding of `indepParetoProductPDFReal`. -/
theorem indepParetoProductPDFReal_def (aX aY θX θY z : ℝ) :
    indepParetoProductPDFReal aX aY θX θY z =
      if θX * θY < z then
        if aX = aY then
          aX ^ 2 * (θX * θY) ^ aX * z ^ (-aX - 1) * Real.log (z / (θX * θY))
        else
          aX * aY * (z ^ (-aX - 1) * (θX * θY) ^ aX / (aY - aX) +
            z ^ (-aY - 1) * (θX * θY) ^ aY / (aX - aY))
      else 0 := by rfl

/-- Evaluation of `indepParetoProductPDFReal` in the distinct-shape regime `aX ≠ aY`. -/
theorem indepParetoProductPDFReal_of_ne {aX aY θX θY z : ℝ} (hz : θX * θY < z) (hne : aX ≠ aY) :
    indepParetoProductPDFReal aX aY θX θY z =
      aX * aY * (z ^ (-aX - 1) * (θX * θY) ^ aX / (aY - aX) +
        z ^ (-aY - 1) * (θX * θY) ^ aY / (aX - aY)) := by
  rw [indepParetoProductPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Evaluation of `indepParetoProductPDFReal` in the equal-shape regime `aX = aY = a`. -/
theorem indepParetoProductPDFReal_of_eq {a θX θY z : ℝ} (hz : θX * θY < z) :
    indepParetoProductPDFReal a a θX θY z =
      a ^ 2 * (θX * θY) ^ a * z ^ (-a - 1) * Real.log (z / (θX * θY)) := by
  rw [indepParetoProductPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Vanishing of `indepParetoProductPDFReal` for `z ≤ θX * θY`. -/
theorem indepParetoProductPDFReal_of_le {aX aY θX θY z : ℝ} (hz : z ≤ θX * θY) :
    indepParetoProductPDFReal aX aY θX θY z = 0 := by
  rw [indepParetoProductPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)]

/-- Exact evaluation of the independent Rohatgi product integral for two Pareto Type I densities,
covering both `aX ≠ aY` and the repaired equal-shape case `aX = aY`. -/
theorem rohatgiIndepPDF_pareto_eq {aX aY θX θY : ℝ}
    (hθX : 0 < θX) (hθY : 0 < θY) (z : ℝ) :
    rohatgiIndepPDF (paretoPDFReal θX aX) (paretoPDFReal θY aY) z =
      indepParetoProductPDFReal aX aY θX θY z := by
  rw [rohatgiIndepPDF_def]
  by_cases hz : θX * θY < z
  · have hlt : θX < z / θY := (lt_div_iff₀ hθY).mpr hz
    have hzpos : 0 < z := (mul_pos hθX hθY).trans hz
    have hind : (fun x : ℝ ↦ |x|⁻¹ * paretoPDFReal θX aX x * paretoPDFReal θY aY (z / x)) =
        (Icc θX (z / θY)).indicator (fun x : ℝ ↦
          (aX * aY * θX ^ aX * θY ^ aY * z ^ (-(aY + 1))) * x ^ (aY - aX - 1)) := by
      ext x
      by_cases hx : x ∈ Icc θX (z / θY)
      · have hxpos : 0 < x := hθX.trans_le hx.1
        have hzx : θY ≤ z / x := (le_div_iff₀ hxpos).mpr (by
          have := (le_div_iff₀ hθY).mp hx.2; linarith)
        have hzx_pow : (z / x) ^ (-(aY + 1)) = z ^ (-(aY + 1)) * x ^ (aY + 1) := by
          rw [Real.div_rpow hzpos.le hxpos.le, Real.rpow_neg hxpos.le, div_inv_eq_mul]
        have hxpow : x⁻¹ * x ^ (-(aX + 1)) * x ^ (aY + 1) = x ^ (aY - aX - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        rw [indicator_of_mem hx, abs_of_pos hxpos,
          show paretoPDFReal θX aX x = aX * θX ^ aX * x ^ (-(aX + 1)) by
            rw [paretoPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hx.1 h],
          show paretoPDFReal θY aY (z / x) = aY * θY ^ aY * (z / x) ^ (-(aY + 1)) by
            rw [paretoPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hzx h],
          hzx_pow]
        calc
          x⁻¹ * (aX * θX ^ aX * x ^ (-(aX + 1))) *
              (aY * θY ^ aY * (z ^ (-(aY + 1)) * x ^ (aY + 1)))
              = (aX * aY * θX ^ aX * θY ^ aY * z ^ (-(aY + 1))) *
                  (x⁻¹ * x ^ (-(aX + 1)) * x ^ (aY + 1)) := by ring
          _ = (aX * aY * θX ^ aX * θY ^ aY * z ^ (-(aY + 1))) * x ^ (aY - aX - 1) := by
                rw [hxpow]
      · have hnot : ¬ (θX ≤ x ∧ θY ≤ z / x) := by
          rintro ⟨h1, h2⟩
          have h3 : x ≤ z / θY := (le_div_iff₀ hθY).mpr (by
            have := (le_div_iff₀ (hθX.trans_le h1)).mp h2; linarith)
          exact hx ⟨h1, h3⟩
        rw [indicator_of_notMem hx]
        by_cases h1 : θX ≤ x
        · have h2 : ¬ θY ≤ z / x := fun h2 ↦ hnot ⟨h1, h2⟩
          rw [show paretoPDFReal θY aY (z / x) = 0 by
            rw [paretoPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h h2], mul_zero]
        · rw [show paretoPDFReal θX aX x = 0 by
            rw [paretoPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h h1], mul_zero, zero_mul]
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul]
    by_cases hshape : aX = aY
    · subst hshape
      rw [indepParetoProductPDFReal_of_eq hz]
      have hint_inv : (∫ x in θX..(z / θY), x ^ (aX - aX - 1)) = Real.log (z / (θX * θY)) := by
        rw [show aX - aX - 1 = (-1 : ℝ) by ring,
          intervalIntegral.integral_congr fun x _ ↦ Real.rpow_neg_one x,
          integral_inv_of_pos hθX (div_pos hzpos hθY), div_div, mul_comm θY θX]
      rw [hint_inv, Real.mul_rpow hθX.le hθY.le, show -(aX + 1) = -aX - 1 by ring]
      ring
    · rw [indepParetoProductPDFReal_of_ne hz hshape]
      have hne_neg1 : aY - aX - 1 ≠ -1 := fun h ↦ hshape (by linarith)
      have h0_notMem : (0 : ℝ) ∉ uIcc θX (z / θY) := by
        rw [uIcc_of_le hlt.le]; exact fun h0 ↦ not_lt.mpr h0.1 hθX
      have hint_rpow : (∫ x in θX..(z / θY), x ^ (aY - aX - 1)) =
          ((z / θY) ^ (aY - aX) - θX ^ (aY - aX)) / (aY - aX) := by
        simpa only [sub_add_cancel] using
          integral_rpow (a := θX) (b := z / θY) (r := aY - aX - 1) (Or.inr ⟨hne_neg1, h0_notMem⟩)
      rw [hint_rpow, Real.div_rpow hzpos.le hθY.le,
        Real.mul_rpow hθX.le hθY.le, Real.mul_rpow hθX.le hθY.le]
      have hz_comb : z ^ (-(aY + 1)) * z ^ (aY - aX) = z ^ (-aX - 1) := by
        rw [← Real.rpow_add hzpos]; congr 1; ring
      have hθY_comb : θY ^ aY / θY ^ (aY - aX) = θY ^ aX := by
        rw [← Real.rpow_sub hθY]; congr 1; ring
      have hθX_comb : θX ^ aX * θX ^ (aY - aX) = θX ^ aY := by
        rw [← Real.rpow_add hθX]; congr 1; ring
      have hterm1 : θX ^ aX * θY ^ aY * z ^ (-(aY + 1)) * (z ^ (aY - aX) / θY ^ (aY - aX)) =
          z ^ (-aX - 1) * (θX ^ aX * θY ^ aX) := by
        calc
          _ = (z ^ (-(aY + 1)) * z ^ (aY - aX)) * (θX ^ aX * (θY ^ aY / θY ^ (aY - aX))) := by ring
          _ = z ^ (-aX - 1) * (θX ^ aX * θY ^ aX) := by rw [hz_comb, hθY_comb]
      have hterm2 : θX ^ aX * θY ^ aY * z ^ (-(aY + 1)) * θX ^ (aY - aX) =
          z ^ (-aY - 1) * (θX ^ aY * θY ^ aY) := by
        rw [show -(aY + 1) = -aY - 1 by ring]
        calc
          _ = z ^ (-aY - 1) * ((θX ^ aX * θX ^ (aY - aX)) * θY ^ aY) := by ring
          _ = z ^ (-aY - 1) * (θX ^ aY * θY ^ aY) := by rw [hθX_comb]
      calc
        aX * aY * θX ^ aX * θY ^ aY * z ^ (-(aY + 1)) *
            ((z ^ (aY - aX) / θY ^ (aY - aX) - θX ^ (aY - aX)) / (aY - aX))
            = aX * aY * ((θX ^ aX * θY ^ aY * z ^ (-(aY + 1)) * (z ^ (aY - aX) / θY ^ (aY - aX))) /
                (aY - aX) -
              (θX ^ aX * θY ^ aY * z ^ (-(aY + 1)) * θX ^ (aY - aX)) / (aY - aX)) := by ring
        _ = aX * aY * (z ^ (-aX - 1) * (θX ^ aX * θY ^ aX) / (aY - aX) -
              z ^ (-aY - 1) * (θX ^ aY * θY ^ aY) / (aY - aX)) := by rw [hterm1, hterm2]
        _ = aX * aY * (z ^ (-aX - 1) * (θX ^ aX * θY ^ aX) / (aY - aX) +
              z ^ (-aY - 1) * (θX ^ aY * θY ^ aY) / (aX - aY)) := by
            rw [sub_eq_add_neg, ← div_neg, show -(aY - aX) = aX - aY by ring]
  · rw [indepParetoProductPDFReal_of_le (not_lt.mp hz)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [volume.ae_ne θX] with x hxne
    rw [Pi.zero_apply]
    by_cases h1 : θX ≤ x
    · have hgt : θX < x := lt_of_le_of_ne h1 hxne.symm
      have h2 : ¬ θY ≤ z / x := fun hle ↦ by
        have hmul : θY * x ≤ z := (le_div_iff₀ (hθX.trans hgt)).mp hle
        exact hz ((by nlinarith : θX * θY < θY * x).trans_le hmul)
      rw [show paretoPDFReal θY aY (z / x) = 0 by
        rw [paretoPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h h2], mul_zero]
    · rw [show paretoPDFReal θX aX x = 0 by
        rw [paretoPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h h1], mul_zero, zero_mul]

/-- **Lemma 1** (product law): if `X ~ paretoMeasure θX aX` and `Y ~ paretoMeasure θY aY` are
independent with positive parameters, then `X * Y` has Lebesgue density
`indepParetoProductPDFReal aX aY θX θY`. -/
theorem lemma1_indepPareto_map_mul_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {aX aY θX θY : ℝ}
    (haX : 0 < aX) (haY : 0 < aY) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (paretoMeasure θX aX) P) (hY : HasLaw Y (paretoMeasure θY aY) P) :
    P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (indepParetoProductPDFReal aX aY θX θY z)) := by
  have hX' : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal θX aX x)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  have hY' : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (paretoPDFReal θY aY y)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  rw [IndepFun.map_mul_eq_withDensity hXY hXm hYm (measurable_paretoPDFReal θX aX)
    (measurable_paretoPDFReal θY aY) (paretoPDFReal_nonneg hθX.le haX.le)
    (paretoPDFReal_nonneg hθY.le haY.le) hX' hY']
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [rohatgiIndepPDF_pareto_eq hθX hθY z]

/-- **Lemma 1** (`HasPDF`): the product `X * Y` of independent Pareto Type I random variables
admits a Lebesgue density. -/
theorem lemma1_indepPareto_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {aX aY θX θY : ℝ}
    (haX : 0 < aX) (haY : 0 < aY) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (paretoMeasure θX aX) P) (hY : HasLaw Y (paretoMeasure θY aY) P) :
    HasPDF (fun ω ↦ X ω * Y ω) P volume := by
  have hX' : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal θX aX x)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  have hY' : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (paretoPDFReal θY aY y)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  exact IndepFun.hasPDF_mul hXY hXm hYm (measurable_paretoPDFReal θX aX)
    (measurable_paretoPDFReal θY aY) (paretoPDFReal_nonneg hθX.le haX.le)
    (paretoPDFReal_nonneg hθY.le haY.le) hX' hY'

/-- **Lemma 1** (`pdf` identification): almost-everywhere identification of `pdf (X * Y) P` with
`indepParetoProductPDFReal aX aY θX θY`. -/
theorem lemma1_indepPareto_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {aX aY θX θY : ℝ}
    (haX : 0 < aX) (haY : 0 < aY) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (paretoMeasure θX aX) P) (hY : HasLaw Y (paretoMeasure θY aY) P) :
    pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (indepParetoProductPDFReal aX aY θX θY z) := by
  have hX' : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal θX aX x)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  have hY' : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (paretoPDFReal θY aY y)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  filter_upwards [IndepFun.pdf_mul_ae_eq hXY hXm hYm (measurable_paretoPDFReal θX aX)
    (measurable_paretoPDFReal θY aY) (paretoPDFReal_nonneg hθX.le haX.le)
    (paretoPDFReal_nonneg hθY.le haY.le) hX' hY'] with z hz
  rw [hz, rohatgiIndepPDF_pareto_eq hθX hθY z]

/-- Normalization of `indepParetoProductPDFReal` over `ℝ`. -/
theorem integral_indepParetoProductPDFReal_eq_one {aX aY θX θY : ℝ}
    (haX : 0 < aX) (haY : 0 < aY) (hθX : 0 < θX) (hθY : 0 < θY) :
    ∫ z : ℝ, indepParetoProductPDFReal aX aY θX θY z = 1 := by
  have _ : IsProbabilityMeasure (paretoMeasure θX aX) :=
    isProbabilityMeasure_paretoMeasure hθX haX
  have _ : IsProbabilityMeasure (paretoMeasure θY aY) :=
    isProbabilityMeasure_paretoMeasure hθY haY
  let P : Measure (ℝ × ℝ) := (paretoMeasure θX aX).prod (paretoMeasure θY aY)
  have _ : IsProbabilityMeasure P := inferInstance
  have hX : HasLaw Prod.fst (paretoMeasure θX aX) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hY : HasLaw Prod.snd (paretoMeasure θY aY) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hXY : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hX.map_eq, hY.map_eq]
    exact Measure.map_id
  have hX' : HasLaw Prod.fst
      (volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal θX aX x)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  have hY' : HasLaw Prod.snd
      (volume.withDensity fun y ↦ ENNReal.ofReal (paretoPDFReal θY aY y)) P := by
    rwa [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  have hint : Integrable (indepParetoProductPDFReal aX aY θX θY) volume :=
    (IndepFun.integrable_rohatgiIndepPDF hXY measurable_fst measurable_snd
      (measurable_paretoPDFReal θX aX) (measurable_paretoPDFReal θY aY)
      (paretoPDFReal_nonneg hθX.le haX.le) (paretoPDFReal_nonneg hθY.le haY.le) hX' hY').congr
      (ae_of_all _ fun z ↦ rohatgiIndepPDF_pareto_eq hθX hθY z)
  have hnn : ∀ z : ℝ, 0 ≤ indepParetoProductPDFReal aX aY θX θY z := fun z ↦ by
    rw [← rohatgiIndepPDF_pareto_eq hθX hθY z]
    exact rohatgiIndepPDF_nonneg (paretoPDFReal_nonneg hθX.le haX.le)
      (paretoPDFReal_nonneg hθY.le haY.le) z
  have huniv : (volume.withDensity
      (fun z ↦ ENNReal.ofReal (indepParetoProductPDFReal aX aY θX θY z))) univ = 1 := by
    rw [← lemma1_indepPareto_map_mul_eq_withDensity haX haY hθX hθY hXY
      measurable_fst measurable_snd hX hY,
      Measure.map_apply (show Measurable fun ω : ℝ × ℝ ↦ ω.1 * ω.2 from
        measurable_fst.mul measurable_snd) MeasurableSet.univ,
      preimage_univ, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)] at huniv
  have := congrArg ENNReal.toReal huniv
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_one] at this

/-- The equal-shape density formula as printed in Lemma 1 (missing the exponent `a` on `θX * θY`).
-/
def printedEqualParetoProductPDFReal (a θX θY z : ℝ) : ℝ :=
  if θX * θY < z then
    a ^ 2 * (θX * θY) * z ^ (-a - 1) * Real.log (z / (θX * θY))
  else 0

/-- Definitional unfolding of `printedEqualParetoProductPDFReal`. -/
theorem printedEqualParetoProductPDFReal_def (a θX θY z : ℝ) :
    printedEqualParetoProductPDFReal a θX θY z =
      if θX * θY < z then
        a ^ 2 * (θX * θY) * z ^ (-a - 1) * Real.log (z / (θX * θY))
      else 0 := by rfl

/-- Constant scaling ratio between the printed equal-shape formula and the true density. -/
theorem printedEqualParetoProductPDFReal_eq_mul {a θX θY : ℝ}
    (hθX : 0 < θX) (hθY : 0 < θY) (z : ℝ) :
    printedEqualParetoProductPDFReal a θX θY z =
      (θX * θY) ^ (1 - a) * indepParetoProductPDFReal a a θX θY z := by
  by_cases hz : θX * θY < z
  · rw [printedEqualParetoProductPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h,
      indepParetoProductPDFReal_of_eq hz]
    have hpow : (θX * θY) ^ (1 - a) * (θX * θY) ^ a = θX * θY := by
      rw [← Real.rpow_add (mul_pos hθX hθY), sub_add_cancel, Real.rpow_one]
    calc
      a ^ 2 * (θX * θY) * z ^ (-a - 1) * Real.log (z / (θX * θY))
          = a ^ 2 * ((θX * θY) ^ (1 - a) * (θX * θY) ^ a) *
              z ^ (-a - 1) * Real.log (z / (θX * θY)) := by rw [hpow]
      _ = (θX * θY) ^ (1 - a) *
            (a ^ 2 * (θX * θY) ^ a * z ^ (-a - 1) * Real.log (z / (θX * θY))) := by ring
  · rw [printedEqualParetoProductPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz,
      indepParetoProductPDFReal_of_le (not_lt.mp hz), mul_zero]

/-- Exact total integral of the printed equal-shape formula: `(θX * θY) ^ (1 - a)`. -/
theorem integral_printedEqualParetoProductPDFReal {a θX θY : ℝ}
    (ha : 0 < a) (hθX : 0 < θX) (hθY : 0 < θY) :
    ∫ z : ℝ, printedEqualParetoProductPDFReal a θX θY z = (θX * θY) ^ (1 - a) := by
  rw [show printedEqualParetoProductPDFReal a θX θY =
      fun z ↦ (θX * θY) ^ (1 - a) * indepParetoProductPDFReal a a θX θY z from
    funext (printedEqualParetoProductPDFReal_eq_mul hθX hθY),
    integral_const_mul, integral_indepParetoProductPDFReal_eq_one ha ha hθX hθY, mul_one]

/-- Erratum #2 (general parameter form): whenever `0 < a`, `a ≠ 1`, `0 < θX, θY`, and
`θX * θY ≠ 1`, the printed equal-shape formula differs from the true product density at every
point of `(θX * θY, ∞)` and fails to integrate to `1`. -/
theorem erratum_lemma1_equal_shape_printed_general {a θX θY : ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hθX : 0 < θX) (hθY : 0 < θY) (hprod1 : θX * θY ≠ 1) :
    (∀ z ∈ Ioi (θX * θY),
      printedEqualParetoProductPDFReal a θX θY z ≠ indepParetoProductPDFReal a a θX θY z) ∧
      (∫ z : ℝ, printedEqualParetoProductPDFReal a θX θY z) ≠ 1 := by
  have hprod : 0 < θX * θY := mul_pos hθX hθY
  have hscale_ne : (θX * θY) ^ (1 - a) ≠ 1 := by
    intro heq
    have hlog : (1 - a) * Real.log (θX * θY) = 0 := by
      rw [← Real.log_rpow hprod, heq, Real.log_one]
    rcases mul_eq_zero.mp hlog with h | h
    · exact ha1 (by linarith)
    · rcases Real.log_eq_zero.mp h with h0 | h1 | hm1
      · exact hprod.ne' h0
      · exact hprod1 h1
      · linarith
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [printedEqualParetoProductPDFReal_eq_mul hθX hθY z]
    have hgt : θX * θY < z := hz
    have hval_pos : 0 < indepParetoProductPDFReal a a θX θY z := by
      rw [indepParetoProductPDFReal_of_eq hgt]
      have hzpos : 0 < z := hprod.trans hgt
      have hlog : 0 < Real.log (z / (θX * θY)) := Real.log_pos ((one_lt_div hprod).mpr hgt)
      positivity
    intro heq
    have hmul : ((θX * θY) ^ (1 - a) - 1) * indepParetoProductPDFReal a a θX θY z = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact hscale_ne (sub_eq_zero.mp h)
    · exact hval_pos.ne' h
  · rw [integral_printedEqualParetoProductPDFReal ha hθX hθY]
    exact hscale_ne

/-- Erratum #2 (concrete witness at `a = 2, θX = 2, θY = 1`): the printed equal-shape formula
fails pointwise everywhere on `(2, ∞)` and integrates to `1 / 2 ≠ 1`. -/
theorem erratum_lemma1_equal_shape_printed_false :
    (∀ z ∈ Ioi (2 * 1 : ℝ),
      printedEqualParetoProductPDFReal 2 2 1 z ≠ indepParetoProductPDFReal 2 2 2 1 z) ∧
      (∫ z : ℝ, printedEqualParetoProductPDFReal 2 2 1 z) ≠ 1 :=
  erratum_lemma1_equal_shape_printed_general (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num)

end IndependentPareto

/-! ### 5. Independent Pareto Product Moments -/

section IndependentMoments

/-- Expectation of the product of independent Pareto Type I random variables for `1 < aX, aY`:
`E[X * Y] = θX * θY * aX * aY / ((aX - 1) * (aY - 1))`. -/
theorem integral_mul_indepPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {aX aY θX θY : ℝ}
    (haX : 1 < aX) (haY : 1 < aY) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (paretoMeasure θX aX) P) (hY : HasLaw Y (paretoMeasure θY aY) P) :
    ∫ ω, X ω * Y ω ∂P = θX * θY * aX * aY / ((aX - 1) * (aY - 1)) := by
  have hX_int : Integrable X P :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp (by
      rw [hX.map_eq]; exact (TauCeti.Probability.integrable_id_paretoMeasure_iff hθX
        (by linarith)).mpr haX)
  have hY_int : Integrable Y P :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mp (by
      rw [hY.map_eq]; exact (TauCeti.Probability.integrable_id_paretoMeasure_iff hθY
        (by linarith)).mpr haY)
  have hEX : ∫ ω, X ω ∂P = aX * θX / (aX - 1) := by
    rw [← TauCeti.Probability.integral_id_paretoMeasure hθX haX, ← hX.map_eq]
    exact (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  have hEY : ∫ ω, Y ω ∂P = aY * θY / (aY - 1) := by
    rw [← TauCeti.Probability.integral_id_paretoMeasure hθY haY, ← hY.map_eq]
    exact (integral_map hY.aemeasurable aestronglyMeasurable_id).symm
  rw [IndepFun.integral_mul_eq hXY hX_int hY_int, hEX, hEY]
  have h1 : aX - 1 ≠ 0 := by linarith
  have h2 : aY - 1 ≠ 0 := by linarith
  field_simp [h1, h2]

/-- Variance of the product of independent Pareto Type I random variables for `2 < aX, aY`:
`Var(X * Y) = θX^2 * θY^2 * aX * aY * (((aX - 1)^2 + (aY - 1)^2 - 1) /
  ((aX - 2) * (aY - 2) * (aX - 1)^2 * (aY - 1)^2))`. -/
theorem variance_mul_indepPareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {aX aY θX θY : ℝ}
    (haX : 2 < aX) (haY : 2 < aY) (hθX : 0 < θX) (hθY : 0 < θY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (paretoMeasure θX aX) P) (hY : HasLaw Y (paretoMeasure θY aY) P) :
    Var[fun ω ↦ X ω * Y ω; P] =
      θX ^ 2 * θY ^ 2 * aX * aY *
        (((aX - 1) ^ 2 + (aY - 1) ^ 2 - 1) /
          ((aX - 2) * (aY - 2) * (aX - 1) ^ 2 * (aY - 1) ^ 2)) := by
  have hsq_meas : ∀ μ : Measure ℝ, AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) μ := fun _ ↦
    (continuous_pow 2).aestronglyMeasurable
  have hX_sq : Integrable (fun ω ↦ X ω ^ 2) P :=
    (integrable_map_measure (hsq_meas _) hX.aemeasurable).mp (by
      rw [hX.map_eq]; exact (TauCeti.Probability.integrable_sq_paretoMeasure_iff hθX
        (by linarith)).mpr haX)
  have hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P :=
    (integrable_map_measure (hsq_meas _) hY.aemeasurable).mp (by
      rw [hY.map_eq]; exact (TauCeti.Probability.integrable_sq_paretoMeasure_iff hθY
        (by linarith)).mpr haY)
  have hX_lp : MemLp X 2 P :=
    (memLp_two_iff_integrable_sq hX.aemeasurable.aestronglyMeasurable).mpr hX_sq
  have hY_lp : MemLp Y 2 P :=
    (memLp_two_iff_integrable_sq hY.aemeasurable.aestronglyMeasurable).mpr hY_sq
  have hEX : ∫ ω, X ω ∂P = aX * θX / (aX - 1) := by
    rw [← TauCeti.Probability.integral_id_paretoMeasure hθX (by linarith), ← hX.map_eq]
    exact (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  have hEY : ∫ ω, Y ω ∂P = aY * θY / (aY - 1) := by
    rw [← TauCeti.Probability.integral_id_paretoMeasure hθY (by linarith), ← hY.map_eq]
    exact (integral_map hY.aemeasurable aestronglyMeasurable_id).symm
  have hEX2 : ∫ ω, X ω ^ 2 ∂P = aX * θX ^ 2 / (aX - 2) := by
    rw [← TauCeti.Probability.integral_sq_paretoMeasure hθX haX, ← hX.map_eq]
    exact (integral_map hX.aemeasurable (hsq_meas _)).symm
  have hEY2 : ∫ ω, Y ω ^ 2 ∂P = aY * θY ^ 2 / (aY - 2) := by
    rw [← TauCeti.Probability.integral_sq_paretoMeasure hθY haY, ← hY.map_eq]
    exact (integral_map hY.aemeasurable (hsq_meas _)).symm
  rw [IndepFun.variance_mul_eq hXY hX_lp hY_lp, hEX, hEY, hEX2, hEY2]
  have h1 : aX - 1 ≠ 0 := by linarith
  have h2 : aY - 1 ≠ 0 := by linarith
  have h3 : aX - 2 ≠ 0 := by linarith
  have h4 : aY - 2 ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4]
  ring

end IndependentMoments

end Papers.arxiv_2111_13487

end
