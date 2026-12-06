module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Fenchel–Legendre Optimization (FLO) Mutual Information Estimator

Formalizes the Fenchel–Legendre Optimization (`FLO`) contrastive mutual information lower bound,
its unbiased multi-sample empirical estimator, inner optimality, variational and Radon–Nikodym /
density tightness, pointwise mutual information recovery, parameter-shared and bilinear unit-sphere
critics, and non-vacuity witnesses on `InformationTheory.diagonalBoolMeasure`.

## Main declarations

* Pointwise contrast & Fenchel–Legendre inequality:
  `Papers.arxiv_2107_01131.contrastScore`, `Papers.arxiv_2107_01131.contrastScore_def`,
  `Papers.arxiv_2107_01131.contrastScore_apply`,
  `Papers.arxiv_2107_01131.contrastNormalizer`,
  `Papers.arxiv_2107_01131.contrastNormalizer_def`,
  `Papers.arxiv_2107_01131.contrastNormalizer_apply`,
  `Papers.arxiv_2107_01131.log_div_partition_eq_neg_log_contrastNormalizer`,
  `Papers.arxiv_2107_01131.floPointwiseObj`, `Papers.arxiv_2107_01131.floPointwiseObj_def`,
  `Papers.arxiv_2107_01131.floPointwiseObj_apply`, `Papers.arxiv_2107_01131.floPointwiseObj_le`,
  `Papers.arxiv_2107_01131.floPointwiseObj_eq_iff`.
* Population `FLO` objective & mutual information lower bound:
  `Papers.arxiv_2107_01131.floLowerBound`, `Papers.arxiv_2107_01131.floLowerBound_def`,
  `Papers.arxiv_2107_01131.floLowerBound_apply`,
  `Papers.arxiv_2107_01131.floLowerBound_eq_integral_floPointwise`,
  `Papers.arxiv_2107_01131.floLowerBound_eq_double_integral`,
  `Papers.arxiv_2107_01131.floLowerBound_le_uba`,
  `Papers.arxiv_2107_01131.ofReal_floLowerBound_le_mutualInfo`,
  `Papers.arxiv_2107_01131.floLowerBound_le_toReal_mutualInfo`.
* Empirical $K$-sample `FLO` estimator & unbiasedness:
  `Papers.arxiv_2107_01131.empiricalFLO`, `Papers.arxiv_2107_01131.empiricalFLO_def`,
  `Papers.arxiv_2107_01131.empiricalFLO_apply`, `Papers.arxiv_2107_01131.empiricalBatchFLO`,
  `Papers.arxiv_2107_01131.empiricalBatchFLO_def`,
  `Papers.arxiv_2107_01131.empiricalBatchFLO_apply`,
  `Papers.arxiv_2107_01131.empiricalFLO_unbiased`,
  `Papers.arxiv_2107_01131.empiricalBatchFLO_unbiased`.
* Inner optimality, tightness & pointwise mutual information recovery:
  `Papers.arxiv_2107_01131.optimalFLOAux`, `Papers.arxiv_2107_01131.optimalFLOAux_def`,
  `Papers.arxiv_2107_01131.optimalFLOAux_apply`,
  `Papers.arxiv_2107_01131.floLowerBound_le_optimalFLOAux`,
  `Papers.arxiv_2107_01131.floLowerBound_optimalFLOAux_eq_uba`,
  `Papers.arxiv_2107_01131.optimalFLOAux_of_rnDeriv`,
  `Papers.arxiv_2107_01131.floLowerBound_eq_toReal_mutualInfo_of_rnDeriv`,
  `Papers.arxiv_2107_01131.floLowerBound_eq_toReal_mutualInfo_of_density`,
  `Papers.arxiv_2107_01131.iSup_floLowerBound_eq_mutualInfo`,
  `Papers.arxiv_2107_01131.toReal_mutualInfo_eq_integral_neg_optimalFLOAux`,
  `Papers.arxiv_2107_01131.toReal_mutualInfo_eq_integral_neg_of_tight`.
* Shared-head & bilinear unit-sphere critics:
  `Papers.arxiv_2107_01131.sharedHeadCritic`, `Papers.arxiv_2107_01131.sharedHeadCritic_def`,
  `Papers.arxiv_2107_01131.sharedHeadCritic_fst_apply`,
  `Papers.arxiv_2107_01131.sharedHeadCritic_snd_apply`,
  `Papers.arxiv_2107_01131.ofReal_floLowerBound_sharedHeadCritic_le_mutualInfo`,
  `Papers.arxiv_2107_01131.bilinearCritic`, `Papers.arxiv_2107_01131.bilinearCritic_def`,
  `Papers.arxiv_2107_01131.bilinearCritic_apply`,
  `Papers.arxiv_2107_01131.abs_bilinearCritic_le`,
  `Papers.arxiv_2107_01131.ofReal_floLowerBound_bilinearCritic_le_mutualInfo`.
* Non-vacuity witnesses on `Bool × Bool`:
  `Papers.arxiv_2107_01131.diagonalBoolEncoder`,
  `Papers.arxiv_2107_01131.diagonalBoolEncoder_def`,
  `Papers.arxiv_2107_01131.diagonalBoolEncoder_apply`,
  `Papers.arxiv_2107_01131.floLowerBound_diagonalBoolMeasure_bilinearCritic`,
  `Papers.arxiv_2107_01131.empiricalBatchFLO_diagonalBoolMeasure_unbiased`,
  `Papers.arxiv_2107_01131.exists_floLowerBound_pos_and_zero`.

## Source correspondence

`FLO-neurips-2022-camera-ready.tex`: Section 2.2 (``,
`\eqref{eq:log_integrand}`, `\eqref{eq:flo_local}`, `\eqref{eq:flo_defn}`, lines 558–562,
765–774), Proposition 2.2 (``), Proposition 2.3 (``), Corollary 2.4
(``), and Appendices B–C.

## Formalization notes

None.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_01131

section PointwiseContrast

variable {α β : Type*}

/-- Pointwise contrast score $c_g(x, y, y') = g(x, y') - g(x, y)$ comparing a negative sample $y'$
against a positive sample $y$ for anchor $x$. -/
noncomputable def contrastScore (g : α → β → ℝ) (x : α) (y y' : β) : ℝ :=
  g x y' - g x y

/-- Definitional unfolding of `contrastScore`. -/
theorem contrastScore_def (g : α → β → ℝ) (x : α) (y y' : β) :
    contrastScore g x y y' = g x y' - g x y := (rfl)

/-- Pointwise evaluation of `contrastScore`. -/
@[simp, grind =]
theorem contrastScore_apply (g : α → β → ℝ) (x : α) (y y' : β) :
    contrastScore g x y y' = g x y' - g x y := (rfl)

variable [MeasurableSpace β]

/-- Pointwise contrast normalizer $\int \exp(g(x, y') - g(x, y)) \, \mathrm{d}\nu(y')$ integrating
the exponentiated contrast score against the reference marginal measure $\nu$. -/
noncomputable def contrastNormalizer (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) : ℝ :=
  ∫ y', Real.exp (contrastScore g x y y') ∂ν

/-- Definitional unfolding of `contrastNormalizer` in terms of `contrastScore`. -/
theorem contrastNormalizer_def (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    contrastNormalizer ν g x y = ∫ y', Real.exp (contrastScore g x y y') ∂ν := (rfl)

/-- Evaluation of `contrastNormalizer` as an integral of $\exp(g(x, y') - g(x, y))$. -/
@[simp, grind =]
theorem contrastNormalizer_apply (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    contrastNormalizer ν g x y = ∫ y', Real.exp (g x y' - g x y) ∂ν := (rfl)

private lemma contrastNormalizer_eq_div (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    contrastNormalizer ν g x y = (∫ y', Real.exp (g x y') ∂ν) / Real.exp (g x y) := by
  simp only [contrastNormalizer_apply, Real.exp_sub, integral_div]

private lemma contrastNormalizer_pos (ν : Measure β) [IsProbabilityMeasure ν]
    (g : α → β → ℝ) (x : α) (y : β) (hInt : Integrable (fun y' ↦ Real.exp (g x y')) ν) :
    0 < contrastNormalizer ν g x y := by
  rw [contrastNormalizer_eq_div]
  exact div_pos (integral_exp_pos hInt) (Real.exp_pos _)

private lemma neg_add_exp_neg_mul_add_one_le {t u : ℝ} (ht : 0 < t) :
    -(u + Real.exp (-u) * t) + 1 ≤ -Real.log t := by
  have h := Real.add_one_le_exp (Real.log t - u)
  rw [Real.exp_sub, Real.exp_log ht, div_eq_mul_inv, mul_comm t (Real.exp u)⁻¹,
    ← Real.exp_neg] at h
  linarith

private lemma neg_add_exp_neg_mul_add_one_eq_iff {t u : ℝ} (ht : 0 < t) :
    -(u + Real.exp (-u) * t) + 1 = -Real.log t ↔ u = Real.log t := by
  have h : -(u + Real.exp (-u) * t) + 1 = -Real.log t ↔
      Real.log t - u + 1 = Real.exp (Real.log t - u) := by
    rw [Real.exp_sub, Real.exp_log ht, div_eq_mul_inv, mul_comm t (Real.exp u)⁻¹,
      ← Real.exp_neg]
    constructor <;> intro h' <;> linarith
  rw [h]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, sub_self, zero_add, Real.exp_zero]⟩
  by_contra hne
  exact absurd heq (Real.add_one_lt_exp (sub_ne_zero.mpr (Ne.symm hne))).ne

/-- Rewrite of the unnormalized log-ratio integrand as the negated log contrast normalizer:
$\log(\exp(g(x, y)) / \int \exp(g(x, y')) \, \mathrm{d}\nu(y')) =
-\log(\mathrm{contrastNormalizer}\,\nu\,g\,x\,y)$. -/
theorem log_div_partition_eq_neg_log_contrastNormalizer (ν : Measure β)
    (g : α → β → ℝ) (x : α) (y : β) :
    Real.log (Real.exp (g x y) / ∫ y', Real.exp (g x y') ∂ν) =
      -Real.log (contrastNormalizer ν g x y) := by
  rw [contrastNormalizer_eq_div, ← Real.log_inv, inv_div]

/-- Pointwise Fenchel–Legendre optimization (`FLO`) integrand
$-(u(x, y) + e^{-u(x, y)} \int \exp(g(x, y') - g(x, y)) \, \mathrm{d}\nu(y')) + 1$. -/
noncomputable def floPointwiseObj (ν : Measure β) (g u : α → β → ℝ) (x : α) (y : β) : ℝ :=
  -(u x y + Real.exp (-u x y) * contrastNormalizer ν g x y) + 1

/-- Definitional unfolding of `floPointwiseObj` in terms of `contrastNormalizer`. -/
theorem floPointwiseObj_def (ν : Measure β) (g u : α → β → ℝ) (x : α) (y : β) :
    floPointwiseObj ν g u x y =
      -(u x y + Real.exp (-u x y) * contrastNormalizer ν g x y) + 1 := (rfl)

/-- Evaluation of `floPointwiseObj` in terms of the contrast integral. -/
@[simp, grind =]
theorem floPointwiseObj_apply (ν : Measure β) (g u : α → β → ℝ) (x : α) (y : β) :
    floPointwiseObj ν g u x y =
      -(u x y + Real.exp (-u x y) * ∫ y', Real.exp (g x y' - g x y) ∂ν) + 1 := (rfl)

/-- Pointwise Fenchel–Legendre lower bound on the unnormalized log-ratio integrand:
$\mathrm{floPointwiseObj}\,\nu\,g\,u\,x\,y \le
\log(\exp(g(x, y)) / \int \exp(g(x, y')) \, \mathrm{d}\nu(y'))$. -/
theorem floPointwiseObj_le (ν : Measure β) [IsProbabilityMeasure ν]
    (g u : α → β → ℝ) (x : α) (y : β) (hInt : Integrable (fun y' ↦ Real.exp (g x y')) ν) :
    floPointwiseObj ν g u x y ≤
      Real.log (Real.exp (g x y) / ∫ y', Real.exp (g x y') ∂ν) := by
  rw [log_div_partition_eq_neg_log_contrastNormalizer ν g x y, floPointwiseObj_def]
  exact neg_add_exp_neg_mul_add_one_le (contrastNormalizer_pos ν g x y hInt)

/-- Pointwise equality characterization in the Fenchel–Legendre lower bound: equality holds at
$(x, y)$ if and only if $u(x, y) = \log(\mathrm{contrastNormalizer}\,\nu\,g\,x\,y)$. -/
theorem floPointwiseObj_eq_iff (ν : Measure β) [IsProbabilityMeasure ν]
    (g u : α → β → ℝ) (x : α) (y : β) (hInt : Integrable (fun y' ↦ Real.exp (g x y')) ν) :
    floPointwiseObj ν g u x y =
        Real.log (Real.exp (g x y) / ∫ y', Real.exp (g x y') ∂ν) ↔
      u x y = Real.log (contrastNormalizer ν g x y) := by
  rw [log_div_partition_eq_neg_log_contrastNormalizer ν g x y, floPointwiseObj_def]
  exact neg_add_exp_neg_mul_add_one_eq_iff (contrastNormalizer_pos ν g x y hInt)

end PointwiseContrast

section PopulationFLO

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Population Fenchel–Legendre Optimization (`FLO`) mutual information lower bound
$I_{\mathrm{FLO}}(\rho \mid g, u) = 1 + \int -(u(x, y) + e^{-u(x, y)}
\int \exp(g(x, y') - g(x, y)) \, \mathrm{d}\rho_2(y')) \, \mathrm{d}\rho(x, y)$. -/
noncomputable def floLowerBound (ρ : Measure (α × β)) (g u : α → β → ℝ) : ℝ :=
  1 + ∫ z : α × β,
    -(u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ∂ρ

/-- Definitional unfolding of `floLowerBound` in terms of `contrastNormalizer`. -/
theorem floLowerBound_def (ρ : Measure (α × β)) (g u : α → β → ℝ) :
    floLowerBound ρ g u =
      1 + ∫ z : α × β,
        -(u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ∂ρ := (rfl)

/-- Evaluation of `floLowerBound` expanding `contrastNormalizer`. -/
@[simp, grind =]
theorem floLowerBound_apply (ρ : Measure (α × β)) (g u : α → β → ℝ) :
    floLowerBound ρ g u =
      1 + ∫ z : α × β,
        -(u z.1 z.2 + Real.exp (-u z.1 z.2) *
          ∫ y', Real.exp (g z.1 y' - g z.1 z.2) ∂ρ.snd) ∂ρ := (rfl)

/-- Expression of `floLowerBound ρ g u` as the `ρ`-expectation of the pointwise objective
`floPointwiseObj ρ.snd g u`. -/
theorem floLowerBound_eq_integral_floPointwise (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ)
    (hInt : Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ) :
    floLowerBound ρ g u = ∫ z : α × β, floPointwiseObj ρ.snd g u z.1 z.2 ∂ρ := by
  have hneg : Integrable (fun z : α × β ↦
      -(u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2)) ρ := hInt.neg
  rw [floLowerBound_def]
  simp_rw [floPointwiseObj_def]
  rw [integral_add hneg (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    one_mul, add_comm]

/-- Fubini product-measure representation of `floLowerBound ρ g u` against the product
$\rho \otimes \rho_2$ of the joint law and its second marginal. -/
theorem floLowerBound_eq_double_integral (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ)
    (hInt : Integrable (fun p : (α × β) × β ↦
      u p.1.1 p.1.2 + Real.exp (-u p.1.1 p.1.2 + contrastScore g p.1.1 p.1.2 p.2))
      (ρ.prod ρ.snd)) :
    floLowerBound ρ g u =
      1 + ∫ p : (α × β) × β,
        -(u p.1.1 p.1.2 + Real.exp (-u p.1.1 p.1.2 + contrastScore g p.1.1 p.1.2 p.2))
          ∂(ρ.prod ρ.snd) := by
  have hneg : Integrable (fun p : (α × β) × β ↦
      -(u p.1.1 p.1.2 + Real.exp (-u p.1.1 p.1.2 + contrastScore g p.1.1 p.1.2 p.2)))
      (ρ.prod ρ.snd) := hInt.neg
  rw [floLowerBound_def, integral_prod _ hneg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hInt.prod_right_ae] with z hz
  have hexp : Integrable (fun y' : β ↦ Real.exp (-u z.1 z.2 + contrastScore g z.1 z.2 y'))
      ρ.snd :=
    (hz.sub (integrable_const (u z.1 z.2))).congr (ae_of_all _ fun y' ↦ by simp)
  rw [integral_neg, integral_add (integrable_const (u z.1 z.2)) hexp, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  simp_rw [Real.exp_add, integral_const_mul, contrastNormalizer_def]

/-- First inequality of the `FLO` bound: `floLowerBound ρ g u` is upper-bounded by the
unnormalized Barber–Agakov (`UBA`) objective
$\int g(x, y) \, \mathrm{d}\rho(x, y) - \int \log(\int \exp(g(x, y')) \, \mathrm{d}\rho_2(y')) \,
\mathrm{d}\rho_1(x)$. -/
theorem floLowerBound_le_uba (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ)
    (huInt : Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ)
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) :
    floLowerBound ρ g u ≤
      ∫ z : α × β, g z.1 z.2 ∂ρ - ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := by
  rw [floLowerBound_eq_integral_floPointwise ρ g u huInt]
  have hlog_fst : Integrable (fun z : α × β ↦ Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)) ρ :=
    (integrable_map_measure hLogInt.aestronglyMeasurable measurable_fst.aemeasurable).1 hLogInt
  have hpt : ∀ z : α × β, floPointwiseObj ρ.snd g u z.1 z.2 ≤
      g z.1 z.2 - Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd) := fun z ↦ by
    have hZ : 0 < ∫ y', Real.exp (g z.1 y') ∂ρ.snd := integral_exp_pos (hExpInt z.1)
    have hle := floPointwiseObj_le ρ.snd g u z.1 z.2 (hExpInt z.1)
    rwa [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle
  calc ∫ z : α × β, floPointwiseObj ρ.snd g u z.1 z.2 ∂ρ
      ≤ ∫ z : α × β, (g z.1 z.2 - Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)) ∂ρ :=
        integral_mono (huInt.neg.add (integrable_const 1)) (hgInt.sub hlog_fst) hpt
    _ = ∫ z : α × β, g z.1 z.2 ∂ρ -
          ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := by
        rw [integral_sub hgInt hlog_fst,
          ← integral_map measurable_fst.aemeasurable hLogInt.aestronglyMeasurable]
        rfl

private lemma ofReal_uba_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g : α → β → ℝ) (hg : Measurable (Function.uncurry g))
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) :
    ENNReal.ofReal
        (∫ z : α × β, g z.1 z.2 ∂ρ -
          ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst) ≤
      mutualInfo ρ := by
  let Z : α → ℝ := fun x ↦ ∫ y', Real.exp (g x y') ∂ρ.snd
  have hZ_pos : ∀ x, 0 < Z x := fun x ↦ integral_exp_pos (hExpInt x)
  have hZ_meas : Measurable Z :=
    (StronglyMeasurable.integral_prod_right hg.exp.stronglyMeasurable).measurable
  let f : α × β → ℝ := fun z ↦ g z.1 z.2 - Real.log (Z z.1)
  have hlog_fst : Integrable (fun z : α × β ↦ Real.log (Z z.1)) ρ :=
    (integrable_map_measure hLogInt.aestronglyMeasurable measurable_fst.aemeasurable).1 hLogInt
  have hexp_meas : Measurable (fun z : α × β ↦ Real.exp (f z)) :=
    (hg.sub (hZ_meas.log.comp measurable_fst)).exp
  have hexp_eq : ∀ x, (fun y : β ↦ Real.exp (f (x, y))) = fun y ↦ Real.exp (g x y) / Z x :=
    fun x ↦ funext fun y ↦ by simp only [f, Real.exp_sub, Real.exp_log (hZ_pos x)]
  have hexp_slice_int : ∀ x, ∫ y : β, Real.exp (f (x, y)) ∂ρ.snd = 1 := fun x ↦ by
    rw [hexp_eq x, integral_div, div_self (hZ_pos x).ne']
  have hexp_int : Integrable (fun z : α × β ↦ Real.exp (f z)) (ρ.fst.prod ρ.snd) := by
    rw [integrable_prod_iff hexp_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ hexp_eq x ▸ (hExpInt x).div_const (Z x), ?_⟩
    have hnorm : (fun x : α ↦ ∫ y : β, ‖Real.exp (f (x, y))‖ ∂ρ.snd) = fun _ ↦ 1 :=
      funext fun x ↦ by simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_slice_int x
    rw [hnorm]
    exact integrable_const 1
  have hexp_prod : ∫ z : α × β, Real.exp (f z) ∂(ρ.fst.prod ρ.snd) = 1 := by
    rw [integral_prod _ hexp_int]
    simp_rw [hexp_slice_int, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hf_eq : ∫ z : α × β, f z ∂ρ =
      ∫ z : α × β, g z.1 z.2 ∂ρ - ∫ x : α, Real.log (Z x) ∂ρ.fst := by
    rw [integral_sub hgInt hlog_fst,
      ← integral_map measurable_fst.aemeasurable hLogInt.aestronglyMeasurable]
    rfl
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hgInt.sub hlog_fst) hexp_int
  rw [← mutualInfo_def] at hdv
  change ENNReal.ofReal (∫ z : α × β, f z ∂ρ -
    Real.log (∫ z : α × β, Real.exp (f z) ∂(ρ.fst.prod ρ.snd))) ≤ mutualInfo ρ at hdv
  rw [hexp_prod, Real.log_one, sub_zero, hf_eq] at hdv
  exact hdv

/-- Second inequality of the `FLO` bound: the extended-real `FLO` objective never exceeds the
mutual information $I(\rho) = D(\rho \Vert \rho_1 \otimes \rho_2)$. -/
theorem ofReal_floLowerBound_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ) (hg : Measurable (Function.uncurry g))
    (huInt : Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ)
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) :
    ENNReal.ofReal (floLowerBound ρ g u) ≤ mutualInfo ρ :=
  (ENNReal.ofReal_le_ofReal (floLowerBound_le_uba ρ g u huInt hgInt hExpInt hLogInt)).trans
    (ofReal_uba_le_mutualInfo ρ g hg hgInt hExpInt hLogInt)

/-- Real-valued `FLO` mutual information lower bound: when $I(\rho) < \infty$, the `FLO` objective
is at most $(I(\rho)).\mathrm{toReal}$. -/
theorem floLowerBound_le_toReal_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ) (hg : Measurable (Function.uncurry g))
    (huInt : Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ)
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst)
    (hfin : mutualInfo ρ ≠ ⊤) :
    floLowerBound ρ g u ≤ (mutualInfo ρ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (ofReal_floLowerBound_le_mutualInfo ρ g u hg huInt hgInt hExpInt hLogInt)

end PopulationFLO

section EmpiricalFLO

variable {α β : Type*}

/-- Empirical $K$-sample `FLO` estimator evaluated at index `i : Fin K` of a batch
`batch : Fin K → α × β`, using the remaining $K - 1$ samples `j ≠ i` as negative samples. -/
noncomputable def empiricalFLO (g u : α → β → ℝ)
    (K : ℕ) (batch : Fin K → α × β) (i : Fin K) : ℝ :=
  -(u (batch i).1 (batch i).2 + Real.exp (-u (batch i).1 (batch i).2) *
    ((1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
      Real.exp (g (batch i).1 (batch j).2 - g (batch i).1 (batch i).2))) + 1

/-- Definitional unfolding of `empiricalFLO`. -/
theorem empiricalFLO_def (g u : α → β → ℝ)
    (K : ℕ) (batch : Fin K → α × β) (i : Fin K) :
    empiricalFLO g u K batch i =
      -(u (batch i).1 (batch i).2 + Real.exp (-u (batch i).1 (batch i).2) *
        ((1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          Real.exp (g (batch i).1 (batch j).2 - g (batch i).1 (batch i).2))) + 1 := (rfl)

/-- Pointwise evaluation of `empiricalFLO`. -/
@[simp, grind =]
theorem empiricalFLO_apply (g u : α → β → ℝ)
    (K : ℕ) (batch : Fin K → α × β) (i : Fin K) :
    empiricalFLO g u K batch i =
      -(u (batch i).1 (batch i).2 + Real.exp (-u (batch i).1 (batch i).2) *
        ((1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          Real.exp (g (batch i).1 (batch j).2 - g (batch i).1 (batch i).2))) + 1 := (rfl)

/-- Batch-averaged empirical $K$-sample `FLO` estimator averaging `empiricalFLO` over all
`i : Fin K`. -/
noncomputable def empiricalBatchFLO (g u : α → β → ℝ)
    (K : ℕ) (batch : Fin K → α × β) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, empiricalFLO g u K batch i

/-- Definitional unfolding of `empiricalBatchFLO` in terms of `empiricalFLO`. -/
theorem empiricalBatchFLO_def (g u : α → β → ℝ)
    (K : ℕ) (batch : Fin K → α × β) :
    empiricalBatchFLO g u K batch =
      (1 / (K : ℝ)) * ∑ i : Fin K, empiricalFLO g u K batch i := (rfl)

/-- Pointwise evaluation of `empiricalBatchFLO`. -/
@[simp, grind =]
theorem empiricalBatchFLO_apply (g u : α → β → ℝ)
    (K : ℕ) (batch : Fin K → α × β) :
    empiricalBatchFLO g u K batch =
      (1 / (K : ℝ)) * ∑ i : Fin K,
        (-(u (batch i).1 (batch i).2 + Real.exp (-u (batch i).1 (batch i).2) *
          ((1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
            Real.exp (g (batch i).1 (batch j).2 - g (batch i).1 (batch i).2))) + 1) := (rfl)

variable [MeasurableSpace α] [MeasurableSpace β]

private lemma integrable_comp_mp {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
    {μ : Measure Ω} {ν : Measure Ω'} {m : Ω → Ω'} (hmp : MeasurePreserving m μ ν)
    {f : Ω' → E} (hf : Integrable f ν) :
    Integrable (fun ω ↦ f (m ω)) μ := by
  rw [← hmp.map_eq] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable hmp.measurable.aemeasurable).1 hf

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hf
    simp_rw [Finset.sum_cons]
    exact hf.1.add (ih hf.2)

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hf
    simp_rw [Finset.sum_cons]
    rw [integral_add hf.1 (integrable_finset_sum' μ s _ hf.2), ih hf.2]

private lemma measurePreserving_pi_pair (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {K : ℕ} {i j : Fin K} (hij : i ≠ j) :
    MeasurePreserving (fun batch : Fin K → α × β ↦ (batch i, batch j))
      (Measure.pi fun _ : Fin K ↦ ρ) (ρ.prod ρ) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  let A : Fin K → Set (α × β) := fun k ↦ if k = i then s else if k = j then t else Set.univ
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    dsimp only [A]; split_ifs <;> simp [hs, ht]
  have hpre : (fun batch : Fin K → α × β ↦ (batch i, batch j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi A := by
    ext batch
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, A]
    refine ⟨fun ⟨hi_mem, hj_mem⟩ k ↦ ?_, fun hk ↦ ⟨?_, ?_⟩⟩
    · split_ifs with hki hkj
      · exact hki ▸ hi_mem
      · exact hkj ▸ hj_mem
      · exact Set.mem_univ _
    · simpa using hk i
    · simpa [hij.symm] using hk j
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht),
    hpre, Measure.pi_pi]
  have hprod : ∏ k : Fin K, ρ (A k) = ρ (A i) * ρ (A j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ρ (A k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ ρ (A k))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ρ (A k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [A, hki, hkj]
    rw [hrest, mul_one]
  have hAi : ρ (A i) = ρ s := by simp [A]
  have hAj : ρ (A j) = ρ t := by simp [A, hij.symm]
  rw [hprod, hAi, hAj]

private lemma integrable_empiricalFLO (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ) (K : ℕ) (i : Fin K)
    (hu : Integrable (fun z : α × β ↦ u z.1 z.2) ρ)
    (hCross : Integrable (fun p : (α × β) × (α × β) ↦
      Real.exp (-u p.1.1 p.1.2 + g p.1.1 p.2.2 - g p.1.1 p.1.2)) (ρ.prod ρ)) :
    Integrable (fun batch : Fin K → α × β ↦ empiricalFLO g u K batch i)
      (Measure.pi fun _ : Fin K ↦ ρ) := by
  let μK := Measure.pi fun _ : Fin K ↦ ρ
  have hu_i : Integrable (fun batch : Fin K → α × β ↦ u (batch i).1 (batch i).2) μK :=
    integrable_comp_mp (measurePreserving_eval (fun _ : Fin K ↦ ρ) i) hu
  have hterm : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun batch : Fin K → α × β ↦
        Real.exp (-u (batch i).1 (batch i).2 + g (batch i).1 (batch j).2 -
          g (batch i).1 (batch i).2)) μK := fun j hj ↦
    integrable_comp_mp (measurePreserving_pi_pair ρ (Finset.ne_of_mem_erase hj).symm) hCross
  have hsum : Integrable (fun batch : Fin K → α × β ↦
      (1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
        Real.exp (-u (batch i).1 (batch i).2 + g (batch i).1 (batch j).2 -
          g (batch i).1 (batch i).2)) μK :=
    (integrable_finset_sum' μK _ _ hterm).const_mul _
  have heq : (fun batch : Fin K → α × β ↦ empiricalFLO g u K batch i) =
      fun batch ↦ -(u (batch i).1 (batch i).2 +
        (1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          Real.exp (-u (batch i).1 (batch i).2 + g (batch i).1 (batch j).2 -
            g (batch i).1 (batch i).2)) + 1 := by
    ext batch
    simp only [empiricalFLO_apply]
    have hsum_eq :
        ∑ j ∈ Finset.univ.erase i,
          Real.exp (-u (batch i).1 (batch i).2) *
            Real.exp (g (batch i).1 (batch j).2 - g (batch i).1 (batch i).2) =
        ∑ j ∈ Finset.univ.erase i,
          Real.exp (-u (batch i).1 (batch i).2 + g (batch i).1 (batch j).2 -
            g (batch i).1 (batch i).2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_add]; ring_nf
    rw [mul_left_comm (Real.exp (-u (batch i).1 (batch i).2)) (1 / ((K : ℝ) - 1)),
      Finset.mul_sum, hsum_eq]
  rw [heq]
  exact (hu_i.add hsum).neg.add (integrable_const 1)

/-- Exact unbiasedness of the single-anchor $K$-sample empirical `FLO` estimator under i.i.d.
draws from `ρ` for any batch size `K ≥ 2`. -/
theorem empiricalFLO_unbiased
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g u : α → β → ℝ)
    (hg : Measurable (Function.uncurry g)) {K : ℕ} (hK : 2 ≤ K) (i : Fin K)
    (hu : Integrable (fun z : α × β ↦ u z.1 z.2) ρ)
    (hCross : Integrable (fun p : (α × β) × (α × β) ↦
      Real.exp (-u p.1.1 p.1.2 + g p.1.1 p.2.2 - g p.1.1 p.1.2)) (ρ.prod ρ)) :
    ∫ batch : Fin K → α × β, empiricalFLO g u K batch i ∂(Measure.pi fun _ : Fin K ↦ ρ) =
      floLowerBound ρ g u := by
  let μK := Measure.pi fun _ : Fin K ↦ ρ
  let Φ : (α × β) × (α × β) → ℝ := fun p ↦
    Real.exp (-u p.1.1 p.1.2 + g p.1.1 p.2.2 - g p.1.1 p.1.2)
  have hu_i : Integrable (fun batch : Fin K → α × β ↦ u (batch i).1 (batch i).2) μK :=
    integrable_comp_mp (measurePreserving_eval (fun _ : Fin K ↦ ρ) i) hu
  have hterm : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun batch : Fin K → α × β ↦ Φ (batch i, batch j)) μK := fun j hj ↦
    integrable_comp_mp (measurePreserving_pi_pair ρ (Finset.ne_of_mem_erase hj).symm) hCross
  have hsum_int : Integrable (fun batch : Fin K → α × β ↦
      (1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, Φ (batch i, batch j)) μK :=
    (integrable_finset_sum' μK _ _ hterm).const_mul _
  have heq : (fun batch : Fin K → α × β ↦ empiricalFLO g u K batch i) =
      fun batch ↦ (1 : ℝ) + -(u (batch i).1 (batch i).2 +
        (1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, Φ (batch i, batch j)) := by
    ext batch
    simp only [empiricalFLO_apply, Φ]
    have hsum_eq :
        ∑ j ∈ Finset.univ.erase i,
          Real.exp (-u (batch i).1 (batch i).2) *
            Real.exp (g (batch i).1 (batch j).2 - g (batch i).1 (batch i).2) =
        ∑ j ∈ Finset.univ.erase i,
          Real.exp (-u (batch i).1 (batch i).2 + g (batch i).1 (batch j).2 -
            g (batch i).1 (batch i).2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_add]; ring_nf
    rw [mul_left_comm (Real.exp (-u (batch i).1 (batch i).2)) (1 / ((K : ℝ) - 1)),
      Finset.mul_sum, hsum_eq, add_comm]
  have h_ui_eq : ∫ batch : Fin K → α × β, u (batch i).1 (batch i).2 ∂μK =
      ∫ z : α × β, u z.1 z.2 ∂ρ := by
    have hmp := measurePreserving_eval (fun _ : Fin K ↦ ρ) i
    have hu_aes : AEStronglyMeasurable (fun z : α × β ↦ u z.1 z.2)
        (Measure.map (Function.eval i) μK) := by
      rw [hmp.map_eq]
      exact hu.aestronglyMeasurable
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hu_aes]
  have h_term_eq : ∀ j ∈ Finset.univ.erase i,
      ∫ batch : Fin K → α × β, Φ (batch i, batch j) ∂μK = ∫ p, Φ p ∂(ρ.prod ρ) := fun j hj ↦ by
    have hmp := measurePreserving_pi_pair ρ (Finset.ne_of_mem_erase hj).symm
    have hΦ : AEStronglyMeasurable Φ (ρ.prod ρ) := hCross.aestronglyMeasurable
    rw [← hmp.map_eq] at hΦ
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hΦ]
  have h_card : ((Finset.univ.erase i).card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hK_sub_ne : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h_cross_sum :
      ∫ batch : Fin K → α × β,
        (1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, Φ (batch i, batch j) ∂μK =
      ∫ p, Φ p ∂(ρ.prod ρ) := by
    rw [integral_const_mul, integral_finset_sum' μK (Finset.univ.erase i) _ hterm,
      Finset.sum_congr rfl h_term_eq, Finset.sum_const, nsmul_eq_mul, h_card,
      ← mul_assoc, one_div_mul_cancel hK_sub_ne, one_mul]
  have h_slice : ∀ z : α × β, ∫ z' : α × β, Φ (z, z') ∂ρ =
      Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2 := fun z ↦ by
    let ψ : β → ℝ := fun y' ↦ Real.exp (-u z.1 z.2 + g z.1 y' - g z.1 z.2)
    have hψ : Measurable ψ :=
      ((measurable_const.add (hg.comp (measurable_const.prodMk measurable_id))).sub
        measurable_const).exp
    have hsnd : ∫ z' : α × β, Φ (z, z') ∂ρ = ∫ y' : β, ψ y' ∂ρ.snd :=
      (integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable).symm
    rw [hsnd]
    simp_rw [ψ, show ∀ y' : β, -u z.1 z.2 + g z.1 y' - g z.1 z.2 =
      -u z.1 z.2 + (g z.1 y' - g z.1 z.2) from fun _ ↦ by ring, Real.exp_add,
      integral_const_mul, contrastNormalizer_apply]
  have h_fubini : ∫ p, Φ p ∂(ρ.prod ρ) =
      ∫ z : α × β, Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2 ∂ρ := by
    rw [integral_prod _ hCross]
    exact integral_congr_ae (ae_of_all _ h_slice)
  have h_norm_int : Integrable
      (fun z : α × β ↦ Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ := by
    have h1 := hCross.integral_prod_left
    rwa [show (fun z : α × β ↦ ∫ z' : α × β, Φ (z, z') ∂ρ) = _ from funext h_slice] at h1
  have hneg_ui : Integrable (fun batch : Fin K → α × β ↦
      -(u (batch i).1 (batch i).2 +
        (1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, Φ (batch i, batch j))) μK :=
    (hu_i.add hsum_int).neg
  change ∫ batch : Fin K → α × β, empiricalFLO g u K batch i ∂μK = floLowerBound ρ g u
  rw [heq, integral_add (integrable_const 1) hneg_ui, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_neg, integral_add hu_i hsum_int,
    h_ui_eq, h_cross_sum, h_fubini, ← integral_add hu h_norm_int, ← integral_neg,
    ← floLowerBound_def]

/-- Exact unbiasedness of the batch-averaged $K$-sample empirical `FLO` estimator under i.i.d.
draws from `ρ` for any batch size `K ≥ 2`. -/
theorem empiricalBatchFLO_unbiased
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g u : α → β → ℝ)
    (hg : Measurable (Function.uncurry g)) {K : ℕ} (hK : 2 ≤ K)
    (hu : Integrable (fun z : α × β ↦ u z.1 z.2) ρ)
    (hCross : Integrable (fun p : (α × β) × (α × β) ↦
      Real.exp (-u p.1.1 p.1.2 + g p.1.1 p.2.2 - g p.1.1 p.1.2)) (ρ.prod ρ)) :
    ∫ batch : Fin K → α × β, empiricalBatchFLO g u K batch ∂(Measure.pi fun _ : Fin K ↦ ρ) =
      floLowerBound ρ g u := by
  let μK := Measure.pi fun _ : Fin K ↦ ρ
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun batch : Fin K → α × β ↦ empiricalFLO g u K batch i) μK :=
    fun i _ ↦ integrable_empiricalFLO ρ g u K i hu hCross
  have hK_ne : (K : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  change ∫ batch : Fin K → α × β, (1 / (K : ℝ)) * ∑ i : Fin K, empiricalFLO g u K batch i ∂μK =
    floLowerBound ρ g u
  rw [integral_const_mul, integral_finset_sum' μK Finset.univ _ hint,
    Finset.sum_congr rfl fun i _ ↦ empiricalFLO_unbiased ρ g u hg hK i hu hCross,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hK_ne, one_mul]

end EmpiricalFLO

section OptimalityAndTightness

variable {α β : Type*} [MeasurableSpace β]

/-- Inner-optimal auxiliary critic $u_g^*(x, y) = \log \int \exp(g(x, y') - g(x, y)) \,
\mathrm{d}\nu(y')$ maximizing the pointwise `FLO` objective for fixed $g$. -/
noncomputable def optimalFLOAux (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) : ℝ :=
  Real.log (contrastNormalizer ν g x y)

/-- Definitional unfolding of `optimalFLOAux` in terms of `contrastNormalizer`. -/
theorem optimalFLOAux_def (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    optimalFLOAux ν g x y = Real.log (contrastNormalizer ν g x y) := (rfl)

/-- Pointwise evaluation of `optimalFLOAux`. -/
@[simp, grind =]
theorem optimalFLOAux_apply (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    optimalFLOAux ν g x y = Real.log (∫ y', Real.exp (g x y' - g x y) ∂ν) := (rfl)

private lemma floPointwiseObj_optimalFLOAux (ν : Measure β) [IsProbabilityMeasure ν]
    (g : α → β → ℝ) (x : α) (y : β) (hInt : Integrable (fun y' ↦ Real.exp (g x y')) ν) :
    floPointwiseObj ν g (optimalFLOAux ν g) x y =
      -Real.log (contrastNormalizer ν g x y) := by
  have hpos : 0 < contrastNormalizer ν g x y := contrastNormalizer_pos ν g x y hInt
  rw [floPointwiseObj_def, optimalFLOAux_def, Real.exp_neg, Real.exp_log hpos,
    inv_mul_cancel₀ hpos.ne']
  ring

/-- Drift invariance of the inner-optimal auxiliary critic: for $g^*(x, y) = \log r(x, y) + c(x)$
with conditional density ratio $r(x, \cdot)$ integrating to $1$ under $\nu$,
$u_{g^*}(x, y) = -\log r(x, y)$ independently of the drift $c(x)$. -/
theorem optimalFLOAux_of_rnDeriv (ν : Measure β) (r : α → β → ℝ) (c : α → ℝ) (x : α) (y : β)
    (hr_pos : ∀ y', 0 < r x y') (hr_int : ∫ y', r x y' ∂ν = 1) :
    optimalFLOAux ν (fun x' y' ↦ Real.log (r x' y') + c x') x y = -Real.log (r x y) := by
  rw [optimalFLOAux_apply]
  have heq : (fun y' : β ↦ Real.exp ((Real.log (r x y') + c x) - (Real.log (r x y) + c x))) =
      fun y' : β ↦ (r x y)⁻¹ * r x y' := by
    ext y'
    rw [show (Real.log (r x y') + c x) - (Real.log (r x y) + c x) =
      Real.log (r x y') - Real.log (r x y) from by ring, Real.exp_sub,
      Real.exp_log (hr_pos y'), Real.exp_log (hr_pos y), div_eq_inv_mul]
  rw [heq, integral_const_mul, hr_int, mul_one, Real.log_inv]

variable [MeasurableSpace α]

/-- Inner optimality of `optimalFLOAux`: for any fixed $g$, choosing $u = \mathrm{optimalFLOAux}\,
\rho_2\,g$ maximizes `floLowerBound ρ g u`. -/
theorem floLowerBound_le_optimalFLOAux (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ)
    (huInt : Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ)
    (hOptInt : Integrable (fun z : α × β ↦ optimalFLOAux ρ.snd g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) :
    floLowerBound ρ g u ≤ floLowerBound ρ g (optimalFLOAux ρ.snd g) := by
  have hOptIntegrand : Integrable (fun z : α × β ↦
      optimalFLOAux ρ.snd g z.1 z.2 +
        Real.exp (-optimalFLOAux ρ.snd g z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ := by
    have heq : (fun z : α × β ↦ optimalFLOAux ρ.snd g z.1 z.2 +
        Real.exp (-optimalFLOAux ρ.snd g z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) =
        fun z : α × β ↦ optimalFLOAux ρ.snd g z.1 z.2 + 1 := by
      ext z
      have hpos := contrastNormalizer_pos ρ.snd g z.1 z.2 (hExpInt z.1)
      rw [optimalFLOAux_def, Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
    rw [heq]
    exact hOptInt.add (integrable_const 1)
  rw [floLowerBound_eq_integral_floPointwise ρ g u huInt,
    floLowerBound_eq_integral_floPointwise ρ g (optimalFLOAux ρ.snd g) hOptIntegrand]
  refine integral_mono (huInt.neg.add (integrable_const 1))
    (hOptIntegrand.neg.add (integrable_const 1)) fun z ↦ ?_
  rw [floPointwiseObj_optimalFLOAux ρ.snd g z.1 z.2 (hExpInt z.1),
    ← log_div_partition_eq_neg_log_contrastNormalizer ρ.snd g z.1 z.2]
  exact floPointwiseObj_le ρ.snd g u z.1 z.2 (hExpInt z.1)

/-- Profiling out `optimalFLOAux` recovers the exact unnormalized Barber–Agakov (`UBA`) bound:
$\mathrm{floLowerBound}\,\rho\,g\,(\mathrm{optimalFLOAux}\,\rho_2\,g) =
\int g(x, y) \, \mathrm{d}\rho(x, y) - \int \log(\int \exp(g(x, y')) \, \mathrm{d}\rho_2(y')) \,
\mathrm{d}\rho_1(x)$. -/
theorem floLowerBound_optimalFLOAux_eq_uba (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g : α → β → ℝ)
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) :
    floLowerBound ρ g (optimalFLOAux ρ.snd g) =
      ∫ z : α × β, g z.1 z.2 ∂ρ - ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := by
  have hlog_fst : Integrable (fun z : α × β ↦ Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)) ρ :=
    (integrable_map_measure hLogInt.aestronglyMeasurable measurable_fst.aemeasurable).1 hLogInt
  have heq : (fun z : α × β ↦ -(optimalFLOAux ρ.snd g z.1 z.2 +
      Real.exp (-optimalFLOAux ρ.snd g z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2)) =
      fun z : α × β ↦ (g z.1 z.2 - Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)) - 1 := by
    ext z
    have hpos := contrastNormalizer_pos ρ.snd g z.1 z.2 (hExpInt z.1)
    have hZ : 0 < ∫ y', Real.exp (g z.1 y') ∂ρ.snd := integral_exp_pos (hExpInt z.1)
    rw [optimalFLOAux_def, Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne',
      neg_add, ← log_div_partition_eq_neg_log_contrastNormalizer ρ.snd g z.1 z.2,
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  have hsub := integral_sub (hgInt.sub hlog_fst) (integrable_const (1 : ℝ))
  simp only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
  rw [floLowerBound_def, heq, hsub, add_sub_cancel, integral_sub hgInt hlog_fst,
    ← integral_map measurable_fst.aemeasurable hLogInt.aestronglyMeasurable]
  rfl

private lemma ae_snd_integral_rnDeriv_eq_one (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hac : ρ ≪ ρ.fst.prod ρ.snd) :
    ∀ᵐ x ∂ρ.fst, ∫ y' : β, (ρ.rnDeriv (ρ.fst.prod ρ.snd) (x, y')).toReal ∂ρ.snd = 1 := by
  let μProd := ρ.fst.prod ρ.snd
  let rn : α × β → ℝ := fun z ↦ (ρ.rnDeriv μProd z).toReal
  have hrn_int : Integrable rn μProd := Measure.integrable_toReal_rnDeriv
  let gMarg : α → ℝ := fun x ↦ ∫ y' : β, rn (x, y') ∂ρ.snd
  have hgMarg_int : Integrable gMarg ρ.fst := hrn_int.integral_prod_left
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (μ := ρ.fst) (fun _ _ _ ↦ hgMarg_int.integrableOn)
    (fun _ _ _ ↦ (integrable_const (1 : ℝ)).integrableOn) fun A hA _ ↦ ?_
  have h1 : ∫ x in A, gMarg x ∂ρ.fst =
      ∫ x : α, ∫ y' : β, (A ×ˢ Set.univ).indicator rn (x, y') ∂ρ.snd ∂ρ.fst := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
      exact (Set.indicator_of_mem
        (show (x, y') ∈ A ×ˢ Set.univ from ⟨hx, Set.mem_univ y'⟩) rn).symm
    · rw [Set.indicator_of_notMem hx, ← integral_zero (μ := ρ.snd) (G := ℝ)]
      refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
      exact (Set.indicator_of_notMem
        (show (x, y') ∉ A ×ˢ Set.univ from fun h ↦ hx h.1) rn).symm
  have h2 : ∫ x : α, ∫ y' : β, (A ×ˢ Set.univ).indicator rn (x, y') ∂ρ.snd ∂ρ.fst =
      ∫ z in A ×ˢ Set.univ, rn z ∂μProd := by
    rw [← integral_prod _ (hrn_int.indicator (hA.prod MeasurableSet.univ)),
      integral_indicator (hA.prod MeasurableSet.univ)]
  have h3 : ∫ z in A ×ˢ Set.univ, rn z ∂μProd = ρ.real (A ×ˢ Set.univ) :=
    Measure.setIntegral_toReal_rnDeriv hac (A ×ˢ Set.univ)
  have h4 : ρ.real (A ×ˢ Set.univ) = ∫ x in A, (1 : ℝ) ∂ρ.fst := by
    have hpre : (A ×ˢ Set.univ : Set (α × β)) = Prod.fst ⁻¹' A := by ext z; simp
    rw [hpre, Measure.real_def, ← Measure.fst_apply hA, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  exact h1.trans (h2.trans (h3.trans h4))

/-- Tightness of the `FLO` bound in terms of the Radon–Nikodym derivative $r(x, y) =
\frac{\mathrm{d}\rho}{\mathrm{d}(\rho_1 \otimes \rho_2)}(x, y)$: for any drift function
$c : \alpha \to \mathbb{R}$, setting $g^*(x, y) = \log r(x, y) + c(x)$ and
$u^*(x, y) = -\log r(x, y)$ attains $\mathrm{floLowerBound}\,\rho\,g^*\,u^* =
(I(\rho)).\mathrm{toReal}$. -/
theorem floLowerBound_eq_toReal_mutualInfo_of_rnDeriv (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] {r : α → β → ℝ} (hr_pos : ∀ x y, 0 < r x y)
    (hr_ae : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), r z.1 z.2 = (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal)
    (c : α → ℝ) (hfin : mutualInfo ρ ≠ ⊤) :
    floLowerBound ρ (fun x y ↦ Real.log (r x y) + c x) (fun x y ↦ -Real.log (r x y)) =
      (mutualInfo ρ).toReal := by
  let μProd := ρ.fst.prod ρ.snd
  rw [mutualInfo_def] at hfin ⊢
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hfin
  have hkl_eq : (klDiv ρ μProd).toReal = ∫ z, llr ρ μProd z ∂ρ := by
    rw [klDiv_of_ac_of_integrable hac hllr, probReal_univ, probReal_univ, add_sub_cancel_right,
      ENNReal.toReal_ofReal]
    have hnn := integral_llr_add_sub_measure_univ_nonneg hac hllr
    simpa [probReal_univ] using hnn
  have hllr_eq : (fun z : α × β ↦ Real.log (r z.1 z.2)) =ᵐ[ρ] llr ρ μProd := by
    filter_upwards [hac.ae_le hr_ae] with z hz
    rw [llr_def, hz]
  have hlog_int : Integrable (fun z : α × β ↦ Real.log (r z.1 z.2)) ρ :=
    (integrable_congr hllr_eq).2 hllr
  have hmarg_fst : ∀ᵐ x ∂ρ.fst, ∫ y' : β, r x y' ∂ρ.snd = 1 := by
    filter_upwards [ae_snd_integral_rnDeriv_eq_one ρ hac,
      Measure.ae_ae_of_ae_prod hr_ae] with x hx_one hx_eq
    rw [integral_congr_ae hx_eq, hx_one]
  have hmarg_ρ : ∀ᵐ z ∂ρ, ∫ y' : β, r z.1 y' ∂ρ.snd = 1 :=
    ae_of_ae_map measurable_fst.aemeasurable hmarg_fst
  have hintegrand_eq : (fun z : α × β ↦
      -((-Real.log (r z.1 z.2)) + Real.exp (-(-Real.log (r z.1 z.2))) *
        contrastNormalizer ρ.snd (fun x y ↦ Real.log (r x y) + c x) z.1 z.2)) =ᵐ[ρ]
      fun z : α × β ↦ Real.log (r z.1 z.2) - 1 := by
    filter_upwards [hmarg_ρ] with z hz
    have hnorm : contrastNormalizer ρ.snd (fun x y ↦ Real.log (r x y) + c x) z.1 z.2 =
        (r z.1 z.2)⁻¹ := by
      rw [contrastNormalizer_apply]
      have heq : (fun y' : β ↦
          Real.exp ((Real.log (r z.1 y') + c z.1) - (Real.log (r z.1 z.2) + c z.1))) =
          fun y' : β ↦ (r z.1 z.2)⁻¹ * r z.1 y' := by
        ext y'
        rw [show (Real.log (r z.1 y') + c z.1) - (Real.log (r z.1 z.2) + c z.1) =
          Real.log (r z.1 y') - Real.log (r z.1 z.2) from by ring, Real.exp_sub,
          Real.exp_log (hr_pos z.1 y'), Real.exp_log (hr_pos z.1 z.2), div_eq_inv_mul]
      rw [heq, integral_const_mul, hz, mul_one]
    rw [hnorm, neg_neg, Real.exp_log (hr_pos z.1 z.2), mul_inv_cancel₀ (hr_pos z.1 z.2).ne']
    ring
  rw [floLowerBound_def, integral_congr_ae hintegrand_eq,
    integral_sub hlog_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    one_mul, add_sub_cancel, integral_congr_ae hllr_eq, hkl_eq]

/-- Tightness of the `FLO` bound for dominated joint densities: if $\rho$ has positive joint
density $p(x, y)$ with respect to a product $\sigma$-finite measure $\mu_X \otimes \mu_Y$ with
marginal densities $p_X(x), p_Y(y) > 0$, then choosing $g^*(x, y) = \log(p(x, y) / p_Y(y)) + c(x)$
and $u^*(x, y) = -\log(p(x, y) / (p_X(x) p_Y(y)))$ attains
$\mathrm{floLowerBound}\,\rho\,g^*\,u^* = (I(\rho)).\mathrm{toReal}$. -/
theorem floLowerBound_eq_toReal_mutualInfo_of_density
    (μX : Measure α) (μY : Measure β) [SigmaFinite μX] [SigmaFinite μY]
    (p : α → β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (hp_meas : Measurable (Function.uncurry p))
    (hp_pos : ∀ x y, 0 < p x y) (hpX_pos : ∀ x, 0 < pX x) (hpY_pos : ∀ y, 0 < pY y)
    (hpX_eq : ∀ x, ∫ y, p x y ∂μY = pX x) (hpY_eq : ∀ y, ∫ x, p x y ∂μX = pY y)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : ρ = (μX.prod μY).withDensity fun z : α × β ↦ ENNReal.ofReal (p z.1 z.2))
    (c : α → ℝ) (hfin : mutualInfo ρ ≠ ⊤) :
    floLowerBound ρ (fun x y ↦ Real.log (p x y / pY y) + c x)
        (fun x y ↦ -Real.log (p x y / (pX x * pY y))) =
      (mutualInfo ρ).toReal := by
  have hpX_meas : Measurable pX := by
    rw [show pX = fun x ↦ ∫ y, p x y ∂μY from funext fun x ↦ (hpX_eq x).symm]
    exact (StronglyMeasurable.integral_prod_right hp_meas.stronglyMeasurable).measurable
  have hpY_meas : Measurable pY := by
    rw [show pY = fun y ↦ ∫ x, p x y ∂μX from funext fun y ↦ (hpY_eq y).symm]
    exact (StronglyMeasurable.integral_prod_left hp_meas.stronglyMeasurable).measurable
  have hp_y_int : ∀ x, Integrable (fun y ↦ p x y) μY := fun x ↦
    by_contra fun h ↦ (hpX_pos x).ne' (by rw [← hpX_eq x, integral_undef h])
  have hp_x_int : ∀ y, Integrable (fun x ↦ p x y) μX := fun y ↦
    by_contra fun h ↦ (hpY_pos y).ne' (by rw [← hpY_eq y, integral_undef h])
  have hfst_eq : ρ.fst = μX.withDensity fun x ↦ ENNReal.ofReal (pX x) := by
    ext s hs
    rw [Measure.fst_apply hs, hρ, withDensity_apply _ (measurable_fst hs),
      ← lintegral_indicator (measurable_fst hs),
      lintegral_prod (fun z : α × β ↦ (Prod.fst ⁻¹' s).indicator
        (fun z ↦ ENNReal.ofReal (p z.1 z.2)) z)
        ((hp_meas.ennreal_ofReal).indicator (measurable_fst hs)).aemeasurable,
      withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have hind : (fun y ↦ (Prod.fst ⁻¹' s).indicator
          (fun z ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) = fun y ↦ ENNReal.ofReal (p x y) :=
        funext fun y ↦ Set.indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' s from hx)
          (fun z : α × β ↦ ENNReal.ofReal (p z.1 z.2))
      dsimp only
      rw [hind, ← ofReal_integral_eq_lintegral_ofReal (hp_y_int x)
        (ae_of_all _ fun y ↦ (hp_pos x y).le), hpX_eq x]
    · rw [Set.indicator_of_notMem hx]
      have hind : (fun y ↦ (Prod.fst ⁻¹' s).indicator
          (fun z ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) = fun _ ↦ 0 :=
        funext fun y ↦ Set.indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' s from hx)
          (fun z : α × β ↦ ENNReal.ofReal (p z.1 z.2))
      dsimp only
      rw [hind, lintegral_zero]
  have hsnd_eq : ρ.snd = μY.withDensity fun y ↦ ENNReal.ofReal (pY y) := by
    ext t ht
    rw [Measure.snd_apply ht, hρ, withDensity_apply _ (measurable_snd ht),
      ← lintegral_indicator (measurable_snd ht),
      lintegral_prod_symm (fun z : α × β ↦ (Prod.snd ⁻¹' t).indicator
        (fun z ↦ ENNReal.ofReal (p z.1 z.2)) z)
        ((hp_meas.ennreal_ofReal).indicator (measurable_snd ht)).aemeasurable,
      withDensity_apply _ ht, ← lintegral_indicator ht]
    refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ t
    · rw [Set.indicator_of_mem hy]
      have hind : (fun x ↦ (Prod.snd ⁻¹' t).indicator
          (fun z ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) = fun x ↦ ENNReal.ofReal (p x y) :=
        funext fun x ↦ Set.indicator_of_mem (show (x, y) ∈ Prod.snd ⁻¹' t from hy)
          (fun z : α × β ↦ ENNReal.ofReal (p z.1 z.2))
      dsimp only
      rw [hind, ← ofReal_integral_eq_lintegral_ofReal (hp_x_int y)
        (ae_of_all _ fun x ↦ (hp_pos x y).le), hpY_eq y]
    · rw [Set.indicator_of_notMem hy]
      have hind : (fun x ↦ (Prod.snd ⁻¹' t).indicator
          (fun z ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) = fun _ ↦ 0 :=
        funext fun x ↦ Set.indicator_of_notMem (show (x, y) ∉ Prod.snd ⁻¹' t from hy)
          (fun z : α × β ↦ ENNReal.ofReal (p z.1 z.2))
      dsimp only
      rw [hind, lintegral_zero]
  have hprod_eq : ρ.fst.prod ρ.snd =
      (μX.prod μY).withDensity fun z : α × β ↦ ENNReal.ofReal (pX z.1 * pY z.2) := by
    rw [hfst_eq, hsnd_eq]
    have hsf1 : SigmaFinite (μX.withDensity fun x ↦ ENNReal.ofReal (pX x)) :=
      hfst_eq ▸ inferInstance
    have hsf2 : SigmaFinite (μY.withDensity fun y ↦ ENNReal.ofReal (pY y)) :=
      hsnd_eq ▸ inferInstance
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht),
      withDensity_apply _ hs, withDensity_apply _ ht,
      ← lintegral_indicator hs, ← lintegral_indicator ht,
      lintegral_prod (fun z : α × β ↦ (s ×ˢ t).indicator
        (fun z ↦ ENNReal.ofReal (pX z.1 * pY z.2)) z)
        (((hpX_meas.comp measurable_fst).mul
          (hpY_meas.comp measurable_snd)).ennreal_ofReal.indicator (hs.prod ht)).aemeasurable]
    have h1 : ∀ x : α, ∫⁻ y : β,
        (s ×ˢ t).indicator (fun z : α × β ↦ ENNReal.ofReal (pX z.1 * pY z.2)) (x, y) ∂μY =
        (s.indicator (fun x ↦ ENNReal.ofReal (pX x)) x) *
          ∫⁻ y : β, t.indicator (fun y ↦ ENNReal.ofReal (pY y)) y ∂μY := fun x ↦ by
      rw [← lintegral_const_mul _ (hpY_meas.ennreal_ofReal.indicator ht)]
      refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;>
        simp [hx, hy, ENNReal.ofReal_mul (hpX_pos x).le]
    simp_rw [h1]
    rw [lintegral_mul_const _ (hpX_meas.ennreal_ofReal.indicator hs)]
  let r : α → β → ℝ := fun x y ↦ p x y / (pX x * pY y)
  have hr_pos : ∀ x y, 0 < r x y := fun x y ↦
    div_pos (hp_pos x y) (mul_pos (hpX_pos x) (hpY_pos y))
  have hr_meas : Measurable (Function.uncurry r) :=
    hp_meas.div ((hpX_meas.comp measurable_fst).mul (hpY_meas.comp measurable_snd))
  have hρ_wd : ρ = (ρ.fst.prod ρ.snd).withDensity fun z : α × β ↦ ENNReal.ofReal (r z.1 z.2) := by
    have hwd := withDensity_mul (μX.prod μY)
      ((hpX_meas.comp measurable_fst).mul (hpY_meas.comp measurable_snd)).ennreal_ofReal
      hr_meas.ennreal_ofReal
    have hfn : (fun z : α × β ↦ ENNReal.ofReal (p z.1 z.2)) =
        (fun z : α × β ↦ ENNReal.ofReal (pX z.1 * pY z.2)) *
          (fun z : α × β ↦ ENNReal.ofReal (r z.1 z.2)) := by
      ext z
      simp only [Pi.mul_apply, r]
      rw [← ENNReal.ofReal_mul (mul_pos (hpX_pos z.1) (hpY_pos z.2)).le,
        mul_div_cancel₀ _ (mul_pos (hpX_pos z.1) (hpY_pos z.2)).ne']
    rw [hprod_eq, hρ, hfn]
    exact hwd
  have hr_ae : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), r z.1 z.2 = (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal := by
    filter_upwards [Measure.rnDeriv_withDensity (ρ.fst.prod ρ.snd) hr_meas.ennreal_ofReal]
      with z hz
    dsimp only [Function.uncurry] at hz
    rw [← hρ_wd] at hz
    rw [hz, ENNReal.toReal_ofReal (hr_pos z.1 z.2).le]
  have hthm := floLowerBound_eq_toReal_mutualInfo_of_rnDeriv ρ hr_pos hr_ae
    (fun x ↦ c x + Real.log (pX x)) hfin
  have hg_eq : (fun x y ↦ Real.log (r x y) + (c x + Real.log (pX x))) =
      fun x y ↦ Real.log (p x y / pY y) + c x := by
    ext x y
    have hdiv : r x y = (p x y / pY y) / pX x := by
      simp only [r]
      field_simp [(hpX_pos x).ne', (hpY_pos y).ne']
    rw [hdiv, Real.log_div (div_pos (hp_pos x y) (hpY_pos y)).ne' (hpX_pos x).ne']
    ring
  rwa [hg_eq] at hthm

private lemma flo_integrable_of_bounded_critic (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) {C : ℝ}
    (hC : ∀ x y, |g x y| ≤ C) :
    Integrable (fun z : α × β ↦ g z.1 z.2) ρ ∧
    (∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) ∧
    (∀ x, |Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)| ≤ C) ∧
    Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst ∧
    Measurable (fun z : α × β ↦ contrastNormalizer ρ.snd g z.1 z.2) ∧
    (∀ z : α × β, ‖contrastNormalizer ρ.snd g z.1 z.2‖ ≤ Real.exp (2 * C)) := by
  have hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ :=
    .of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact hC z.1 z.2)
  have hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd := fun x ↦
    .of_bound (hg.comp (measurable_const.prodMk measurable_id)).exp.aestronglyMeasurable
      (Real.exp C) (ae_of_all _ fun y' ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (le_of_abs_le (hC x y')))
  have hZ_meas : Measurable (fun x : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) :=
    (StronglyMeasurable.integral_prod_right hg.exp.stronglyMeasurable).measurable
  have hZ_bd : ∀ x, |Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)| ≤ C := fun x ↦ by
    have hlo : Real.exp (-C) ≤ ∫ y', Real.exp (g x y') ∂ρ.snd := by
      calc Real.exp (-C) = ∫ _y' : β, Real.exp (-C) ∂ρ.snd := by simp
        _ ≤ ∫ y', Real.exp (g x y') ∂ρ.snd := integral_mono (integrable_const _) (hExpInt x)
            fun y' ↦ Real.exp_le_exp.2 (abs_le.mp (hC x y')).1
    have hhi : ∫ y', Real.exp (g x y') ∂ρ.snd ≤ Real.exp C := by
      calc ∫ y', Real.exp (g x y') ∂ρ.snd
          ≤ ∫ _y' : β, Real.exp C ∂ρ.snd := integral_mono (hExpInt x) (integrable_const _)
              fun y' ↦ Real.exp_le_exp.2 (le_of_abs_le (hC x y'))
        _ = Real.exp C := by simp
    exact abs_le.2 ⟨by calc -C = Real.log (Real.exp (-C)) := (Real.log_exp _).symm
      _ ≤ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) := Real.log_le_log (Real.exp_pos _) hlo,
      by calc Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)
          ≤ Real.log (Real.exp C) := Real.log_le_log (integral_exp_pos (hExpInt x)) hhi
        _ = C := Real.log_exp _⟩
  have hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst :=
    .of_bound hZ_meas.log.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hZ_bd x)
  have hNorm_meas : Measurable (fun z : α × β ↦ contrastNormalizer ρ.snd g z.1 z.2) := by
    rw [show (fun z : α × β ↦ contrastNormalizer ρ.snd g z.1 z.2) =
        fun z : α × β ↦ (∫ y', Real.exp (g z.1 y') ∂ρ.snd) / Real.exp (g z.1 z.2) from
      funext fun z ↦ contrastNormalizer_eq_div ρ.snd g z.1 z.2]
    exact (hZ_meas.comp measurable_fst).div hg.exp
  have hNorm_bd : ∀ z : α × β, ‖contrastNormalizer ρ.snd g z.1 z.2‖ ≤ Real.exp (2 * C) :=
    fun z ↦ by
      rw [contrastNormalizer_apply,
        Real.norm_of_nonneg (integral_nonneg fun y' ↦ (Real.exp_pos _).le)]
      calc ∫ y', Real.exp (g z.1 y' - g z.1 z.2) ∂ρ.snd
          ≤ ∫ _y' : β, Real.exp (2 * C) ∂ρ.snd := by
            refine integral_mono ?_ (integrable_const _) fun y' ↦ Real.exp_le_exp.2 ?_
            · exact ((hExpInt z.1).div_const _).congr (ae_of_all _ fun y' ↦
                (Real.exp_sub _ _).symm)
            · linarith [le_abs_self (g z.1 y'), neg_le_abs (g z.1 z.2), hC z.1 y', hC z.1 z.2]
        _ = Real.exp (2 * C) := by simp
  exact ⟨hgInt, hExpInt, hZ_bd, hLogInt, hNorm_meas, hNorm_bd⟩

private lemma flo_cross_integrable_of_bounded (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {g u : α → β → ℝ} (hg : Measurable (Function.uncurry g))
    (hu : Measurable (Function.uncurry u)) {C D : ℝ}
    (hC : ∀ x y, |g x y| ≤ C) (hD : ∀ x y, |u x y| ≤ D) :
    Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ := by
  obtain ⟨_, _, _, _, hNorm_meas, hNorm_bd⟩ := flo_integrable_of_bounded_critic ρ hg hC
  refine .of_bound (hu.add (hu.neg.exp.mul hNorm_meas)).aestronglyMeasurable
    (D + Real.exp D * Real.exp (2 * C)) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have h2 : |Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2| ≤
      Real.exp D * Real.exp (2 * C) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
    exact mul_le_mul (Real.exp_le_exp.2 (neg_le.mp (abs_le.mp (hD z.1 z.2)).1))
      (hNorm_bd z) (norm_nonneg _) (Real.exp_pos _).le
  exact (abs_add_le _ _).trans (add_le_add (hD z.1 z.2) h2)

/-- General variational tightness of `FLO`: for any joint probability measure `ρ` on `α × β`, the
supremum of `ENNReal.ofReal (floLowerBound ρ g u)` over all bounded measurable critics `g, u`
equals `mutualInfo ρ`. -/
theorem iSup_floLowerBound_eq_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    (⨆ (g : α → β → ℝ) (_ : Measurable (Function.uncurry g)) (_ : ∃ C, ∀ x y, |g x y| ≤ C)
       (u : α → β → ℝ) (_ : Measurable (Function.uncurry u)) (_ : ∃ D, ∀ x y, |u x y| ≤ D),
       ENNReal.ofReal (floLowerBound ρ g u)) = mutualInfo ρ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦
      iSup₂_le fun u hu ↦ iSup_le fun ⟨D, hD⟩ ↦ ?_
    obtain ⟨hgInt, hExpInt, _, hLogInt, _, _⟩ := flo_integrable_of_bounded_critic ρ hg hC
    exact ofReal_floLowerBound_le_mutualInfo ρ g u hg
      (flo_cross_integrable_of_bounded ρ hg hu hC hD) hgInt hExpInt hLogInt
  · rw [mutualInfo_def, TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
    refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
    let g : α → β → ℝ := fun x y ↦ f (x, y)
    have hg : Measurable (Function.uncurry g) := hf
    have hgC : ∃ C', ∀ x y, |g x y| ≤ C' := ⟨C, fun x y ↦ hC (x, y)⟩
    obtain ⟨hgInt, hExpInt, hZ_bd, hLogInt, _, _⟩ :=
      flo_integrable_of_bounded_critic ρ hg (fun x y ↦ hC (x, y))
    let Z : α → ℝ := fun x ↦ ∫ y', Real.exp (g x y') ∂ρ.snd
    have hZ_pos : ∀ x, 0 < Z x := fun x ↦ integral_exp_pos (hExpInt x)
    have hZ_meas : Measurable Z :=
      (StronglyMeasurable.integral_prod_right hf.exp.stronglyMeasurable).measurable
    let u : α → β → ℝ := optimalFLOAux ρ.snd g
    have hu_eq : ∀ x y, u x y = Real.log (Z x) - g x y := fun x y ↦ by
      dsimp only [u]
      rw [optimalFLOAux_def, ← neg_neg (Real.log (contrastNormalizer ρ.snd g x y)),
        ← log_div_partition_eq_neg_log_contrastNormalizer ρ.snd g x y,
        Real.log_div (Real.exp_pos _).ne' (hZ_pos x).ne', Real.log_exp]
      ring
    have hu : Measurable (Function.uncurry u) := by
      rw [show Function.uncurry u = fun z : α × β ↦ Real.log (Z z.1) - f z from
        funext fun z ↦ hu_eq z.1 z.2]
      exact (hZ_meas.log.comp measurable_fst).sub hf
    have huD : ∃ D, ∀ x y, |u x y| ≤ D := ⟨C + C, fun x y ↦ by
      rw [hu_eq x y]
      exact (abs_sub _ _).trans (add_le_add (hZ_bd x) (hC (x, y)))⟩
    have hZ_int : Integrable Z ρ.fst :=
      .of_bound hZ_meas.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hZ_pos x).le]
        calc Z x ≤ ∫ _y' : β, Real.exp C ∂ρ.snd :=
              integral_mono (hExpInt x) (integrable_const _)
                fun y' ↦ Real.exp_le_exp.2 (le_of_abs_le (hC (x, y')))
          _ = Real.exp C := by simp)
    have hexp_f : Integrable (fun z : α × β ↦ Real.exp (f z)) (ρ.fst.prod ρ.snd) :=
      .of_bound hf.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (le_of_abs_le (hC z)))
    have hexp_prod : ∫ z : α × β, Real.exp (f z) ∂(ρ.fst.prod ρ.snd) =
        ∫ x : α, Z x ∂ρ.fst := integral_prod _ hexp_f
    have hM_pos : 0 < ∫ x : α, Z x ∂ρ.fst := by
      rw [← hexp_prod]
      exact integral_exp_pos hexp_f
    have hjensen : ∫ x : α, Real.log (Z x) ∂ρ.fst ≤
        Real.log (∫ z : α × β, Real.exp (f z) ∂(ρ.fst.prod ρ.snd)) := by
      rw [hexp_prod]
      set M := ∫ x : α, Z x ∂ρ.fst
      have hsub : ∀ x : α, Real.log (Z x) - Real.log M ≤ Z x / M - 1 := fun x ↦ by
        rw [← Real.log_div (hZ_pos x).ne' hM_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (hZ_pos x) hM_pos)
      have hmono := integral_mono (hLogInt.sub (integrable_const (Real.log M)))
        ((hZ_int.div_const M).sub (integrable_const (1 : ℝ))) hsub
      have h1 := integral_sub hLogInt (integrable_const (Real.log M))
      have h2 := integral_sub (hZ_int.div_const M) (integrable_const (1 : ℝ))
      have hmono1 : (∫ x : α, Real.log (Z x) ∂ρ.fst) - ∫ _ : α, Real.log M ∂ρ.fst ≤
          (∫ x : α, Z x / M ∂ρ.fst) - ∫ _ : α, (1 : ℝ) ∂ρ.fst := by
        rw [← h1, ← h2]
        exact hmono
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div] at hmono1
      have hMM : (∫ x : α, Z x ∂ρ.fst) / M = 1 := div_self hM_pos.ne'
      linarith
    have hdv_le : ∫ z : α × β, f z ∂ρ -
        Real.log (∫ z : α × β, Real.exp (f z) ∂(ρ.fst.prod ρ.snd)) ≤
        floLowerBound ρ g u := by
      rw [floLowerBound_optimalFLOAux_eq_uba ρ g hgInt hExpInt hLogInt]
      linarith
    exact (ENNReal.ofReal_le_ofReal hdv_le).trans
      (le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hgC
        (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le huD le_rfl))))))

/-- Pointwise mutual information recovery for optimal `FLO` critics: when $I(\rho) < \infty$ and
`(g*, u_{g*})` with `u_{g*} = optimalFLOAux ρ.snd g*` attains `(mutualInfo ρ).toReal`, the mutual
information equals $\int -u_{g^*}(x, y) \, \mathrm{d}\rho(x, y)$. -/
theorem toReal_mutualInfo_eq_integral_neg_optimalFLOAux (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (gStar : α → β → ℝ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (gStar x y')) ρ.snd)
    (hOptInt : Integrable (fun z : α × β ↦ optimalFLOAux ρ.snd gStar z.1 z.2) ρ)
    (hfin : mutualInfo ρ ≠ ⊤)
    (htight : floLowerBound ρ gStar (optimalFLOAux ρ.snd gStar) = (mutualInfo ρ).toReal) :
    (mutualInfo ρ).toReal = ∫ z : α × β, -optimalFLOAux ρ.snd gStar z.1 z.2 ∂ρ := by
  have heq : (fun z : α × β ↦ -(optimalFLOAux ρ.snd gStar z.1 z.2 +
      Real.exp (-optimalFLOAux ρ.snd gStar z.1 z.2) *
        contrastNormalizer ρ.snd gStar z.1 z.2)) =
      fun z : α × β ↦ -optimalFLOAux ρ.snd gStar z.1 z.2 - 1 := by
    ext z
    have hpos := contrastNormalizer_pos ρ.snd gStar z.1 z.2 (hExpInt z.1)
    rw [optimalFLOAux_def, Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
    ring
  have heta :
      (∫ z : α × β, (-optimalFLOAux ρ.snd gStar z.1 z.2 - 1) ∂ρ) =
      (∫ z : α × β, -optimalFLOAux ρ.snd gStar z.1 z.2 ∂ρ) - 1 := by
    have h := integral_sub hOptInt.neg (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    exact h
  have hflo : floLowerBound ρ gStar (optimalFLOAux ρ.snd gStar) =
      ∫ z : α × β, -optimalFLOAux ρ.snd gStar z.1 z.2 ∂ρ := by
    rw [floLowerBound_def, heq, heta]
    ring
  have hmi : mutualInfo ρ =
      ENNReal.ofReal (∫ z : α × β, -optimalFLOAux ρ.snd gStar z.1 z.2 ∂ρ) := by
    rw [← ENNReal.ofReal_toReal hfin, ← htight, hflo]
  have hnonneg : 0 ≤ ∫ z : α × β, -optimalFLOAux ρ.snd gStar z.1 z.2 ∂ρ := by
    rw [← hflo, htight]
    exact ENNReal.toReal_nonneg
  rw [hmi, ENNReal.toReal_ofReal hnonneg]

/-- General pointwise mutual information recovery: for ANY pair of critics `(g*, u*)` attaining
`floLowerBound ρ g* u* = (mutualInfo ρ).toReal`, we have
`(mutualInfo ρ).toReal = ∫ -u*(x, y) \, \mathrm{d}\rho(x, y)`. -/
theorem toReal_mutualInfo_eq_integral_neg_of_tight (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (gStar uStar : α → β → ℝ)
    (hg : Measurable (Function.uncurry gStar))
    (huInt : Integrable (fun z : α × β ↦ uStar z.1 z.2) ρ)
    (hCrossInt : Integrable (fun z : α × β ↦
      Real.exp (-uStar z.1 z.2) * contrastNormalizer ρ.snd gStar z.1 z.2) ρ)
    (hgInt : Integrable (fun z : α × β ↦ gStar z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (gStar x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (gStar x y') ∂ρ.snd)) ρ.fst)
    (hfin : mutualInfo ρ ≠ ⊤)
    (htight : floLowerBound ρ gStar uStar = (mutualInfo ρ).toReal) :
    (mutualInfo ρ).toReal = ∫ z : α × β, -uStar z.1 z.2 ∂ρ := by
  have h1 := floLowerBound_le_uba ρ gStar uStar (huInt.add hCrossInt) hgInt hExpInt hLogInt
  have h2 : ∫ z : α × β, gStar z.1 z.2 ∂ρ -
      ∫ x : α, Real.log (∫ y', Real.exp (gStar x y') ∂ρ.snd) ∂ρ.fst ≤ (mutualInfo ρ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (ofReal_uba_le_mutualInfo ρ gStar hg hgInt hExpInt hLogInt)
  have h_uba_eq : floLowerBound ρ gStar uStar =
      ∫ z : α × β, gStar z.1 z.2 ∂ρ -
        ∫ x : α, Real.log (∫ y', Real.exp (gStar x y') ∂ρ.snd) ∂ρ.fst :=
    le_antisymm h1 (htight ▸ h2)
  have hlog_fst : Integrable
      (fun z : α × β ↦ Real.log (∫ y', Real.exp (gStar z.1 y') ∂ρ.snd)) ρ :=
    (integrable_map_measure hLogInt.aestronglyMeasurable measurable_fst.aemeasurable).1 hLogInt
  have hsub_int : Integrable
      (fun z : α × β ↦ gStar z.1 z.2 - Real.log (∫ y', Real.exp (gStar z.1 y') ∂ρ.snd)) ρ :=
    hgInt.sub hlog_fst
  have hobj_int : Integrable (fun z : α × β ↦ floPointwiseObj ρ.snd gStar uStar z.1 z.2) ρ :=
    (huInt.add hCrossInt).neg.add (integrable_const 1)
  let diff : α × β → ℝ := fun z ↦
    (gStar z.1 z.2 - Real.log (∫ y', Real.exp (gStar z.1 y') ∂ρ.snd)) -
      floPointwiseObj ρ.snd gStar uStar z.1 z.2
  have hdiff_nn : 0 ≤ᵐ[ρ] diff := ae_of_all _ fun z ↦ by
    have hZ : 0 < ∫ y', Real.exp (gStar z.1 y') ∂ρ.snd := integral_exp_pos (hExpInt z.1)
    have hle := floPointwiseObj_le ρ.snd gStar uStar z.1 z.2 (hExpInt z.1)
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle
    exact sub_nonneg.mpr hle
  have hdiff_zero : ∫ z : α × β, diff z ∂ρ = 0 := by
    have h12 := integral_sub hsub_int hobj_int
    have hfst_int :
        ∫ z : α × β, Real.log (∫ y', Real.exp (gStar z.1 y') ∂ρ.snd) ∂ρ =
        ∫ x : α, Real.log (∫ y', Real.exp (gStar x y') ∂ρ.snd) ∂ρ.fst :=
      (integral_map measurable_fst.aemeasurable hLogInt.aestronglyMeasurable).symm
    rw [h12, integral_sub hgInt hlog_fst, hfst_int,
      ← floLowerBound_eq_integral_floPointwise ρ gStar uStar (huInt.add hCrossInt),
      h_uba_eq, sub_self]
  have hae_diff : ∀ᵐ z ∂ρ, diff z = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hsub_int.sub hobj_int)).1 hdiff_zero
  have hae_u : ∀ᵐ z ∂ρ, uStar z.1 z.2 = Real.log (contrastNormalizer ρ.snd gStar z.1 z.2) := by
    filter_upwards [hae_diff] with z hz
    have hZ : 0 < ∫ y', Real.exp (gStar z.1 y') ∂ρ.snd := integral_exp_pos (hExpInt z.1)
    have hpt_eq : floPointwiseObj ρ.snd gStar uStar z.1 z.2 =
        Real.log (Real.exp (gStar z.1 z.2) / ∫ y', Real.exp (gStar z.1 y') ∂ρ.snd) := by
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      exact (sub_eq_zero.mp hz).symm
    exact (floPointwiseObj_eq_iff ρ.snd gStar uStar z.1 z.2 (hExpInt z.1)).1 hpt_eq
  have hae_integrand : (fun z : α × β ↦ -(uStar z.1 z.2 +
      Real.exp (-uStar z.1 z.2) * contrastNormalizer ρ.snd gStar z.1 z.2)) =ᵐ[ρ]
      fun z : α × β ↦ -uStar z.1 z.2 - 1 := by
    filter_upwards [hae_u] with z hz
    have hpos := contrastNormalizer_pos ρ.snd gStar z.1 z.2 (hExpInt z.1)
    rw [hz, Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
    ring
  have heta : (∫ z : α × β, (-uStar z.1 z.2 - 1) ∂ρ) =
      (∫ z : α × β, -uStar z.1 z.2 ∂ρ) - 1 := by
    have h := integral_sub huInt.neg (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    exact h
  rw [← htight, floLowerBound_def, integral_congr_ae hae_integrand, heta]
  ring

end OptimalityAndTightness

section SharedAndBilinearCritics

variable {α β : Type*}

/-- Shared-head dual-critic parameterization splitting a two-headed function
$f : \alpha \times \beta \to \mathbb{R} \times \mathbb{R}$ into the auxiliary critic
$u(x, y) = (f(x, y))_1$ and the contrast critic $g(x, y) = (f(x, y))_2$. -/
def sharedHeadCritic (f : α × β → ℝ × ℝ) : (α → β → ℝ) × (α → β → ℝ) :=
  (fun x y ↦ (f (x, y)).1, fun x y ↦ (f (x, y)).2)

/-- Definitional unfolding of `sharedHeadCritic`. -/
theorem sharedHeadCritic_def (f : α × β → ℝ × ℝ) :
    sharedHeadCritic f = (fun x y ↦ (f (x, y)).1, fun x y ↦ (f (x, y)).2) := (rfl)

/-- First output head of `sharedHeadCritic` (the auxiliary critic $u$). -/
@[simp, grind =]
theorem sharedHeadCritic_fst_apply (f : α × β → ℝ × ℝ) (x : α) (y : β) :
    (sharedHeadCritic f).1 x y = (f (x, y)).1 := (rfl)

/-- Second output head of `sharedHeadCritic` (the contrast critic $g$). -/
@[simp, grind =]
theorem sharedHeadCritic_snd_apply (f : α × β → ℝ × ℝ) (x : α) (y : β) :
    (sharedHeadCritic f).2 x y = (f (x, y)).2 := (rfl)

/-- The `FLO` objective evaluated on a bounded measurable two-headed shared network
`sharedHeadCritic f` lower-bounds `mutualInfo ρ`. -/
theorem ofReal_floLowerBound_sharedHeadCritic_le_mutualInfo
    [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (f : α × β → ℝ × ℝ) (hf : Measurable f)
    (hfC : ∃ C, ∀ z, max |(f z).1| |(f z).2| ≤ C) :
    ENNReal.ofReal (floLowerBound ρ (sharedHeadCritic f).2 (sharedHeadCritic f).1) ≤
      mutualInfo ρ := by
  obtain ⟨C, hC⟩ := hfC
  have hg_meas : Measurable (Function.uncurry (sharedHeadCritic f).2) :=
    continuous_snd.measurable.comp hf
  have hu_meas : Measurable (Function.uncurry (sharedHeadCritic f).1) :=
    continuous_fst.measurable.comp hf
  have hg_bd : ∀ x y, |(sharedHeadCritic f).2 x y| ≤ C :=
    fun x y ↦ (le_max_right _ _).trans (hC (x, y))
  have hu_bd : ∀ x y, |(sharedHeadCritic f).1 x y| ≤ C :=
    fun x y ↦ (le_max_left _ _).trans (hC (x, y))
  refine le_trans ?_ (iSup_floLowerBound_eq_mutualInfo ρ).le
  exact le_iSup_of_le (sharedHeadCritic f).2 (le_iSup_of_le hg_meas
    (le_iSup_of_le ⟨C, hg_bd⟩ (le_iSup_of_le (sharedHeadCritic f).1
      (le_iSup_of_le hu_meas (le_iSup_of_le ⟨C, hu_bd⟩ le_rfl)))))

/-- Bilinear unit-sphere critic $g(x, y) = \tau \langle h(x), \tilde{h}(y) \rangle$
with inverse temperature $\tau$ and Euclidean encoders $h, \tilde{h}$. -/
noncomputable def bilinearCritic {d : ℕ}
    (h : α → EuclideanSpace ℝ (Fin d)) (hTilde : β → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (x : α) (y : β) : ℝ :=
  τ * ⟪h x, hTilde y⟫

/-- Definitional unfolding of `bilinearCritic`. -/
theorem bilinearCritic_def {d : ℕ}
    (h : α → EuclideanSpace ℝ (Fin d)) (hTilde : β → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (x : α) (y : β) :
    bilinearCritic h hTilde τ x y = τ * ⟪h x, hTilde y⟫ := (rfl)

/-- Pointwise evaluation of `bilinearCritic`. -/
@[simp, grind =]
theorem bilinearCritic_apply {d : ℕ}
    (h : α → EuclideanSpace ℝ (Fin d)) (hTilde : β → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (x : α) (y : β) :
    bilinearCritic h hTilde τ x y = τ * ⟪h x, hTilde y⟫ := (rfl)

/-- Uniform bound on `bilinearCritic` when both encoders map into the unit sphere in
$\mathbb{R}^d$ and $\tau \ge 0$: $|\tau \langle h(x), \tilde{h}(y) \rangle| \le \tau$. -/
theorem abs_bilinearCritic_le {d : ℕ}
    (h : α → EuclideanSpace ℝ (Fin d)) (hTilde : β → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (hτ : 0 ≤ τ) (hh : ∀ x, h x ∈ Metric.sphere 0 1)
    (hhTilde : ∀ y, hTilde y ∈ Metric.sphere 0 1) (x : α) (y : β) :
    |bilinearCritic h hTilde τ x y| ≤ τ := by
  rw [bilinearCritic_apply, abs_mul, abs_of_nonneg hτ]
  have hx : ‖h x‖ = 1 := mem_sphere_zero_iff_norm.1 (hh x)
  have hy : ‖hTilde y‖ = 1 := mem_sphere_zero_iff_norm.1 (hhTilde y)
  calc τ * (|⟪h x, hTilde y⟫|)
      ≤ τ * (‖h x‖ * ‖hTilde y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (h x) (hTilde y)) hτ
    _ = τ := by rw [hx, hy, mul_one, mul_one]

/-- The `FLO` objective with a measurable bilinear unit-sphere critic `bilinearCritic h hTilde τ`
($\tau \ge 0$) lower-bounds the mutual information $I(\rho)$ whenever `u` and `exp (-u)` are
`ρ`-integrable. -/
theorem ofReal_floLowerBound_bilinearCritic_le_mutualInfo
    [MeasurableSpace α] [MeasurableSpace β] {d : ℕ} (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ]
    (h : α → EuclideanSpace ℝ (Fin d)) (hTilde : β → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (hτ : 0 ≤ τ) (hh : ∀ x, h x ∈ Metric.sphere 0 1)
    (hhTilde : ∀ y, hTilde y ∈ Metric.sphere 0 1)
    (hm_h : Measurable h) (hm_hTilde : Measurable hTilde) (u : α → β → ℝ)
    (hu_int : Integrable (fun z : α × β ↦ u z.1 z.2) ρ)
    (hexp_u_int : Integrable (fun z : α × β ↦ Real.exp (-u z.1 z.2)) ρ) :
    ENNReal.ofReal (floLowerBound ρ (bilinearCritic h hTilde τ) u) ≤ mutualInfo ρ := by
  let g := bilinearCritic h hTilde τ
  have hg_meas : Measurable (Function.uncurry g) := by
    rw [show Function.uncurry g = fun z : α × β ↦ τ * ⟪h z.1, hTilde z.2⟫ from rfl]
    exact measurable_const.mul
      (continuous_inner.measurable.comp ((hm_h.comp measurable_fst).prodMk
        (hm_hTilde.comp measurable_snd)))
  have hg_bd : ∀ x y, |g x y| ≤ τ := abs_bilinearCritic_le h hTilde τ hτ hh hhTilde
  obtain ⟨hgInt, hExpInt, _, hLogInt, hNorm_meas, hNorm_bd⟩ :=
    flo_integrable_of_bounded_critic ρ hg_meas hg_bd
  have hCrossInt : Integrable
      (fun z : α × β ↦ Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ := by
    refine (hexp_u_int.const_mul (Real.exp (2 * τ))).mono'
      (hexp_u_int.aestronglyMeasurable.mul hNorm_meas.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hNorm_bd z) (Real.exp_pos _).le
  exact ofReal_floLowerBound_le_mutualInfo ρ g u hg_meas (hu_int.add hCrossInt) hgInt hExpInt
    hLogInt

end SharedAndBilinearCritics

section Witnesses

/-- Orthogonal unit-sphere encoder on `Bool` into `EuclideanSpace ℝ (Fin 2)`, mapping `false`
to the first standard basis vector and `true` to the second standard basis vector. -/
noncomputable def diagonalBoolEncoder (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  cond b (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

/-- Definitional unfolding of `diagonalBoolEncoder`. -/
theorem diagonalBoolEncoder_def (b : Bool) :
    diagonalBoolEncoder b = cond b (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := (rfl)

/-- Pointwise evaluation of `diagonalBoolEncoder`. -/
@[simp, grind =]
theorem diagonalBoolEncoder_apply (b : Bool) :
    diagonalBoolEncoder b = cond b (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := (rfl)

private lemma inner_diagonalBoolEncoder (x y : Bool) :
    ⟪diagonalBoolEncoder x, diagonalBoolEncoder y⟫ = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [PiLp.inner_apply, PiLp.single_apply]

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂uniformBoolMeasure = 2⁻¹ * f false + 2⁻¹ * f true := by
  rw [integral_fintype (μ := uniformBoolMeasure) .of_finite, Fintype.sum_bool, Measure.real,
    Measure.real, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  norm_num [smul_eq_mul]
  ring

private lemma integral_diagonalBoolMeasure (f : Bool × Bool → ℝ) :
    ∫ z : Bool × Bool, f z ∂diagonalBoolMeasure =
      2⁻¹ * f (false, false) + 2⁻¹ * f (true, true) := by
  rw [diagonalBoolMeasure_def, integral_map (by fun_prop) (by fun_prop),
    integral_uniformBoolMeasure]

/-- Closed-form evaluation of the `FLO` objective on `diagonalBoolMeasure` for the bilinear
unit-sphere critic `bilinearCritic diagonalBoolEncoder diagonalBoolEncoder τ` and constant
auxiliary critic $u(x, y) = \log((1 + e^{-\tau}) / 2)$. -/
theorem floLowerBound_diagonalBoolMeasure_bilinearCritic (τ : ℝ) :
    floLowerBound diagonalBoolMeasure
        (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder τ)
        (fun _ _ ↦ Real.log ((1 + Real.exp (-τ)) / 2)) =
      Real.log 2 - Real.log (1 + Real.exp (-τ)) := by
  set c : ℝ := (1 + Real.exp (-τ)) / 2
  have hc_pos : 0 < c := by positivity
  have h1pos : 0 < 1 + Real.exp (-τ) := by positivity
  have hnorm : ∀ x : Bool,
      contrastNormalizer uniformBoolMeasure
        (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder τ) x x = c := fun x ↦ by
    rw [contrastNormalizer_apply, integral_uniformBoolMeasure]
    cases x <;> simp only [bilinearCritic_apply] <;>
      rw [inner_diagonalBoolEncoder, inner_diagonalBoolEncoder] <;> simp [c] <;> ring
  rw [floLowerBound_def, snd_diagonalBoolMeasure, integral_diagonalBoolMeasure,
    hnorm false, hnorm true, Real.exp_neg, Real.exp_log hc_pos, inv_mul_cancel₀ hc_pos.ne']
  have hc_eq : Real.log c = Real.log (1 + Real.exp (-τ)) - Real.log 2 :=
    Real.log_div h1pos.ne' two_ne_zero
  linarith

/-- Non-vacuity witness for the empirical $K$-sample `FLO` estimator on `diagonalBoolMeasure`:
for any batch size `K ≥ 2` and inverse temperature $\tau \in \mathbb{R}$, the batch-averaged
empirical `FLO` estimator has exact expectation $\log 2 - \log(1 + e^{-\tau})$. -/
theorem empiricalBatchFLO_diagonalBoolMeasure_unbiased (τ : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    ∫ batch : Fin K → Bool × Bool,
        empiricalBatchFLO (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder τ)
          (fun _ _ ↦ Real.log ((1 + Real.exp (-τ)) / 2)) K batch
        ∂(Measure.pi fun _ : Fin K ↦ diagonalBoolMeasure) =
      Real.log 2 - Real.log (1 + Real.exp (-τ)) := by
  rw [empiricalBatchFLO_unbiased diagonalBoolMeasure _ _ (by fun_prop) hK
      .of_finite .of_finite,
    floLowerBound_diagonalBoolMeasure_bilinearCritic]

/-- Non-vacuity benchmark witness on `Bool × Bool`:
1. On `diagonalBoolMeasure` with inverse temperature $\tau = \log 3$, the bilinear unit-sphere
   critic attains the strictly positive `FLO` lower bound $\log(3/2) > 0$, strictly below the
   ground-truth mutual information $(I(\rho_{\mathrm{diag}})).\mathrm{toReal} = \log 2$;
2. On the independent product measure `uniformBoolMeasure.prod uniformBoolMeasure`, zero critics
   attain exact equality `floLowerBound = 0 = (mutualInfo ...).toReal`. -/
theorem exists_floLowerBound_pos_and_zero :
    (0 < floLowerBound diagonalBoolMeasure
        (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder (Real.log 3))
        (fun _ _ ↦ Real.log (2 / 3)) ∧
      floLowerBound diagonalBoolMeasure
          (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder (Real.log 3))
          (fun _ _ ↦ Real.log (2 / 3)) <
        (mutualInfo diagonalBoolMeasure).toReal) ∧
      floLowerBound (uniformBoolMeasure.prod uniformBoolMeasure)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) =
        (mutualInfo (uniformBoolMeasure.prod uniformBoolMeasure)).toReal := by
  have h3 : (1 + Real.exp (-Real.log 3)) / 2 = 2 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h13 : 1 + Real.exp (-Real.log 3) = 4 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hev : floLowerBound diagonalBoolMeasure
      (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder (Real.log 3))
      (fun _ _ ↦ Real.log (2 / 3)) = Real.log 2 - Real.log (4 / 3) := by
    have h := floLowerBound_diagonalBoolMeasure_bilinearCritic (Real.log 3)
    rwa [h3, h13] at h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hev, ← Real.log_div two_ne_zero (by norm_num)]
    norm_num
    exact Real.log_pos (by norm_num)
  · rw [hev, mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    linarith
  · rw [mutualInfo_prod, ENNReal.toReal_zero, floLowerBound_def, Measure.snd_prod]
    simp only [contrastNormalizer_apply, sub_self, Real.exp_zero, neg_zero, one_mul,
      integral_const, probReal_univ, smul_eq_mul, zero_add]
    norm_num

end Witnesses

end Papers.arxiv_2107_01131
