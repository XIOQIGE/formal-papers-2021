module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.Sieve.DoubleLargeSieve
import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vinogradov Smooth Window and One-Dimensional Double Large Sieve

This module formalizes the Vinogradov smooth $1$-periodic window function and the
one-dimensional Bombieri–Iwaniec double large sieve inequality from Section 4 of Shigeki Akiyama's
paper on balanced words:

1. **Vinogradov smooth $1$-periodic window function**:
   `Papers.arxiv_2103_13619.torusIntervalDist`,
   `Papers.arxiv_2103_13619.torusIntervalDist_eq_infDist`,
   `Papers.arxiv_2103_13619.vinogradovWindow`,
   `Papers.arxiv_2103_13619.vinogradovCoeff`,
   `Papers.arxiv_2103_13619.norm_vinogradovCoeff_le`,
   `Papers.arxiv_2103_13619.abs_vinogradovCoeff_zero_sub_le`, and
   `Papers.arxiv_2103_13619.hasSum_vinogradovCoeff_mul_stdExp`.
2. **One-dimensional Bombieri–Iwaniec double large sieve**:
   `Papers.arxiv_2103_13619.norm_sum_mul_stdExp_le_largeSieve` with constant $5 \sqrt{1 + X Y}$.

## Main declarations

- `Papers.arxiv_2103_13619.torusIntervalDist`,
  `Papers.arxiv_2103_13619.torusIntervalDist_def`,
  `Papers.arxiv_2103_13619.torusIntervalDist_eq_infDist`,
  `Papers.arxiv_2103_13619.torusIntervalDist_nonneg`,
  `Papers.arxiv_2103_13619.torusIntervalDist_periodic`,
  `Papers.arxiv_2103_13619.torusIntervalDist_eq_zero_of_mem_Icc`
- `Papers.arxiv_2103_13619.vinogradovWindow`,
  `Papers.arxiv_2103_13619.vinogradovCoeff`,
  `Papers.arxiv_2103_13619.vinogradovCoeff_def`,
  `Papers.arxiv_2103_13619.contDiff_vinogradovWindow`,
  `Papers.arxiv_2103_13619.periodic_vinogradovWindow`,
  `Papers.arxiv_2103_13619.vinogradovWindow_nonneg`,
  `Papers.arxiv_2103_13619.vinogradovWindow_le_one`,
  `Papers.arxiv_2103_13619.vinogradovWindow_eq_one_of_mem_Icc`,
  `Papers.arxiv_2103_13619.vinogradovWindow_eq_zero_of_ge_inv`,
  `Papers.arxiv_2103_13619.vinogradovCoeff_zero`,
  `Papers.arxiv_2103_13619.abs_vinogradovCoeff_zero_sub_le`,
  `Papers.arxiv_2103_13619.norm_vinogradovCoeff_le`,
  `Papers.arxiv_2103_13619.hasSum_vinogradovCoeff_mul_stdExp`
- `Papers.arxiv_2103_13619.norm_sum_mul_stdExp_le_largeSieve`

## Source correspondence

- `BalancedWords4.tex`, Section 4 (Preliminaries):
  Eq. (15) (`BalancedWords4.tex:572-579`), Eq. (16) (`BalancedWords4.tex:585-588`), and
  Lemma 7 (`BalancedWords4.tex:591-600`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter CircleMethod
open scoped Finset Topology

namespace Papers.arxiv_2103_13619

/-! ### Section 1: Torus interval distance and Vinogradov smooth $1$-periodic window -/

/-- Distance on $\mathbb{R}/\mathbb{Z}$ from $z \bmod \mathbb{Z}$ to $[\alpha, \beta]$. -/
@[expose, nolint defsWithUnderscore] noncomputable def torusIntervalDist (z α β : ℝ) : ℝ :=
  sInf ((fun y : ℝ ↦ Real.distInt (z - y)) '' Set.Icc α β)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.torusIntervalDist`. -/
theorem torusIntervalDist_def (z α β : ℝ) :
    torusIntervalDist z α β = sInf ((fun y : ℝ ↦ Real.distInt (z - y)) '' Set.Icc α β) := rfl

/-- `Papers.arxiv_2103_13619.torusIntervalDist` agrees with `Metric.infDist` on
`AddCircle (1 : ℝ)`. -/
theorem torusIntervalDist_eq_infDist (z α β : ℝ) :
    torusIntervalDist z α β =
      Metric.infDist (z : AddCircle (1 : ℝ))
        (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc α β) := by
  rw [torusIntervalDist_def]
  rcases lt_or_ge β α with hlt | hle
  · simp [Set.Icc_eq_empty_of_lt hlt]
  · have hne : (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc α β).Nonempty :=
      ⟨_, α, Set.left_mem_Icc.mpr hle, rfl⟩
    let _ : Nonempty (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc α β) := hne.to_subtype
    rw [Metric.infDist_eq_iInf]
    have hdist : ∀ y : ℝ, dist (z : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) =
        Real.distInt (z - y) := fun y ↦ by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, Real.distInt_def]
    have hbdd : BddBelow ((fun y : ℝ ↦ Real.distInt (z - y)) '' Set.Icc α β) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact Real.distInt_nonneg _⟩
    have hbdd2 : BddBelow (Set.range fun p : (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc α β) ↦
        dist (z : AddCircle (1 : ℝ)) p.1) := ⟨0, by rintro _ ⟨q, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun p ↦ ?_
      rcases p.2 with ⟨y, hy, hp⟩; rw [← hp, hdist y]; exact csInf_le hbdd ⟨y, hy, rfl⟩
    · refine le_csInf ⟨_, α, Set.left_mem_Icc.mpr hle, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [← hdist y]
      exact ciInf_le hbdd2 ⟨(y : AddCircle (1 : ℝ)), ⟨y, hy, rfl⟩⟩

/-- `Papers.arxiv_2103_13619.torusIntervalDist` is everywhere nonnegative. -/
theorem torusIntervalDist_nonneg (z α β : ℝ) : 0 ≤ torusIntervalDist z α β := by
  rw [torusIntervalDist_eq_infDist]; exact Metric.infDist_nonneg

/-- `Papers.arxiv_2103_13619.torusIntervalDist` is $1$-periodic in its first argument. -/
theorem torusIntervalDist_periodic (α β : ℝ) :
    Function.Periodic (fun z ↦ torusIntervalDist z α β) 1 := fun z ↦ by
  simp only [torusIntervalDist_def]; congr 1; ext r; simp only [Set.mem_image]
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by
    rw [show z + 1 - y = (z - y) + 1 by ring, Real.distInt_add_one]⟩

/-- `Papers.arxiv_2103_13619.torusIntervalDist` vanishes for every $z \in [\alpha, \beta]$. -/
@[simp, grind =]
theorem torusIntervalDist_eq_zero_of_mem_Icc {z α β : ℝ} (hz : z ∈ Set.Icc α β) :
    torusIntervalDist z α β = 0 := by
  refine le_antisymm ?_ (torusIntervalDist_nonneg z α β)
  rw [torusIntervalDist_def]
  have hbdd : BddBelow ((fun y : ℝ ↦ Real.distInt (z - y)) '' Set.Icc α β) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact Real.distInt_nonneg _⟩
  exact (csInf_le hbdd ⟨z, hz, rfl⟩).trans (by simp)

section VinogradovHelpers

private noncomputable def periodicIndicator (a b : ℝ) : ℝ → ℝ :=
  {t : ℝ | ∃ k : ℤ, t - (k : ℝ) ∈ Set.Icc a b}.indicator 1

private lemma periodicIndicator_periodic (a b : ℝ) :
    Function.Periodic (periodicIndicator a b) 1 := fun t ↦ by
  have heq : (t + 1 ∈ {x : ℝ | ∃ k : ℤ, x - (k : ℝ) ∈ Set.Icc a b}) ↔
      (t ∈ {x : ℝ | ∃ k : ℤ, x - (k : ℝ) ∈ Set.Icc a b}) :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by convert hk using 1; push_cast; ring⟩,
     fun ⟨k, hk⟩ ↦ ⟨k + 1, by convert hk using 1; push_cast; ring⟩⟩
  by_cases ht : t ∈ {x : ℝ | ∃ k : ℤ, x - (k : ℝ) ∈ Set.Icc a b}
  · rw [periodicIndicator, Set.indicator_of_mem (heq.mpr ht), Set.indicator_of_mem ht,
      Pi.one_apply, Pi.one_apply]
  · rw [periodicIndicator, Set.indicator_of_notMem (fun h ↦ ht (heq.mp h)),
      Set.indicator_of_notMem ht]

private lemma measurable_periodicIndicator (a b : ℝ) : Measurable (periodicIndicator a b) := by
  have hset : {t : ℝ | ∃ k : ℤ, t - (k : ℝ) ∈ Set.Icc a b} =
      ⋃ k : ℤ, (fun t : ℝ ↦ t - (k : ℝ)) ⁻¹' Set.Icc a b := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  exact measurable_const.indicator (hset ▸ MeasurableSet.iUnion fun k ↦
    measurableSet_Icc.preimage (measurable_id.sub_const _))

private lemma periodicIndicator_eq_indicator_on_Ico {a b t : ℝ}
    (_hba : b < a + 1) (ht : t ∈ Set.Ico a (a + 1)) :
    periodicIndicator a b t = (Set.Icc a b).indicator 1 t := by
  have heq : (t ∈ {x : ℝ | ∃ k : ℤ, x - (k : ℝ) ∈ Set.Icc a b}) ↔ t ∈ Set.Icc a b := by
    refine ⟨?_, fun h ↦ ⟨0, by simpa using h⟩⟩; rintro ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith [ht.1, hk.2]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        linarith [ht.2, hk.1]
    subst hk0; simpa using hk
  by_cases ht' : t ∈ Set.Icc a b
  · rw [periodicIndicator, Set.indicator_of_mem (heq.mpr ht'), Set.indicator_of_mem ht']
  · rw [periodicIndicator, Set.indicator_of_notMem (fun h ↦ ht' (heq.mp h)),
      Set.indicator_of_notMem ht']

private noncomputable def boxKernel (δ : ℝ) : ℝ → ℝ :=
  (Set.Icc (-(3 * δ / 4)) (3 * δ / 4)).indicator (fun _ ↦ 2 / (3 * δ))

private lemma boxKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ boxKernel δ t :=
  Set.indicator_nonneg (fun _ _ ↦ by positivity) t

private lemma integral_boxKernel {δ : ℝ} (hδ : 0 < δ) : ∫ t : ℝ, boxKernel δ t = 1 := by
  rw [boxKernel, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, smul_eq_mul, ENNReal.toReal_ofReal (by linarith)]
  field_simp [hδ.ne']; ring

private noncomputable def bumpFun {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ / 8, δ / 4, by positivity, by linarith⟩

private noncomputable def stepOneWindow (α β δ : ℝ) : ℝ → ℝ :=
  MeasureTheory.convolution (boxKernel δ) (periodicIndicator (α - δ) (β + δ))
    (ContinuousLinearMap.mul ℝ ℝ) volume

private lemma stepOneWindow_periodic (α β δ : ℝ) : Function.Periodic (stepOneWindow α β δ) 1 :=
  fun x ↦ integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [show x + 1 - u = (x - u) + 1 by ring, periodicIndicator_periodic])

private lemma stepOneWindow_nonneg {δ : ℝ} (hδ : 0 < δ) (α β x : ℝ) :
    0 ≤ stepOneWindow α β δ x :=
  integral_nonneg fun u ↦ mul_nonneg (boxKernel_nonneg hδ u)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private lemma stepOneWindow_le_one {δ : ℝ} (hδ : 0 < δ) (α β x : ℝ) :
    stepOneWindow α β δ x ≤ 1 := by
  change (∫ u : ℝ, boxKernel δ u * periodicIndicator (α - δ) (β + δ) (x - u)) ≤ 1
  rw [← integral_boxKernel hδ]
  have hint_b : Integrable (boxKernel δ) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hmeas : Measurable fun u : ℝ ↦
      boxKernel δ u * periodicIndicator (α - δ) (β + δ) (x - u) :=
    (measurable_const.indicator measurableSet_Icc).mul
      ((measurable_periodicIndicator _ _).comp (measurable_const.sub measurable_id))
  have hint : Integrable (fun u : ℝ ↦
      boxKernel δ u * periodicIndicator (α - δ) (β + δ) (x - u)) volume :=
    hint_b.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      have hp_nn : 0 ≤ periodicIndicator (α - δ) (β + δ) (x - u) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      rw [Real.norm_of_nonneg (mul_nonneg (boxKernel_nonneg hδ u) hp_nn)]
      exact mul_le_of_le_one_right (boxKernel_nonneg hδ u)
        (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)))
  exact integral_mono hint hint_b fun u ↦ mul_le_of_le_one_right (boxKernel_nonneg hδ u)
    (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))

private lemma measurable_stepOneWindow (α β δ : ℝ) : Measurable (stepOneWindow α β δ) :=
  Measurable.stronglyMeasurable
    (((measurable_const.indicator measurableSet_Icc).comp measurable_snd).mul
      ((measurable_periodicIndicator _ _).comp (measurable_fst.sub measurable_snd)))
    |>.integral_prod_right.measurable

private lemma locallyIntegrable_stepOneWindow {δ : ℝ} (hδ : 0 < δ) (α β : ℝ) :
    LocallyIntegrable (stepOneWindow α β δ) volume :=
  (locallyIntegrable_const (1 : ℝ)).mono (measurable_stepOneWindow α β δ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (stepOneWindow_nonneg hδ α β x), Real.norm_of_nonneg zero_le_one]
      exact stepOneWindow_le_one hδ α β x)

private lemma fourierCoeff_convolution_periodic {K F : ℝ → ℝ} (hK_int : Integrable K volume)
    (hF_per : Function.Periodic F 1) (hF_meas : Measurable F)
    (hF_bdd : ∀ x, |F x| ≤ 1) (h : ℤ) :
    (∫ z in (0 : ℝ)..1,
        ((MeasureTheory.convolution K F (ContinuousLinearMap.mul ℝ ℝ) volume z : ℝ) : ℂ) *
          stdExp (-(h : ℝ) * z)) =
      (∫ y : ℝ, (K y : ℂ) * stdExp (-(h : ℝ) * y)) *
        (∫ w in (0 : ℝ)..1, (F w : ℂ) * stdExp (-(h : ℝ) * w)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have hconv_eq : ∀ z : ℝ,
      ((MeasureTheory.convolution K F (ContinuousLinearMap.mul ℝ ℝ) volume z : ℝ) : ℂ) *
        stdExp (-(h : ℝ) * z) =
      ∫ y : ℝ, (K y : ℂ) * (F (z - y) : ℂ) * stdExp (-(h : ℝ) * z) := fun z ↦ by
    change ((∫ y : ℝ, K y * F (z - y) : ℝ) : ℂ) * stdExp (-(h : ℝ) * z) = _
    rw [← integral_complex_ofReal, ← MeasureTheory.integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)
  simp_rw [hconv_eq]
  have hprod_int : Integrable (Function.uncurry fun z y : ℝ ↦
      (K y : ℂ) * (F (z - y) : ℂ) * stdExp (-(h : ℝ) * z))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
    have hmaj : Integrable (Function.uncurry fun (_ : ℝ) (y : ℝ) ↦ ‖K y‖)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mul_prod hK_int.norm
        |>.congr (Eventually.of_forall fun p ↦ by simp [Function.uncurry])
    have hmeas_p : AEStronglyMeasurable (Function.uncurry fun z y : ℝ ↦
        (K y : ℂ) * (F (z - y) : ℂ) * stdExp (-(h : ℝ) * z))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          hK_int.aestronglyMeasurable).comp_snd).mul
        ((Complex.continuous_ofReal.measurable.comp
          (hF_meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable)).mul
        ((continuous_stdExp.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable)
    refine hmaj.mono' hmeas_p (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_real, norm_stdExp, mul_one,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF_bdd _)
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner : ∀ y : ℝ,
      (∫ z in Set.Ioc (0 : ℝ) 1, (K y : ℂ) * (F (z - y) : ℂ) * stdExp (-(h : ℝ) * z)) =
        (K y : ℂ) * stdExp (-(h : ℝ) * y) *
          (∫ w in Set.Ioc (0 : ℝ) 1, (F w : ℂ) * stdExp (-(h : ℝ) * w)) := fun y ↦ by
    have hsplit : ∀ z : ℝ, (K y : ℂ) * (F (z - y) : ℂ) * stdExp (-(h : ℝ) * z) =
        ((K y : ℂ) * stdExp (-(h : ℝ) * y)) *
          ((F (z - y) : ℂ) * stdExp (-(h : ℝ) * (z - y))) := fun z ↦ by
      rw [show -(h : ℝ) * z = -(h : ℝ) * y + -(h : ℝ) * (z - y) by ring, stdExp_add]; ring
    simp_rw [hsplit, MeasureTheory.integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_right (fun w : ℝ ↦ (F w : ℂ) * stdExp (-(h : ℝ) * w)) y]
    have hper : Function.Periodic (fun w : ℝ ↦ (F w : ℂ) * stdExp (-(h : ℝ) * w)) 1 := fun w ↦ by
      dsimp only
      rw [hF_per w, show -(h : ℝ) * (w + 1) = -(h : ℝ) * w + ((-h : ℤ) : ℝ) by push_cast; ring,
        stdExp_add_intCast]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      hper.intervalIntegral_add_eq (0 - y) 0
  simp_rw [hinner, MeasureTheory.integral_mul_const]

private lemma norm_integral_Icc_stdExp_le (a b : ℝ) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ t in a..b, stdExp (-(h : ℝ) * t)‖ ≤ 1 / (Real.pi * |(h : ℝ)|) := by
  have hc_ne : (-2 * Real.pi * Complex.I * (h : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hh)
  have hrewrite : (∫ t in a..b, stdExp (-(h : ℝ) * t)) =
      ∫ t in a..b, Complex.exp ((-2 * Real.pi * Complex.I * (h : ℂ)) * t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [stdExp_def]; congr 1; push_cast; ring
  rw [hrewrite, integral_exp_mul_complex hc_ne, norm_div]
  have hnorm_e : ∀ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * t)‖ = 1 := fun t ↦ by
    rw [show (-2 * Real.pi * Complex.I * (h : ℂ) * t : ℂ) =
      ((-2 * Real.pi * (h : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * b) -
      Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * a)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [hnorm_e b, hnorm_e a]; norm_num)
  have hden : ‖(-2 * Real.pi * Complex.I * (h : ℂ))‖ = 2 * Real.pi * |(h : ℝ)| := by
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, Complex.norm_intCast]
  rw [hden]
  have hpos : 0 < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, hpos.ne'])

end VinogradovHelpers

/-- **Eq. (15) (`BalancedWords4.tex:572-579`)**: Vinogradov smooth $1$-periodic bump window $V_J$
for $[\alpha, \beta]$ and $J > 0$. -/
@[nolint defsWithUnderscore] noncomputable def vinogradovWindow (α β J : ℝ) : ℝ → ℝ :=
  if hJ : 0 < J then
    MeasureTheory.convolution ((bumpFun (show 0 < 1 / (2 * J) by positivity)).normed volume)
      (stepOneWindow α β (1 / (2 * J))) (ContinuousLinearMap.mul ℝ ℝ) volume
  else 0

/-- **Eq. (16) (`BalancedWords4.tex:585-588`)**: the $h$-th complex Fourier coefficient
$v_J(h) = \int_0^1 V_J(z)\,e(-h z)\,dz$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vinogradovCoeff (α β J : ℝ) (h : ℤ) : ℂ :=
  ∫ z in (0 : ℝ)..1, (vinogradovWindow α β J z : ℂ) * stdExp (-(h : ℝ) * z)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.vinogradovCoeff`. -/
theorem vinogradovCoeff_def (α β J : ℝ) (h : ℤ) :
    vinogradovCoeff α β J h =
      ∫ z in (0 : ℝ)..1, (vinogradovWindow α β J z : ℂ) * stdExp (-(h : ℝ) * z) := rfl

/-- `Papers.arxiv_2103_13619.vinogradovWindow` is infinitely differentiable ($C^\infty$) on
$\mathbb{R}$. -/
theorem contDiff_vinogradovWindow (α β J : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (vinogradovWindow α β J) := by
  unfold vinogradovWindow; split_ifs with hJ
  · have hδ : 0 < 1 / (2 * J) := by positivity
    have hcs : HasCompactSupport ((bumpFun hδ).normed volume) :=
      (bumpFun hδ).hasCompactSupport_normed
    exact hcs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (bumpFun hδ).contDiff_normed (locallyIntegrable_stepOneWindow hδ α β)
  · exact contDiff_const

/-- `Papers.arxiv_2103_13619.vinogradovWindow` is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_vinogradovWindow (α β J : ℝ) : Function.Periodic (vinogradovWindow α β J) 1 := by
  intro z; unfold vinogradovWindow; split_ifs with hJ
  · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show z + 1 - y = (z - y) + 1 by ring, stepOneWindow_periodic]
  · rfl

/-- `Papers.arxiv_2103_13619.vinogradovWindow` is everywhere nonnegative. -/
theorem vinogradovWindow_nonneg (α β J z : ℝ) : 0 ≤ vinogradovWindow α β J z := by
  unfold vinogradovWindow; split_ifs with hJ
  · exact integral_nonneg fun y ↦ mul_nonneg ((bumpFun (by positivity)).nonneg_normed y)
      (stepOneWindow_nonneg (by positivity) α β _)
  · exact le_rfl

/-- `Papers.arxiv_2103_13619.vinogradovWindow` never exceeds $1$. -/
theorem vinogradovWindow_le_one (α β J z : ℝ) : vinogradovWindow α β J z ≤ 1 := by
  unfold vinogradovWindow; split_ifs with hJ
  · let δ : ℝ := 1 / (2 * J); have hδ : 0 < δ := by positivity
    have hnorm1 : ∫ y : ℝ, (bumpFun hδ).normed volume y = 1 := (bumpFun hδ).integral_normed
    change (∫ y : ℝ, (bumpFun hδ).normed volume y * stepOneWindow α β δ (z - y)) ≤ 1
    rw [← hnorm1]
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ (bumpFun hδ).normed volume y * stepOneWindow α β δ (z - y)) volume :=
      Measurable.aestronglyMeasurable
        ((bumpFun hδ).continuous_normed.measurable.mul
          ((measurable_stepOneWindow α β δ).comp (measurable_const.sub measurable_id)))
    have hint : Integrable
        (fun y : ℝ ↦ (bumpFun hδ).normed volume y * stepOneWindow α β δ (z - y)) volume :=
      (bumpFun hδ).integrable_normed.mono' hmeas (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg ((bumpFun hδ).nonneg_normed y)
          (stepOneWindow_nonneg hδ α β _))]
        exact mul_le_of_le_one_right ((bumpFun hδ).nonneg_normed y) (stepOneWindow_le_one hδ α β _))
    exact integral_mono hint (bumpFun hδ).integrable_normed fun y ↦
      mul_le_of_le_one_right ((bumpFun hδ).nonneg_normed y) (stepOneWindow_le_one hδ α β _)
  · change (0 : ℝ) ≤ 1; exact zero_le_one

/-- For $J > 0$ and $z \in [\alpha, \beta]$,
`Papers.arxiv_2103_13619.vinogradovWindow α β J z = 1`. -/
theorem vinogradovWindow_eq_one_of_mem_Icc {α β J z : ℝ} (hJ : 0 < J) (hz : z ∈ Set.Icc α β) :
    vinogradovWindow α β J z = 1 := by
  rw [vinogradovWindow, dite_eq_left hJ]
  let δ : ℝ := 1 / (2 * J); have hδ : 0 < δ := by positivity
  have hnorm1 : ∫ y : ℝ, (bumpFun hδ).normed volume y = 1 := (bumpFun hδ).integral_normed
  change (∫ y : ℝ, (bumpFun hδ).normed volume y * stepOneWindow α β δ (z - y)) = 1
  rw [← hnorm1]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : (bumpFun hδ).normed volume y = 0
  · simp [hy]
  · have hy_ball : |y| < δ / 4 := by
      have hmem : y ∈ Function.support ((bumpFun hδ).normed volume) := hy
      rw [(bumpFun hδ).support_normed_eq] at hmem
      simpa [Metric.mem_ball, Real.dist_eq, bumpFun] using hmem
    have hstep : stepOneWindow α β δ (z - y) = 1 := by
      change (∫ u : ℝ, boxKernel δ u * periodicIndicator (α - δ) (β + δ) (z - y - u)) = 1
      rw [← integral_boxKernel hδ]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Icc (-(3 * δ / 4)) (3 * δ / 4)
      · have hmem : z - y - u ∈ {t : ℝ | ∃ k : ℤ, t - (k : ℝ) ∈ Set.Icc (α - δ) (β + δ)} :=
          ⟨0, by have := abs_lt.mp hy_ball; simp only [Int.cast_zero, sub_zero, Set.mem_Icc]
                 exact ⟨by linarith [hz.1, hu.2], by linarith [hz.2, hu.1]⟩⟩
        dsimp only; rw [periodicIndicator, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      · simp [boxKernel, hu]
    dsimp only; rw [hstep, mul_one]

/-- For $\alpha \le \beta$ and $J > 0$, `Papers.arxiv_2103_13619.vinogradovWindow α β J z = 0`
whenever $1 / J \le \mathrm{torusIntervalDist}(z, \alpha, \beta)$. -/
theorem vinogradovWindow_eq_zero_of_ge_inv {α β J z : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hz : 1 / J ≤ torusIntervalDist z α β) : vinogradovWindow α β J z = 0 := by
  rw [vinogradovWindow, dite_eq_left hJ]
  let δ : ℝ := 1 / (2 * J); have hδ : 0 < δ := by positivity
  change (∫ y : ℝ, (bumpFun hδ).normed volume y * stepOneWindow α β δ (z - y)) = 0
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : (bumpFun hδ).normed volume y = 0
  · simp [hy]
  · have hy_ball : |y| < δ / 4 := by
      have hmem : y ∈ Function.support ((bumpFun hδ).normed volume) := hy
      rw [(bumpFun hδ).support_normed_eq] at hmem
      simpa [Metric.mem_ball, Real.dist_eq, bumpFun] using hmem
    have hstep : stepOneWindow α β δ (z - y) = 0 := by
      change (∫ u : ℝ, boxKernel δ u * periodicIndicator (α - δ) (β + δ) (z - y - u)) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Icc (-(3 * δ / 4)) (3 * δ / 4)
      · have hnot : z - y - u ∉ {t : ℝ | ∃ k : ℤ, t - (k : ℝ) ∈ Set.Icc (α - δ) (β + δ)} := by
          rintro ⟨k, hk⟩
          let w : ℝ := z - y - u - (k : ℝ)
          let w' : ℝ := max α (min β w)
          have hw'_mem : w' ∈ Set.Icc α β := ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩
          have hww' : |w - w'| ≤ δ := by
            rw [abs_le]
            rcases le_total w α with hwa | haw
            · have hw'_eq : w' = α := max_eq_left (min_le_of_right_le hwa)
              rw [hw'_eq]; exact ⟨by linarith [hk.1], by linarith⟩
            · rcases le_total w β with hwb | hbw
              · have hw'_eq : w' = w := by simp [w', min_eq_right hwb, max_eq_right haw]
                rw [hw'_eq, sub_self]; exact ⟨by linarith, by linarith⟩
              · have hw'_eq : w' = β := by simp [w', min_eq_left hbw, max_eq_right hαβ]
                rw [hw'_eq]; exact ⟨by linarith, by linarith [hk.2]⟩
          have hdist_lt : Real.distInt (z - w') < 1 / J := by
            have heq : z - w' = (w - w' + y + u) + (k : ℝ) := by simp only [w]; ring
            rw [heq, Real.distInt_add_intCast]
            calc Real.distInt (w - w' + y + u)
                ≤ |(w - w' + y + u) - (0 : ℤ)| := Real.distInt_le_abs_sub_int _ 0
              _ = |(w - w') + (y + u)| := by simp [add_assoc]
              _ ≤ |w - w'| + (|y| + |u|) := (abs_add_le _ _).trans (by gcongr; exact abs_add_le y u)
              _ < δ + (δ / 4 + 3 * δ / 4) := by linarith [abs_lt.mp hy_ball, abs_le.mpr hu]
              _ = 1 / J := by simp only [δ]; ring
          have hbdd : BddBelow ((fun t : ℝ ↦ Real.distInt (z - t)) '' Set.Icc α β) :=
            ⟨0, by rintro _ ⟨t, _, rfl⟩; exact Real.distInt_nonneg _⟩
          rw [torusIntervalDist_def] at hz
          linarith [csInf_le hbdd ⟨w', hw'_mem, rfl⟩]
        dsimp only; rw [periodicIndicator, Set.indicator_of_notMem hnot, mul_zero]; rfl
      · simp [boxKernel, hu]
    dsimp only; rw [hstep, mul_zero]; rfl

private lemma vinogradovCoeff_factor {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hW : β - α + 1 / J < 1) (h : ℤ) :
    vinogradovCoeff α β J h =
      (∫ y : ℝ, ((bumpFun (show 0 < 1 / (2 * J) by positivity)).normed volume y : ℂ) *
        stdExp (-(h : ℝ) * y)) *
      (∫ u : ℝ, (boxKernel (1 / (2 * J)) u : ℂ) * stdExp (-(h : ℝ) * u)) *
      (∫ t in (α - 1 / (2 * J))..(β + 1 / (2 * J)), stdExp (-(h : ℝ) * t)) := by
  let δ : ℝ := 1 / (2 * J); have hδ : 0 < δ := by positivity
  rw [vinogradovCoeff_def]
  have hwin : vinogradovWindow α β J = MeasureTheory.convolution ((bumpFun hδ).normed volume)
      (stepOneWindow α β δ) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    unfold vinogradovWindow; exact dite_eq_left hJ
  have hint_b : Integrable (boxKernel δ) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  rw [hwin, fourierCoeff_convolution_periodic (bumpFun hδ).integrable_normed
    (stepOneWindow_periodic α β δ) (measurable_stepOneWindow α β δ)
    (fun x ↦ by
      rw [abs_of_nonneg (stepOneWindow_nonneg hδ α β x)]
      exact stepOneWindow_le_one hδ α β x) h,
    show stepOneWindow α β δ = MeasureTheory.convolution (boxKernel δ)
      (periodicIndicator (α - δ) (β + δ)) (ContinuousLinearMap.mul ℝ ℝ) volume from rfl,
    fourierCoeff_convolution_periodic hint_b (periodicIndicator_periodic _ _)
      (measurable_periodicIndicator _ _)
      (fun x ↦ by
        have hnn : 0 ≤ periodicIndicator (α - δ) (β + δ) x :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        rw [abs_of_nonneg hnn]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)) h,
    mul_assoc]
  congr 2
  have hba : β + δ < (α - δ) + 1 := by
    have h2δ : 2 * δ = 1 / J := by simp only [δ]; field_simp [hJ.ne']
    linarith
  have hper : Function.Periodic (fun w : ℝ ↦
      (periodicIndicator (α - δ) (β + δ) w : ℂ) * stdExp (-(h : ℝ) * w)) 1 := fun w ↦ by
    dsimp only; rw [periodicIndicator_periodic,
      show -(h : ℝ) * (w + 1) = -(h : ℝ) * w + ((-h : ℤ) : ℝ) by push_cast; ring,
      stdExp_add_intCast]
  have hshift := hper.intervalIntegral_add_eq 0 (α - δ)
  rw [zero_add] at hshift
  rw [hshift, intervalIntegral.integral_of_le (by linarith : α - δ ≤ (α - δ) + 1),
    intervalIntegral.integral_of_le (by linarith : α - δ ≤ β + δ), ← integral_Ico_eq_integral_Ioc]
  have hcongr : ∫ x in Set.Ico (α - δ) ((α - δ) + 1),
        (periodicIndicator (α - δ) (β + δ) x : ℂ) * stdExp (-(h : ℝ) * x) =
      ∫ x in Set.Ico (α - δ) ((α - δ) + 1),
        (Set.Icc (α - δ) (β + δ)).indicator (fun t : ℝ ↦ stdExp (-(h : ℝ) * t)) x := by
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    rw [periodicIndicator_eq_indicator_on_Ico hba hx, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  rw [hcongr, setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Ico (α - δ) ((α - δ) + 1) ∩ Set.Icc (α - δ) (β + δ) =
      Set.Icc (α - δ) (β + δ) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans_lt hba⟩, h⟩⟩
  rw [hinter, integral_Icc_eq_integral_Ioc]

/-- Exact value of the zeroth Fourier coefficient of
`Papers.arxiv_2103_13619.vinogradovWindow`. -/
theorem vinogradovCoeff_zero {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hW : β - α + 1 / J < 1) : vinogradovCoeff α β J 0 = ((β - α + 1 / J : ℝ) : ℂ) := by
  rw [vinogradovCoeff_factor hαβ hJ hW 0]
  let δ : ℝ := 1 / (2 * J); have hδ : 0 < δ := by positivity
  simp only [Int.cast_zero, neg_zero, zero_mul, stdExp_zero, mul_one, integral_complex_ofReal,
    intervalIntegral.integral_const, Complex.real_smul]
  rw [(bumpFun hδ).integral_normed, integral_boxKernel hδ]; push_cast; ring

/-- The zeroth Fourier coefficient of `Papers.arxiv_2103_13619.vinogradovWindow` differs from
$\beta - \alpha$ by at most $1 / J$. -/
theorem abs_vinogradovCoeff_zero_sub_le {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hW : β - α + 1 / J < 1) : ‖vinogradovCoeff α β J 0 - ((β - α : ℝ) : ℂ)‖ ≤ 1 / J := by
  rw [vinogradovCoeff_zero hαβ hJ hW, ← Complex.ofReal_sub,
    show (β - α + 1 / J) - (β - α) = 1 / J by ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- **Eq. (16) (`BalancedWords4.tex:585-588`)**: Fourier coefficient decay bound for
`Papers.arxiv_2103_13619.vinogradovWindow`. -/
theorem norm_vinogradovCoeff_le {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hW : β - α + 1 / J < 1) {h : ℤ} (hh : h ≠ 0) :
    ‖vinogradovCoeff α β J h‖ ≤
      min (2 / (Real.pi * |(h : ℝ)|)) (2 * J / (Real.pi * (h : ℝ)) ^ 2) := by
  rw [vinogradovCoeff_factor hαβ hJ hW h, norm_mul, norm_mul]
  let δ : ℝ := 1 / (2 * J); have hδ : 0 < δ := by positivity
  have h1 : ‖∫ y : ℝ, ((bumpFun hδ).normed volume y : ℂ) * stdExp (-(h : ℝ) * y)‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans_eq ((integral_congr_ae (Eventually.of_forall fun y ↦ by
      rw [norm_mul, Complex.norm_of_nonneg ((bumpFun hδ).nonneg_normed y), norm_stdExp,
        mul_one])).trans (bumpFun hδ).integral_normed)
  have h2a : ‖∫ u : ℝ, (boxKernel δ u : ℂ) * stdExp (-(h : ℝ) * u)‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans_eq ((integral_congr_ae (Eventually.of_forall fun u ↦ by
      rw [norm_mul, Complex.norm_of_nonneg (boxKernel_nonneg hδ u), norm_stdExp,
        mul_one])).trans (integral_boxKernel hδ))
  have h2b : ‖∫ u : ℝ, (boxKernel δ u : ℂ) * stdExp (-(h : ℝ) * u)‖ ≤
      4 * J / (3 * Real.pi * |(h : ℝ)|) := by
    have heq : (∫ u : ℝ, (boxKernel δ u : ℂ) * stdExp (-(h : ℝ) * u)) =
        ((2 / (3 * δ) : ℝ) : ℂ) * ∫ u in (-(3 * δ / 4))..(3 * δ / 4), stdExp (-(h : ℝ) * u) := by
      rw [boxKernel, intervalIntegral.integral_of_le (by linarith)]
      have hfun : (fun u : ℝ ↦
            (((Set.Icc (-(3 * δ / 4)) (3 * δ / 4)).indicator (fun _ ↦ 2 / (3 * δ)) u : ℝ) : ℂ) *
              stdExp (-(h : ℝ) * u)) =
          (Set.Icc (-(3 * δ / 4)) (3 * δ / 4)).indicator
            (fun u : ℝ ↦ ((2 / (3 * δ) : ℝ) : ℂ) * stdExp (-(h : ℝ) * u)) := by
        ext u; by_cases hu : u ∈ Set.Icc (-(3 * δ / 4)) (3 * δ / 4) <;> simp [hu]
      rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_const_mul]
    rw [heq, norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hbd := norm_integral_Icc_stdExp_le (-(3 * δ / 4)) (3 * δ / 4) hh
    calc (2 / (3 * δ)) * ‖∫ u in (-(3 * δ / 4))..(3 * δ / 4), stdExp (-(h : ℝ) * u)‖
        ≤ (2 / (3 * δ)) * (1 / (Real.pi * |(h : ℝ)|)) := by gcongr
      _ = 4 * J / (3 * Real.pi * |(h : ℝ)|) := by
          simp only [δ]; have h' : |(h : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hh)
          field_simp [hJ.ne', Real.pi_ne_zero, h']; ring
  have h3 : ‖∫ t in (α - δ)..(β + δ), stdExp (-(h : ℝ) * t)‖ ≤ 1 / (Real.pi * |(h : ℝ)|) :=
    norm_integral_Icc_stdExp_le (α - δ) (β + δ) hh
  have hpos_h : 0 < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  refine le_min ?_ ?_
  · calc _ ≤ 1 * 1 * (1 / (Real.pi * |(h : ℝ)|)) := by gcongr
      _ ≤ 2 / (Real.pi * |(h : ℝ)|) := by
          rw [one_mul, one_mul]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · calc _ ≤ 1 * (4 * J / (3 * Real.pi * |(h : ℝ)|)) * (1 / (Real.pi * |(h : ℝ)|)) := by gcongr
      _ = (4 / 3) * J / (Real.pi * (h : ℝ)) ^ 2 := by
          rw [one_mul, mul_pow, ← sq_abs (h : ℝ)]
          field_simp [Real.pi_ne_zero, hpos_h.ne']
      _ ≤ 2 * J / (Real.pi * (h : ℝ)) ^ 2 := by gcongr; linarith

/-- Pointwise Fourier series expansion of `Papers.arxiv_2103_13619.vinogradovWindow`. -/
theorem hasSum_vinogradovCoeff_mul_stdExp {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hW : β - α + 1 / J < 1) (z : ℝ) :
    HasSum (fun h : ℤ ↦ vinogradovCoeff α β J h * stdExp ((h : ℝ) * z))
      (vinogradovWindow α β J z : ℂ) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g : ℝ → ℂ := fun t ↦ (vinogradovWindow α β J t : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp (contDiff_vinogradovWindow α β J).continuous
  have hg_per : Function.Periodic g 1 := fun t ↦
    congr_arg Complex.ofReal (periodic_vinogradovWindow α β J t)
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 g,
      AddCircle.liftIco_zero_continuous (by simpa using (hg_per 0).symm) hg_cont.continuousOn⟩
  have hf_coe : ∀ t : ℝ, f (t : AddCircle (1 : ℝ)) = g t := fun t ↦ by
    have hfrac : Int.fract t ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hmk : (t : AddCircle (1 : ℝ)) = ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) := by
      have hdecomp : t = Int.fract t + (⌊t⌋ : ℤ) • (1 : ℝ) := by simp [Int.fract_add_floor]
      conv_lhs => rw [hdecomp]
      simp
    rw [hmk]
    change AddCircle.liftIco (1 : ℝ) 0 g ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) = g t
    rw [AddCircle.liftIco_zero_coe_apply hfrac]
    have hper_z := hg_per.int_mul (⌊t⌋) (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at hper_z
    exact hper_z.symm
  have hcoeff : ∀ h : ℤ, fourierCoeff f h = vinogradovCoeff α β J h := fun h ↦ by
    rw [fourierCoeff_eq_intervalIntegral f h 0, div_one, one_smul, zero_add, vinogradovCoeff_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hf_coe t, fourier_coe_apply, smul_eq_mul, mul_comm]; congr 1
    rw [stdExp_def]; congr 1; push_cast; ring
  have hsumm : Summable (fourierCoeff f) := by
    refine Summable.of_norm ?_
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hint : Summable (fun h : ℤ ↦ (1 : ℝ) / (h : ℝ) ^ 2) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩
    have hmaj : Summable (fun h : ℤ ↦ (2 * J / Real.pi ^ 2) * (1 / (h : ℝ) ^ 2) +
        if h = 0 then ‖fourierCoeff f 0‖ else 0) :=
      (hint.mul_left _).add (summable_of_ne_finset_zero (s := {0}) fun h hh ↦ by
        simp only [Finset.mem_singleton] at hh; simp [hh])
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hmaj
    by_cases hh : h = 0
    · subst hh; simp
    · simp only [hh, ↓reduceIte, add_zero, hcoeff h]
      calc ‖vinogradovCoeff α β J h‖
          ≤ 2 * J / (Real.pi * (h : ℝ)) ^ 2 :=
            (norm_vinogradovCoeff_le hαβ hJ hW hh).trans (min_le_right _ _)
        _ = (2 * J / Real.pi ^ 2) * (1 / (h : ℝ) ^ 2) := by rw [mul_pow]; ring
  have hsum := has_pointwise_sum_fourier_series_of_summable hsumm (z : AddCircle (1 : ℝ))
  rw [hf_coe z] at hsum
  refine hsum.congr_fun fun h ↦ ?_
  rw [hcoeff h, smul_eq_mul, fourier_coe_apply, stdExp_def]; congr 2; push_cast; ring

/-! ### Section 2: One-dimensional Bombieri–Iwaniec double large sieve -/

section LargeSieveHelpers

private lemma eight_ninths_le_sinc {θ : ℝ} (hθ : |θ| ≤ Real.pi / 4) :
    (8 / 9 : ℝ) ≤ Real.sinc θ := by
  have hnn : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 4 → (8 / 9 : ℝ) ≤ Real.sinc t := fun t ht0 ht1 ↦ by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · rw [Real.sinc_zero]; norm_num
    · rw [Real.sinc_of_ne_zero ht_pos.ne']
      have hsub := Real.sin_ge_sub_cube ht0
      have hdiv : 1 - t ^ 2 / 6 ≤ Real.sin t / t := (le_div_iff₀ ht_pos).mpr (by nlinarith)
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hsq : t ^ 2 ≤ (3.15 / 4) ^ 2 := by nlinarith
      linarith
  rcases le_total 0 θ with h0 | h0
  · exact hnn θ h0 (by rwa [abs_of_nonneg h0] at hθ)
  · rw [← Real.sinc_neg]
    exact hnn (-θ) (neg_nonneg.mpr h0) (by rwa [abs_of_nonpos h0] at hθ)

private lemma integral_fejerWeight1D_shift_sq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (∫ u : ℝ, LargeSieve.fejerWeight1D ((u - x) / δ) ^ 2) = 2 / 3 * δ := by
  have hshift : (∫ u : ℝ, LargeSieve.fejerWeight1D ((u - x) / δ) ^ 2) =
      ∫ v : ℝ, LargeSieve.fejerWeight1D (v / δ) ^ 2 :=
    MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ ↦ LargeSieve.fejerWeight1D (u / δ) ^ 2) x
  rw [hshift, Measure.integral_comp_div (fun t : ℝ ↦ LargeSieve.fejerWeight1D t ^ 2) δ,
    abs_of_pos hδ, smul_eq_mul, mul_comm]; congr 1
  have hsupp : (∫ t : ℝ, LargeSieve.fejerWeight1D t ^ 2) =
      ∫ t in (-1 : ℝ)..1, LargeSieve.fejerWeight1D t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hge : 1 ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact (le_abs_self (-t)).trans_eq (abs_neg t) |>.trans' (by linarith)
      · exact hgt.le.trans (le_abs_self t)
    rw [LargeSieve.fejerWeight1D_eq_zero_of_le_abs hge, zero_pow two_ne_zero]
  have hcont_fw := LargeSieve.continuous_fejerWeight1D
  have hadd : (∫ t in (-1 : ℝ)..1, LargeSieve.fejerWeight1D t ^ 2) =
      (∫ t in (-1 : ℝ)..0, LargeSieve.fejerWeight1D t ^ 2) +
        (∫ t in (0 : ℝ)..1, LargeSieve.fejerWeight1D t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_fw.pow 2).intervalIntegrable (-1) 0)
      ((hcont_fw.pow 2).intervalIntegrable 0 1)).symm
  have hleft : (∫ t in (-1 : ℝ)..0, LargeSieve.fejerWeight1D t ^ 2) =
      ∫ t in (-1 : ℝ)..0, (1 + t) ^ 2 := intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    rw [LargeSieve.fejerWeight1D_eq_euclideanBartlettWeight,
      PaperLib.Real.euclideanBartlettWeight_of_abs_le zero_lt_one
        (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩),
      abs_of_nonpos ht.2, div_one, sub_neg_eq_add]
  have hright : (∫ t in (0 : ℝ)..1, LargeSieve.fejerWeight1D t ^ 2) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [LargeSieve.fejerWeight1D_eq_euclideanBartlettWeight,
      PaperLib.Real.euclideanBartlettWeight_of_abs_le zero_lt_one
        (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩),
      abs_of_nonneg ht.1, div_one]
  have h1 : (∫ t in (-1 : ℝ)..0, (1 + t) ^ 2) = 1 / 3 := by
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3 / 3) ((1 + t) ^ 2) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by norm_num)
      convert (hlin.pow 3).div_const 3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 + s) ^ 2).intervalIntegrable (-1) 0)]; norm_num
  have h2 : (∫ t in (0 : ℝ)..1, (1 - t) ^ 2) = 1 / 3 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 3) ((1 - t) ^ 2) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      convert ((hlin.pow 3).neg).div_const 3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ 2).intervalIntegrable 0 1)]; norm_num
  linarith

private lemma integral_fejerWeight1D_shift_mul_le_two_thirds {δ : ℝ} (hδ : 0 < δ) (x x' : ℝ) :
    (∫ u : ℝ, LargeSieve.fejerWeight1D ((u - x) / δ) *
      LargeSieve.fejerWeight1D ((u - x') / δ)) ≤ 2 / 3 * δ := by
  have h_sq_int : ∀ y : ℝ,
      Integrable (fun u : ℝ ↦ LargeSieve.fejerWeight1D ((u - y) / δ) ^ 2) volume :=
    fun y ↦ (LargeSieve.integrable_fejerWeight1D_shift hδ y).mono'
      (by have : Continuous LargeSieve.fejerWeight1D := LargeSieve.continuous_fejerWeight1D
          fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc LargeSieve.fejerWeight1D ((u - y) / δ) ^ 2
            = LargeSieve.fejerWeight1D ((u - y) / δ) *
                LargeSieve.fejerWeight1D ((u - y) / δ) := sq _
          _ ≤ LargeSieve.fejerWeight1D ((u - y) / δ) * 1 :=
              mul_le_mul_of_nonneg_left (LargeSieve.fejerWeight1D_le_one _)
                (LargeSieve.fejerWeight1D_nonneg _)
          _ = LargeSieve.fejerWeight1D ((u - y) / δ) := mul_one _)
  have h_half : Integrable (fun u : ℝ ↦ (LargeSieve.fejerWeight1D ((u - x) / δ) ^ 2 +
      LargeSieve.fejerWeight1D ((u - x') / δ) ^ 2) / 2) volume :=
    ((h_sq_int x).add (h_sq_int x')).div_const 2
  have hmono := integral_mono (LargeSieve.integrable_fejerWeight1D_shift_mul hδ x x') h_half
    (fun u ↦ by dsimp only; nlinarith [sq_nonneg (LargeSieve.fejerWeight1D ((u - x) / δ) -
      LargeSieve.fejerWeight1D ((u - x') / δ))])
  have hadd : (∫ u : ℝ, (LargeSieve.fejerWeight1D ((u - x) / δ) ^ 2 +
      LargeSieve.fejerWeight1D ((u - x') / δ) ^ 2) / 2) =
      ((∫ u : ℝ, LargeSieve.fejerWeight1D ((u - x) / δ) ^ 2) +
        (∫ u : ℝ, LargeSieve.fejerWeight1D ((u - x') / δ) ^ 2)) / 2 := by
    rw [MeasureTheory.integral_div, MeasureTheory.integral_add (h_sq_int x) (h_sq_int x')]
  rw [hadd, integral_fejerWeight1D_shift_sq hδ x, integral_fejerWeight1D_shift_sq hδ x'] at hmono
  linarith

private noncomputable def bandlimitedMajorant (X L u : ℝ) : ℝ :=
  ∫ t in (-L)..L, PaperLib.Real.euclideanFejerKernel (1 / X) (u - t)

private lemma bandlimitedMajorant_nonneg {L : ℝ} (hL : 0 ≤ L) (X u : ℝ) :
    0 ≤ bandlimitedMajorant X L u :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
    PaperLib.Real.euclideanFejerKernel_nonneg _ _

private lemma continuous_bandlimitedMajorant (X L : ℝ) : Continuous (bandlimitedMajorant X L) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop : Continuous (Function.uncurry fun u t : ℝ ↦
      PaperLib.Real.euclideanFejerKernel (1 / X) (u - t))) (-L) L

private lemma seven_ninths_le_bandlimitedMajorant {X R L u : ℝ} (hX : 0 < X)
    (hL : R + X ≤ L) (hu : |u| ≤ R) : (7 / 9 : ℝ) ≤ bandlimitedMajorant X L u := by
  have hshift : bandlimitedMajorant X L u =
      ∫ s in (u - L)..(u + L), PaperLib.Real.euclideanFejerKernel (1 / X) s := by
    unfold bandlimitedMajorant
    simp [sub_neg_eq_add, add_comm, intervalIntegral.integral_comp_sub_left]
  rw [hshift]
  have huL : u - L ≤ -X := by linarith [(abs_le.mp hu).2]
  have huL' : X ≤ u + L := by linarith [(abs_le.mp hu).1]
  have hcont := PaperLib.Real.continuous_euclideanFejerKernel (1 / X)
  have h1 : (∫ s in (-X)..X, PaperLib.Real.euclideanFejerKernel (1 / X) s) ≤
      ∫ s in (-X)..(u + L), PaperLib.Real.euclideanFejerKernel (1 / X) s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-X) X)
      (hcont.intervalIntegrable X (u + L))]
    have hnn : 0 ≤ ∫ s in X..(u + L), PaperLib.Real.euclideanFejerKernel (1 / X) s :=
      intervalIntegral.integral_nonneg huL' fun _ _ ↦
        PaperLib.Real.euclideanFejerKernel_nonneg _ _
    linarith
  have h2 : (∫ s in (-X)..(u + L), PaperLib.Real.euclideanFejerKernel (1 / X) s) ≤
      ∫ s in (u - L)..(u + L), PaperLib.Real.euclideanFejerKernel (1 / X) s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (u - L) (-X)) (hcont.intervalIntegrable (-X) (u + L))]
    have hnn : 0 ≤ ∫ s in (u - L)..(-X), PaperLib.Real.euclideanFejerKernel (1 / X) s :=
      intervalIntegral.integral_nonneg huL fun _ _ ↦
        PaperLib.Real.euclideanFejerKernel_nonneg _ _
    linarith
  have hcomp : (∫ s in (-X)..X, PaperLib.Real.euclideanFejerKernel (1 / X) s) =
      (1 : ℝ) - ∫ s in (Set.Icc (-X) X)ᶜ, PaperLib.Real.euclideanFejerKernel (1 / X) s := by
    have hadd := integral_add_compl (s := Set.Icc (-X) X) measurableSet_Icc
      (PaperLib.Real.integrable_euclideanFejerKernel (1 / X))
    rw [PaperLib.Real.integral_euclideanFejerKernel (show 0 < 1 / X by positivity),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at hadd
    linarith
  have htail : ∫ s in (Set.Icc (-X) X)ᶜ,
      PaperLib.Real.euclideanFejerKernel (1 / X) s ≤ 2 / 9 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    calc ∫ s in (Set.Icc (-X) X)ᶜ, PaperLib.Real.euclideanFejerKernel (1 / X) s
        ≤ 2 / (Real.pi ^ 2 * X * (1 / X)) :=
          PaperLib.Real.setIntegral_compl_Icc_euclideanFejerKernel_le (by positivity) hX
      _ = 2 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero, hX.ne']
      _ ≤ 2 / 9 := by gcongr; nlinarith
  linarith [h1.trans h2]

private lemma integrable_bandlimitedMajorant {X L : ℝ} (hX : 0 < X) (hL : 0 ≤ L) :
    Integrable (bandlimitedMajorant X L) volume := by
  have hK := PaperLib.Real.integrable_euclideanFejerKernel (1 / X)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (u t : ℝ) ↦
      PaperLib.Real.euclideanFejerKernel (1 / X) (u - t))
      (volume.prod (volume.restrict (Set.Ioc (-L) L))) :=
    ((PaperLib.Real.continuous_euclideanFejerKernel (1 / X)).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hint_prod : Integrable (Function.uncurry fun (u t : ℝ) ↦
      PaperLib.Real.euclideanFejerKernel (1 / X) (u - t))
      (volume.prod (volume.restrict (Set.Ioc (-L) L))) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun t ↦ hK.comp_sub_right t, ?_⟩
    have hconst : ∀ t : ℝ, (∫ u : ℝ, ‖Function.uncurry (fun u t : ℝ ↦
        PaperLib.Real.euclideanFejerKernel (1 / X) (u - t)) (u, t)‖) = 1 := fun t ↦ by
      have heq : (fun u : ℝ ↦ ‖PaperLib.Real.euclideanFejerKernel (1 / X) (u - t)‖) =
          fun u : ℝ ↦ PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) :=
        funext fun u ↦ Real.norm_of_nonneg (PaperLib.Real.euclideanFejerKernel_nonneg _ _)
      change (∫ u : ℝ, ‖PaperLib.Real.euclideanFejerKernel (1 / X) (u - t)‖) = 1
      rw [heq, integral_sub_right_eq_self (PaperLib.Real.euclideanFejerKernel (1 / X)) t,
        PaperLib.Real.integral_euclideanFejerKernel (by positivity)]
    simp_rw [hconst]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hint_prod.integral_prod_left.congr (Eventually.of_forall fun u ↦ ?_)
  exact (intervalIntegral.integral_of_le (by linarith : -L ≤ L)).symm

private lemma fourier_bandlimitedMajorant {X L : ℝ} (hX : 0 < X) (hL : 0 ≤ L) (ξ : ℝ) :
    (∫ u : ℝ, (bandlimitedMajorant X L u : ℂ) * stdExp (ξ * u)) =
      (PaperLib.Real.euclideanBartlettWeight (1 / X) ξ : ℂ) *
        ∫ t in (-L)..L, stdExp (ξ * t) := by
  have hK := PaperLib.Real.integrable_euclideanFejerKernel (1 / X)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (u t : ℝ) ↦
      (PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u))
      (volume.prod (volume.restrict (Set.Ioc (-L) L))) :=
    ((Complex.continuous_ofReal.comp
      ((PaperLib.Real.continuous_euclideanFejerKernel (1 / X)).comp
        (continuous_fst.sub continuous_snd))).mul
      (continuous_stdExp.comp (continuous_const.mul continuous_fst))).aestronglyMeasurable
  have hint_prod : Integrable (Function.uncurry fun (u t : ℝ) ↦
      (PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u))
      (volume.prod (volume.restrict (Set.Ioc (-L) L))) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun t ↦ (hK.comp_sub_right t).mono'
      (((Complex.continuous_ofReal.comp
        ((PaperLib.Real.continuous_euclideanFejerKernel (1 / X)).comp
          (continuous_id.sub continuous_const))).mul
        (continuous_stdExp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by
        change ‖(PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u)‖ ≤
          PaperLib.Real.euclideanFejerKernel (1 / X) (u - t)
        rw [norm_mul, Complex.norm_of_nonneg (PaperLib.Real.euclideanFejerKernel_nonneg _ _),
          norm_stdExp, mul_one]), ?_⟩
    have hconst : ∀ t : ℝ, (∫ u : ℝ, ‖Function.uncurry (fun u t : ℝ ↦
        (PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) *
          stdExp (ξ * u)) (u, t)‖) = 1 := fun t ↦ by
      have heq : (fun u : ℝ ↦ ‖(PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) *
          stdExp (ξ * u)‖) =
          fun u : ℝ ↦ PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) :=
        funext fun u ↦ by
          rw [norm_mul, Complex.norm_of_nonneg (PaperLib.Real.euclideanFejerKernel_nonneg _ _),
            norm_stdExp, mul_one]
      change (∫ u : ℝ,
        ‖(PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u)‖) = 1
      rw [heq, integral_sub_right_eq_self (PaperLib.Real.euclideanFejerKernel (1 / X)) t,
        PaperLib.Real.integral_euclideanFejerKernel (by positivity)]
    simp_rw [hconst]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hrew : (∫ u : ℝ, (bandlimitedMajorant X L u : ℂ) * stdExp (ξ * u)) =
      ∫ u : ℝ, ∫ t in Set.Ioc (-L) L,
        (PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u) :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by
      change (↑(∫ t in (-L)..L, PaperLib.Real.euclideanFejerKernel (1 / X) (u - t)) : ℂ) *
        stdExp (ξ * u) = _
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_complex_ofReal,
        ← MeasureTheory.integral_mul_const])
  rw [hrew, MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ t : ℝ,
      (∫ u : ℝ, (PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u)) =
        (PaperLib.Real.euclideanBartlettWeight (1 / X) ξ : ℂ) * stdExp (ξ * t) := fun t ↦ by
    have hsh :
        (∫ u : ℝ, (PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u)) =
        ∫ s : ℝ, (PaperLib.Real.euclideanFejerKernel (1 / X) s : ℂ) * stdExp (ξ * (s + t)) := by
      simpa only [add_sub_cancel_right] using
        (MeasureTheory.integral_add_right_eq_self
          (fun u : ℝ ↦
            (PaperLib.Real.euclideanFejerKernel (1 / X) (u - t) : ℂ) * stdExp (ξ * u)) t).symm
    have hpull :
        (fun s : ℝ ↦ (PaperLib.Real.euclideanFejerKernel (1 / X) s : ℂ) * stdExp (ξ * (s + t))) =
        fun s : ℝ ↦ stdExp (ξ * t) * ((PaperLib.Real.euclideanFejerKernel (1 / X) s : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ξ * s)) := funext fun s ↦ by
      rw [mul_add, stdExp_add, stdExp_def (ξ * s)]
      have harg : (2 * Real.pi * Complex.I * ((ξ * s : ℝ) : ℂ)) =
          2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ) := by push_cast; ring
      rw [harg]; ring
    rw [hsh, hpull, MeasureTheory.integral_const_mul,
      PaperLib.Real.integral_euclideanFejerKernel_mul_cexp_pos (show 0 < 1 / X by positivity) ξ]
    ring
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  rw [← intervalIntegral.integral_of_le (by linarith)]

end LargeSieveHelpers

/-- **Lemma 7 (`BalancedWords4.tex:591-600`)**: One-dimensional Bombieri–Iwaniec Double Large Sieve.
-/
theorem norm_sum_mul_stdExp_le_largeSieve {ι₁ ι₂ : Type*}
    (M : Finset ι₁) (N : Finset ι₂) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (α : ι₁ → ℂ) (β : ι₂ → ℂ)
    (hx : ∀ m ∈ M, |x m| ≤ X) (hy : ∀ n ∈ N, |y n| ≤ Y) :
    ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * stdExp (x m * y n)‖ ≤
      5 * Real.sqrt (1 + X * Y) * Real.sqrt
        ((∑ p ∈ (M ×ˢ M).filter (fun p ↦ |x p.1 - x p.2| < 1 / Y), ‖α p.1 * α p.2‖) *
         (∑ q ∈ (N ×ˢ N).filter (fun q ↦ |y q.1 - y q.2| < 1 / X), ‖β q.1 * β q.2‖)) := by
  classical
  let δ : ℝ := 1 / (4 * Y); have hδ : 0 < δ := by positivity
  let R : ℝ := X + δ; let L : ℝ := 2 * X + δ
  have hL0 : 0 ≤ L := by positivity
  have hRL : R + X ≤ L := by simp only [R, L]; linarith
  have hK_low :
      ∀ n ∈ N, (64 / 81 : ℝ) * δ ≤ LargeSieve.fejerKernelRescaled1D δ (y n) := fun n hn ↦ by
    rw [LargeSieve.fejerKernelRescaled1D_eq_euclideanFejerKernel hδ,
      PaperLib.Real.euclideanFejerKernel_of_pos hδ]
    have harg : |Real.pi * δ * y n| ≤ Real.pi / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hδ]
      calc Real.pi * δ * |y n| ≤ Real.pi * δ * Y := by gcongr; exact hy n hn
        _ = Real.pi / 4 := by simp only [δ]; field_simp [hY.ne']
    calc (64 / 81 : ℝ) * δ = δ * (8 / 9) ^ 2 := by ring
      _ ≤ δ * Real.sinc (Real.pi * δ * y n) ^ 2 := by gcongr; exact eight_ninths_le_sinc harg
  let b : ι₂ → ℂ := fun n ↦ β n / (LargeSieve.fejerKernelRescaled1D δ (y n) : ℂ)
  let F : ℝ → ℂ := fun u ↦ ∑ m ∈ M, α m * (LargeSieve.fejerWeight1D ((u - x m) / δ) : ℂ)
  let G : ℝ → ℂ := fun u ↦ ∑ n ∈ N, b n * stdExp (y n * u)
  have hFG_int : (∫ u : ℝ, F u * G u) = ∑ m ∈ M, ∑ n ∈ N, α m * β n * stdExp (x m * y n) := by
    have hpt : ∀ u : ℝ, F u * G u = ∑ m ∈ M, ∑ n ∈ N, (α m * b n) *
        ((LargeSieve.fejerWeight1D ((u - x m) / δ) : ℂ) * stdExp (y n * u)) := fun u ↦ by
      simp only [F, G, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun n _ ↦ by ring)
    simp_rw [hpt]
    have hint_mn : ∀ m n, Integrable (fun u : ℝ ↦
        (LargeSieve.fejerWeight1D ((u - x m) / δ) : ℂ) * stdExp (y n * u)) volume :=
      fun m n ↦ LargeSieve.integrable_fejerWeight1D_shift_stdExp hδ (x m) (y n)
    rw [MeasureTheory.integral_finsetSum _ fun m _ ↦
      MeasureTheory.integrable_finsetSum _ fun n _ ↦ (hint_mn m n).const_mul _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ (hint_mn m n).const_mul _]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      LargeSieve.integral_fejerWeight1D_shift_stdExp hδ (x m) (y n)]
    have hKn_ne : (LargeSieve.fejerKernelRescaled1D δ (y n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by positivity) (hK_low n hn)).ne'
    dsimp only [b]
    rw [show (α m * (β n / (LargeSieve.fejerKernelRescaled1D δ (y n) : ℂ))) *
        (stdExp (x m * y n) * (LargeSieve.fejerKernelRescaled1D δ (y n) : ℂ)) =
        α m * β n * stdExp (x m * y n) *
          ((LargeSieve.fejerKernelRescaled1D δ (y n) : ℂ) /
            (LargeSieve.fejerKernelRescaled1D δ (y n) : ℂ)) by ring, div_self hKn_ne, mul_one]
  let A : ℝ := ∫ u : ℝ, ‖F u‖ ^ 2
  let B : ℝ := (9 / 7 : ℝ) * ∫ u : ℝ, bandlimitedMajorant X L u * ‖G u‖ ^ 2
  have hF_supp : ∀ u : ℝ, R < |u| → F u = 0 := fun u hu ↦ Finset.sum_eq_zero fun m hm ↦ by
    have hfar : δ ≤ |u - x m| := by linarith [abs_sub_abs_le_abs_sub u (x m), hx m hm]
    rw [LargeSieve.fejerWeight1D_div_eq_zero_of_le_abs hδ hfar, Complex.ofReal_zero, mul_zero]
  have hF_cont : Continuous F := by
    have : Continuous LargeSieve.fejerWeight1D := LargeSieve.continuous_fejerWeight1D
    dsimp only [F]; fun_prop
  have hG_cont : Continuous G := by dsimp only [G]; fun_prop
  have hF_sq_int : Integrable (fun u : ℝ ↦ ‖F u‖ ^ 2) volume :=
    ((continuous_norm.comp hF_cont).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun u hu ↦ by
          rw [Function.mem_support] at hu; by_contra hnot
          have hgt : R < |u| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with h1 | h2
            · exact lt_abs.mpr (Or.inr (by linarith))
            · exact lt_abs.mpr (Or.inl h2)
          exact hu (by change ‖F u‖ ^ 2 = 0; rw [hF_supp u hgt, norm_zero, zero_pow two_ne_zero]))
  have hBM_int : Integrable (bandlimitedMajorant X L) volume :=
    integrable_bandlimitedMajorant hX hL0
  have hB_int : Integrable (fun u : ℝ ↦ bandlimitedMajorant X L u * ‖G u‖ ^ 2) volume :=
    (hBM_int.mul_const ((∑ n ∈ N, ‖b n‖) ^ 2)).mono'
      (((continuous_bandlimitedMajorant X L).mul
        ((continuous_norm.comp hG_cont).pow 2))).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        have hnn : 0 ≤ bandlimitedMajorant X L u := bandlimitedMajorant_nonneg hL0 X u
        have hG1 : ‖G u‖ ≤ ∑ n ∈ N, ‖b n‖ :=
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n _ ↦ by rw [norm_mul, norm_stdExp, mul_one])
        rw [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG1 2) hnn)
  have hFG_abs_int : Integrable (fun u : ℝ ↦ F u * G u) volume :=
    (hF_cont.mul hG_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun u hu ↦ by
          rw [Function.mem_support] at hu; by_contra hnot
          have hgt : R < |u| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with h1 | h2
            · exact lt_abs.mpr (Or.inr (by linarith))
            · exact lt_abs.mpr (Or.inl h2)
          exact hu (by change F u * G u = 0; rw [hF_supp u hgt, zero_mul]))
  have h_amgm : ∀ lam : ℝ, 0 < lam →
      2 * ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * stdExp (x m * y n)‖ ≤ lam * A + lam⁻¹ * B := by
    intro lam hlam; rw [← hFG_int]
    have hnorm : ‖∫ u : ℝ, F u * G u‖ ≤ ∫ u : ℝ, ‖F u * G u‖ :=
      norm_integral_le_integral_norm _
    let rhs : ℝ → ℝ := fun u ↦
      lam * ‖F u‖ ^ 2 + lam⁻¹ * ((9 / 7 : ℝ) * (bandlimitedMajorant X L u * ‖G u‖ ^ 2))
    have hpt : ∀ u : ℝ, 2 * ‖F u * G u‖ ≤ rhs u := fun u ↦ by
      dsimp only [rhs]; rw [norm_mul, ← mul_assoc]
      by_cases hu : |u| ≤ R
      · have hw : (7 / 9 : ℝ) ≤ bandlimitedMajorant X L u :=
          seven_ninths_le_bandlimitedMajorant hX hRL hu
        have h_two : 2 * ‖F u‖ * ‖G u‖ ≤ lam * ‖F u‖ ^ 2 + lam⁻¹ * ‖G u‖ ^ 2 := by
          have h1 : 2 * lam * ‖F u‖ * ‖G u‖ ≤ lam ^ 2 * ‖F u‖ ^ 2 + ‖G u‖ ^ 2 := by
            nlinarith [sq_nonneg (lam * ‖F u‖ - ‖G u‖)]
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
          have h_lhs : lam⁻¹ * (2 * lam * ‖F u‖ * ‖G u‖) = 2 * ‖F u‖ * ‖G u‖ := by
            field_simp [hlam.ne']
          have h_rhs : lam⁻¹ * (lam ^ 2 * ‖F u‖ ^ 2 + ‖G u‖ ^ 2) =
              lam * ‖F u‖ ^ 2 + lam⁻¹ * ‖G u‖ ^ 2 := by field_simp [hlam.ne']
          linarith
        have h_inv : lam⁻¹ * ‖G u‖ ^ 2 ≤
            lam⁻¹ * ((9 / 7 : ℝ) * (bandlimitedMajorant X L u * ‖G u‖ ^ 2)) := by
          gcongr
          calc ‖G u‖ ^ 2 = ((9 / 7 : ℝ) * (7 / 9 : ℝ)) * ‖G u‖ ^ 2 := by ring
            _ ≤ ((9 / 7 : ℝ) * bandlimitedMajorant X L u) * ‖G u‖ ^ 2 := by gcongr
            _ = (9 / 7 : ℝ) * (bandlimitedMajorant X L u * ‖G u‖ ^ 2) := by ring
        linarith
      · rw [hF_supp u (not_le.mp hu), norm_zero, mul_zero, zero_mul, zero_pow two_ne_zero,
          mul_zero, zero_add]
        exact mul_nonneg (inv_nonneg.mpr hlam.le)
          (mul_nonneg (by positivity)
            (mul_nonneg (bandlimitedMajorant_nonneg hL0 X u) (sq_nonneg _)))
    have hrhs_int : Integrable rhs volume :=
      (hF_sq_int.const_mul lam).add ((hB_int.const_mul (9 / 7 : ℝ)).const_mul lam⁻¹)
    have hmono := MeasureTheory.integral_mono (hFG_abs_int.norm.const_mul 2) hrhs_int hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hrhs_eq : (∫ u : ℝ, rhs u) = lam * A + lam⁻¹ * B := by
      dsimp only [rhs, A, B]
      rw [MeasureTheory.integral_add (hF_sq_int.const_mul lam)
          ((hB_int.const_mul (9 / 7 : ℝ)).const_mul lam⁻¹),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hnorm zero_le_two]
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity)
    (MeasureTheory.integral_nonneg fun _ ↦
      mul_nonneg (bandlimitedMajorant_nonneg hL0 X _) (sq_nonneg _))
  have h_cs : ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * stdExp (x m * y n)‖ ^ 2 ≤ A * B :=
    LargeSieve.sq_le_mul_of_forall_pos_le (norm_nonneg _)
      (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) hB_nn h_amgm
  let SA : ℝ := ∑ p ∈ (M ×ˢ M).filter (fun p ↦ |x p.1 - x p.2| < 1 / Y), ‖α p.1 * α p.2‖
  let SB : ℝ := ∑ q ∈ (N ×ˢ N).filter (fun q ↦ |y q.1 - y q.2| < 1 / X), ‖β q.1 * β q.2‖
  have hA_le : A ≤ (2 / 3 * δ) * SA := by
    have hF_sq_sum : ∀ u : ℝ, ‖F u‖ ^ 2 ≤ ∑ p ∈ M ×ˢ M, ‖α p.1 * α p.2‖ *
        (LargeSieve.fejerWeight1D ((u - x p.1) / δ) *
          LargeSieve.fejerWeight1D ((u - x p.2) / δ)) := fun u ↦ by
      have htri : ‖F u‖ ≤ ∑ m ∈ M, ‖α m‖ * LargeSieve.fejerWeight1D ((u - x m) / δ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
          rw [norm_mul, Complex.norm_of_nonneg (LargeSieve.fejerWeight1D_nonneg _)])
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq ?_
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      exact Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul]; ring
    have hint_p : ∀ p ∈ M ×ˢ M, Integrable (fun u : ℝ ↦ ‖α p.1 * α p.2‖ *
        (LargeSieve.fejerWeight1D ((u - x p.1) / δ) *
          LargeSieve.fejerWeight1D ((u - x p.2) / δ))) volume := fun p _ ↦
      (LargeSieve.integrable_fejerWeight1D_shift_mul hδ (x p.1) (x p.2)).const_mul _
    refine (MeasureTheory.integral_mono hF_sq_int
      (MeasureTheory.integrable_finsetSum _ hint_p) hF_sq_sum).trans ?_
    rw [MeasureTheory.integral_finsetSum _ hint_p]
    dsimp only [SA]; rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    split_ifs with hp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (integral_fejerWeight1D_shift_mul_le_two_thirds hδ _ _)
        (norm_nonneg _)
    · push Not at hp
      have hfar : 2 * δ ≤ |x p.1 - x p.2| := by
        have hlt : 2 * δ ≤ 1 / Y := by
          simp only [δ]; rw [show 2 * (1 / (4 * Y)) = 1 / (2 * Y) by ring]; gcongr; linarith
        linarith
      have hzero : (∫ u : ℝ, LargeSieve.fejerWeight1D ((u - x p.1) / δ) *
          LargeSieve.fejerWeight1D ((u - x p.2) / δ)) = 0 := by
        simp_rw [LargeSieve.fejerWeight1D_shift_mul_eq_zero_of_lt_dist hδ hfar]
        exact integral_zero ℝ ℝ
      rw [hzero, mul_zero]; positivity
  have hB_le : B ≤ (9 / 7 : ℝ) * (2 * L) / ((64 / 81 : ℝ) * δ) ^ 2 * SB := by
    have hB_eq : ((∫ u : ℝ, bandlimitedMajorant X L u * ‖G u‖ ^ 2 : ℝ) : ℂ) =
        ∑ q ∈ N ×ˢ N, (b q.1 * star (b q.2)) *
          ∫ u : ℝ, (bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u) := by
      rw [← integral_complex_ofReal]
      have hpt : ∀ u : ℝ, ((bandlimitedMajorant X L u * ‖G u‖ ^ 2 : ℝ) : ℂ) =
          ∑ q ∈ N ×ˢ N, (b q.1 * star (b q.2)) *
            ((bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u)) := fun u ↦ by
        have hsq : ((‖G u‖ ^ 2 : ℝ) : ℂ) = G u * star (G u) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
        rw [Complex.ofReal_mul, hsq]
        simp only [G, star_sum, star_mul, star_stdExp]
        rw [Finset.sum_mul, Finset.mul_sum]; simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [sub_mul, stdExp_sub, stdExp_neg]; ring
      simp_rw [hpt]
      have hint_q : ∀ q ∈ N ×ˢ N, Integrable (fun u : ℝ ↦ (b q.1 * star (b q.2)) *
          ((bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u))) volume := fun q _ ↦
        (hBM_int.mono' ((Complex.continuous_ofReal.comp (continuous_bandlimitedMajorant X L)).mul
          (continuous_stdExp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ by
            change ‖(bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u)‖ ≤
              bandlimitedMajorant X L u
            rw [norm_mul, Complex.norm_of_nonneg (bandlimitedMajorant_nonneg hL0 X u), norm_stdExp,
              mul_one])).const_mul _
      rw [MeasureTheory.integral_finsetSum _ hint_q]
      exact Finset.sum_congr rfl fun _ _ ↦ MeasureTheory.integral_const_mul _ _
    have hI_le : (∫ u : ℝ, bandlimitedMajorant X L u * ‖G u‖ ^ 2) ≤
        ∑ q ∈ N ×ˢ N, ‖b q.1 * star (b q.2)‖ *
          ‖∫ u : ℝ, (bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u)‖ := by
      have h1 := congr_arg norm hB_eq
      rw [Complex.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦
        mul_nonneg (bandlimitedMajorant_nonneg hL0 X _) (sq_nonneg _))] at h1
      exact h1.le.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ (norm_mul _ _).le))
    have hb_norm : ∀ q ∈ N ×ˢ N,
        ‖b q.1 * star (b q.2)‖ ≤ ((64 / 81 : ℝ) * δ)⁻¹ ^ 2 * ‖β q.1 * β q.2‖ := fun q hq ↦ by
      rw [Finset.mem_product] at hq
      have h1 : 0 < (64 / 81 : ℝ) * δ := by positivity
      have hK1 := hK_low q.1 hq.1; have hK2 := hK_low q.2 hq.2
      have h2nn : 0 ≤ (LargeSieve.fejerKernelRescaled1D δ (y q.2))⁻¹ :=
        inv_nonneg.mpr (lt_of_lt_of_le h1 hK2).le
      dsimp only [b]
      rw [norm_mul, norm_star, norm_div, norm_div, norm_mul,
        Complex.norm_of_nonneg (lt_of_lt_of_le h1 hK1).le,
        Complex.norm_of_nonneg (lt_of_lt_of_le h1 hK2).le]
      have hi1 := inv_anti₀ h1 hK1; have hi2 := inv_anti₀ h1 hK2
      calc (‖β q.1‖ / LargeSieve.fejerKernelRescaled1D δ (y q.1)) *
            (‖β q.2‖ / LargeSieve.fejerKernelRescaled1D δ (y q.2))
          = ((LargeSieve.fejerKernelRescaled1D δ (y q.1))⁻¹ *
              (LargeSieve.fejerKernelRescaled1D δ (y q.2))⁻¹) * (‖β q.1‖ * ‖β q.2‖) := by ring
        _ ≤ (((64 / 81 : ℝ) * δ)⁻¹ * ((64 / 81 : ℝ) * δ)⁻¹) * (‖β q.1‖ * ‖β q.2‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hi1 hi2 h2nn (by positivity))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ((64 / 81 : ℝ) * δ)⁻¹ ^ 2 * (‖β q.1‖ * ‖β q.2‖) := by ring
    have hfour_bound : ∀ q : ι₂ × ι₂,
        ‖∫ u : ℝ, (bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u)‖ ≤
          if |y q.1 - y q.2| < 1 / X then 2 * L else 0 := fun q ↦ by
      rw [fourier_bandlimitedMajorant hX hL0 (y q.1 - y q.2), norm_mul]
      split_ifs with hq
      · have hw :
            ‖(PaperLib.Real.euclideanBartlettWeight (1 / X) (y q.1 - y q.2) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_of_nonneg (PaperLib.Real.euclideanBartlettWeight_nonneg _ _)]
          exact PaperLib.Real.euclideanBartlettWeight_le_one _ _
        have hint_L : ‖∫ t in (-L)..L, stdExp ((y q.1 - y q.2) * t)‖ ≤ 2 * L :=
          (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
            (by rw [intervalIntegral.integral_congr fun _ _ ↦ norm_stdExp _]
                simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith)
        exact (mul_le_mul hw hint_L (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · push Not at hq
        rw [PaperLib.Real.euclideanBartlettWeight_of_le_abs hq, Complex.ofReal_zero,
          norm_zero, zero_mul]
    have hsum_le : (∑ q ∈ N ×ˢ N, ‖b q.1 * star (b q.2)‖ *
          ‖∫ u : ℝ, (bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u)‖) ≤
        ((64 / 81 : ℝ) * δ)⁻¹ ^ 2 * (2 * L) * SB := by
      dsimp only [SB]; rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hf1 := hfour_bound q
      split_ifs with hq_near
      · rw [ite_eq_left hq_near] at hf1
        exact (mul_le_mul (hb_norm q hq) hf1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [ite_eq_right hq_near] at hf1
        have h0 : ‖∫ u : ℝ, (bandlimitedMajorant X L u : ℂ) * stdExp ((y q.1 - y q.2) * u)‖ = 0 :=
          le_antisymm hf1 (norm_nonneg _)
        rw [h0, mul_zero, mul_zero]
    exact (mul_le_mul_of_nonneg_left (hI_le.trans hsum_le) (by positivity)).trans_eq (by ring)
  have hconst_le : (2 / 3 * δ) * ((9 / 7 : ℝ) * (2 * L) / ((64 / 81 : ℝ) * δ) ^ 2) ≤
      25 * (1 + X * Y) := by
    have hrat : (2 / 3 * δ) * ((9 / 7 : ℝ) * (2 * L) / ((64 / 81 : ℝ) * δ) ^ 2) =
        (12 / 7 : ℝ) * (81 / 64) ^ 2 * (L / δ) := by field_simp [hδ.ne']; ring
    have hL_div : L / δ = 8 * X * Y + 1 := by simp only [L, δ]; field_simp [hY.ne']; ring
    rw [hrat, hL_div]; nlinarith [mul_nonneg hX.le hY.le]
  have hS_nn : 0 ≤ SA * SB :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hprod_bound : A * B ≤ (25 * (1 + X * Y)) * (SA * SB) :=
    (mul_le_mul hA_le hB_le hB_nn (by positivity)).trans
      (by rw [show (2 / 3 * δ * SA) * (9 / 7 * (2 * L) / (64 / 81 * δ) ^ 2 * SB) =
        ((2 / 3 * δ) * (9 / 7 * (2 * L) / (64 / 81 * δ) ^ 2)) * (SA * SB) by ring]; gcongr)
  refine (Real.le_sqrt_of_sq_le (h_cs.trans hprod_bound)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Papers.arxiv_2103_13619
