module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Amat, David Levin, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Explicit multivariate approximations from cell-average
   data", arXiv:2112.10119v1, https://arxiv.org/abs/2112.10119v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10119.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution

import Papers.arxiv_2112_10119.CentralFactorialWeights
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Polynomial

/-!
# Univariate $q$-Average Quasi-Interpolation Operators and Convergence

Formalizes Sections 3.1--3.2 of Amat--Levin--Ruiz-Alvarez--Yáñez (`arXiv:2112.10119`) on
canonical `BSpline`, `MeasureTheory.convolution`, `Polynomial`, and `ContDiffOn` carriers under
standard Lean axioms:

* Kernel support, nonnegativity, unit-mass normalization (`qKernelScaled_support_subset`,
  `integral_qKernelScaled_eq_one`), cell-average specialization (`qAverage_one_eq_cellAverage`),
  and convolution representation (`qAverage_eq_convolution`).
* Repeated convolution identities for centered cardinal B-splines and scaled $q$-average kernels
  (`convolution_cardinalBasis_qKernel`, `convolution_qKernelScaled`,
  `convolution_shifted_cardinalBasis_qKernelScaled`).
* Main polynomial coefficient invariance theorem (`speleersLinear_qAverage_poly_eq`) and its
  generalized invariance corollary (`speleersLinear_qAverage_eq_qAverage`), together with the four
  explicit stencil examples (`example_stencil_p2_q1`, `example_stencil_p3_q1`,
  `example_stencil_p3_q2`, `example_stencil_p5_q2`).
* Operator equivalence (`qQuasiInterp_poly_eq_speleersQuasiInterp`) and exact polynomial
  reproduction (`qQuasiInterp_poly_eq`).
* Explicit $O(h^{p+1})$ convergence theorem (`qQuasiInterp_error_bound`,
  `qQuasiInterp_sSup_error_bound`, `qQuasiInterp_isBigO`), specialization to classical point-value
  Speleers quasi-interpolation (`speleersQuasiInterp_poly_and_error`), and a non-vacuity witness.

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`): Proposition 3.1, Lemma 3.2, Theorem 3.3, Corollary 3.4,
Example 3.1, Corollaries 3.5–3.6, and Theorem 3.7. (See `CentralFactorialWeights.lean` for
the Equation (34) upper-limit discrepancy used in the stencil examples.)
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory
open scoped Convolution Polynomial

/-! ### 1. Kernel Support, Normalization, and Convolution Representation of $q$-Averages -/

/-- Support containment for the scaled $q$-average kernel `qKernelScaled q h` when `0 < h`. -/
theorem qKernelScaled_support_subset (q : ℕ) {h : ℝ} (hh : 0 < h) :
    Function.support (qKernelScaled q h) ⊆
      Set.Icc (-((q : ℝ) / 2) * h) (((q : ℝ) / 2) * h) := by
  intro x hx
  rw [Function.mem_support, qKernelScaled_apply] at hx
  have hne : qKernel q (x / h) ≠ 0 := right_ne_zero_of_mul hx
  cases q with
  | zero =>
    rw [qKernel_zero] at hne
    have hxh : x / h = 0 := by
      by_contra h0
      exact hne (ite_eq_right_iff.mpr (fun heq ↦ absurd heq h0))
    have hx0 : x = 0 := (div_eq_zero_iff.mp hxh).resolve_right hh.ne'
    simp [hx0]
  | succ q =>
    rw [qKernel_succ] at hne
    have hmem := BSpline.support_cardinalBasis_subset_Icc q hne
    rw [Set.mem_Icc] at hmem ⊢
    push_cast
    exact ⟨by nlinarith [hmem.1, div_mul_cancel₀ x hh.ne'],
      by nlinarith [hmem.2, div_mul_cancel₀ x hh.ne']⟩

/-- Vanishing of `qKernelScaled q h` outside `[- (q / 2) * h, (q / 2) * h]` for `0 < h`. -/
theorem qKernelScaled_eq_zero_of_not_mem_Icc (q : ℕ) {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hx : x ∉ Set.Icc (-((q : ℝ) / 2) * h) (((q : ℝ) / 2) * h)) :
    qKernelScaled q h x = 0 := by
  by_contra hne
  exact hx (qKernelScaled_support_subset q hh hne)

/-- Nonnegativity of `qKernelScaled q h` for `0 < h`. -/
theorem qKernelScaled_nonneg (q : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ qKernelScaled q h x := by
  rw [qKernelScaled_apply]
  refine mul_nonneg (inv_nonneg.mpr hh.le) ?_
  cases q with
  | zero =>
    rw [qKernel_zero]
    split_ifs <;> norm_num
  | succ q =>
    rw [qKernel_succ]
    exact BSpline.cardinalBasis_nonneg q (x / h)

private lemma hasCompactSupport_cardinalBasis (p : ℕ) :
    HasCompactSupport (BSpline.cardinalBasis p) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (BSpline.support_cardinalBasis_subset_Icc p)

private lemma cardinalBasis_indicator_eq (p : ℕ) :
    (Set.Icc (-(((p : ℝ) + 1) / 2)) (((p : ℝ) + 1) / 2)).indicator (BSpline.cardinalBasis p) =
      BSpline.cardinalBasis p := by
  ext x
  by_cases hx : x ∈ Set.Icc (-(((p : ℝ) + 1) / 2)) (((p : ℝ) + 1) / 2)
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_contra hne
    exact hx (BSpline.support_cardinalBasis_subset_Icc p (Ne.symm hne))

/-- Centered cardinal B-splines are globally integrable on `ℝ`. -/
theorem integrable_cardinalBasis (p : ℕ) :
    Integrable (BSpline.cardinalBasis p) := by
  rw [← cardinalBasis_indicator_eq p, integrable_indicator_iff measurableSet_Icc]
  exact (IntegrableOn.of_bound measure_Icc_lt_top
    (BSpline.measurable_cardinalBasis p).aestronglyMeasurable.restrict 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (BSpline.cardinalBasis_nonneg p x)]
      exact BSpline.cardinalBasis_le_one p x))

/-- Global integral of `BSpline.cardinalBasis p` on `ℝ` equals `1`. -/
theorem integral_cardinalBasis_univ (p : ℕ) :
    ∫ x : ℝ, BSpline.cardinalBasis p x = 1 := by
  have hab : -(((p : ℝ) + 1) / 2) ≤ ((p : ℝ) + 1) / 2 := by
    linarith [show (0 : ℝ) ≤ ((p : ℝ) + 1) / 2 by positivity]
  rw [← cardinalBasis_indicator_eq p, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact BSpline.integral_cardinalBasis_eq_one p

/-- For `1 ≤ q` and `0 < h`, the scaled kernel `qKernelScaled q h` integrates to `1` over `ℝ`. -/
theorem integral_qKernelScaled_eq_one {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 < h) :
    ∫ x : ℝ, qKernelScaled q h x = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp_rw [qKernelScaled_apply, qKernel_succ, integral_const_mul]
  rw [Measure.integral_comp_div (BSpline.cardinalBasis r) h, smul_eq_mul, abs_of_pos hh,
    integral_cardinalBasis_univ r]
  field_simp [hh.ne']

/-- Continuous $q$-average function `(f ⋆ ω^q_h)(x)` evaluated at arbitrary `x : ℝ`. -/
noncomputable def qAvgFn : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, f, _, x => f x
  | q + 1, f, h, x => ∫ t : ℝ, f t * qKernelScaled (q + 1) h (t - x)

@[simp, grind =] theorem qAvgFn_zero (f : ℝ → ℝ) (h x : ℝ) :
    qAvgFn 0 f h x = f x := by rfl

@[simp, grind =] theorem qAvgFn_succ (q : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    qAvgFn (q + 1) f h x = ∫ t : ℝ, f t * qKernelScaled (q + 1) h (t - x) := by rfl

/-- Evaluating `qAvgFn q f h` at the grid node `(n : ℝ) * h` recovers `qAverage q f h n`. -/
theorem qAvgFn_at_grid (q : ℕ) (f : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    qAvgFn q f h ((n : ℝ) * h) = qAverage q f h n := by
  cases q with
  | zero => simp [qAvgFn_zero, qAverage_zero]
  | succ q => simp [qAvgFn_succ, qAverage_succ]

private lemma qAvgFn_one_eq_cellAverage (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    qAvgFn 1 f h x = BSpline.cellAverage f h x := by
  rw [qAvgFn_succ, BSpline.cellAverage_apply]
  have hab : x - h / 2 ≤ x + h / 2 := by linarith
  have hpt : (fun t : ℝ ↦ f t * qKernelScaled 1 h (t - x)) =
      (Set.Ico (x - h / 2) (x + h / 2)).indicator (fun t : ℝ ↦ h⁻¹ * f t) := by
    ext t; rw [qKernelScaled_apply, qKernel_succ, BSpline.cardinalBasis_zero_apply]
    have hmem : (-1 / 2 ≤ (t - x) / h ∧ (t - x) / h < 1 / 2) ↔
        t ∈ Set.Ico (x - h / 2) (x + h / 2) := by
      rw [Set.mem_Ico, le_div_iff₀ hh, div_lt_iff₀ hh]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases ht : t ∈ Set.Ico (x - h / 2) (x + h / 2)
    · rw [Set.indicator_of_mem ht, ite_eq_left_iff.mpr (fun hnot ↦ absurd (hmem.mpr ht) hnot)]
      ring
    · rw [Set.indicator_of_notMem ht,
        ite_eq_right_iff.mpr (fun hyes ↦ absurd (hmem.mp hyes) ht), mul_zero, mul_zero]
  rw [show (fun t : ℝ ↦ f t * qKernelScaled (0 + 1) h (t - x)) =
      (Set.Ico (x - h / 2) (x + h / 2)).indicator (fun t : ℝ ↦ h⁻¹ * f t) from hpt,
    integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]

/-- At `q = 1` and `0 < h`, `qAverage 1 f h n` equals `BSpline.cellAverage f h (n * h)`. -/
theorem qAverage_one_eq_cellAverage (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (n : ℤ) :
    qAverage 1 f h n = BSpline.cellAverage f h ((n : ℝ) * h) := by
  rw [← qAvgFn_at_grid 1 f h n, qAvgFn_one_eq_cellAverage f hh]

private lemma qKernelScaled_neg_ae_shift (q : ℕ) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ∀ᵐ t : ℝ, qKernelScaled (q + 1) h (c - t) = qKernelScaled (q + 1) h (t - c) := by
  cases q with
  | zero =>
    filter_upwards [volume.ae_ne (c - h / 2), volume.ae_ne (c + h / 2)] with t htm htp
    simp only [qKernelScaled_apply, qKernel_succ, show (c - t) / h = -((t - c) / h) by ring]
    exact congrArg (h⁻¹ * ·) (BSpline.cardinalBasis_zero_neg_of_ne
      (fun heq ↦ htm (by rw [div_eq_iff hh.ne'] at heq; linarith))
      (fun heq ↦ htp (by rw [div_eq_iff hh.ne'] at heq; linarith)))
  | succ q =>
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [qKernelScaled_apply, qKernel_succ, show (c - t) / h = -((t - c) / h) by ring]
    exact congrArg (h⁻¹ * ·) (BSpline.cardinalBasis_succ_neg q ((t - c) / h))

/-- For `1 ≤ q` and `0 < h`, `qAverage q f h n` equals
`(f ⋆[ContinuousLinearMap.mul ℝ ℝ] qKernelScaled q h) ((n : ℝ) * h)`. -/
theorem qAverage_eq_convolution {q : ℕ} (hq : 1 ≤ q) (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (n : ℤ) :
    qAverage q f h n =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ] qKernelScaled q h) ((n : ℝ) * h) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [qAverage_succ, convolution_mul]
  refine integral_congr_ae ?_
  filter_upwards [qKernelScaled_neg_ae_shift r hh ((n : ℝ) * h)] with t ht; rw [ht]

/-! ### 2. Repeated Convolution Identities -/

private lemma convolution_mul_swap_real (f g : ℝ → ℝ) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = ∫ t : ℝ, f (x - t) * g t := by
  rw [convolution_mul]
  have h1 : (∫ u : ℝ, f u * g (x - u)) = ∫ s : ℝ, f (-1 * s) * g (x - (-1 * s)) := by
    rw [Measure.integral_comp_mul_left (fun u ↦ f u * g (x - u)) (-1)]; norm_num
  rw [h1, ← integral_sub_right_eq_self (fun s ↦ f (-1 * s) * g (x - (-1 * s))) x]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring_nf)

private lemma convolutionExists_of_integrable_of_bdd {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : AEStronglyMeasurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) := by
  intro x₀
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.convolution_integrand_snd _ hg x₀)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul]
  rw [mul_comm C]; gcongr; exact hC (x₀ - t)

private lemma qKernel_succ_eq (q : ℕ) : qKernel (q + 1) = BSpline.cardinalBasis q :=
  funext (qKernel_succ q)

private lemma convolution_cardinalBasis_qKernel_one (p : ℕ) (x : ℝ) :
    (BSpline.cardinalBasis p ⋆[ContinuousLinearMap.mul ℝ ℝ] qKernel 1) x =
      BSpline.cardinalBasis (p + 1) x := by
  rw [convolution_mul_swap_real, BSpline.cardinalBasis_succ_eq_integral p x]
  have hpt : (fun t : ℝ ↦ BSpline.cardinalBasis p (x - t) * qKernel 1 t) =
      (Set.Ico (-1 / 2 : ℝ) (1 / 2)).indicator (fun t ↦ BSpline.cardinalBasis p (x - t)) := by
    ext t; rw [qKernel_succ, BSpline.cardinalBasis_zero_apply]
    by_cases ht : t ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd (Set.mem_Ico.mp ht) hnot), mul_one]
    · rw [Set.indicator_of_notMem ht,
        ite_eq_right_iff.mpr (fun hmem ↦ absurd (Set.mem_Ico.mpr hmem) ht), mul_zero]
  rw [hpt, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

/-- Convolution of `BSpline.cardinalBasis p` with `qKernel (q + 1)` equals
`BSpline.cardinalBasis (p + q + 1)`. -/
theorem convolution_cardinalBasis_qKernel (p q : ℕ) (x : ℝ) :
    (BSpline.cardinalBasis p ⋆[ContinuousLinearMap.mul ℝ ℝ] qKernel (q + 1)) x =
      BSpline.cardinalBasis (p + q + 1) x := by
  induction q generalizing p x with
  | zero => exact convolution_cardinalBasis_qKernel_one p x
  | succ q ih =>
    have hq2 : qKernel (q + 1 + 1) =
        qKernel (q + 1) ⋆[ContinuousLinearMap.mul ℝ ℝ] qKernel 1 := funext fun y ↦ by
      rw [qKernel_succ, ← convolution_cardinalBasis_qKernel_one q y]; congr 1
      exact (qKernel_succ_eq q).symm
    have hf : Integrable (BSpline.cardinalBasis p) := integrable_cardinalBasis p
    have hg : Integrable (qKernel (q + 1)) := by
      rw [qKernel_succ_eq]; exact integrable_cardinalBasis q
    have hk : Integrable (qKernel 1) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qKernel_succ_eq]; exact integrable_cardinalBasis 0
    have hnorm_gk : Integrable ((fun z ↦ ‖qKernel (q + 1) z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (fun z ↦ ‖qKernel 1 z‖)) := hg.norm.integrable_convolution _ hk.norm
    have hk1 : ∀ w, ‖qKernel 1 w‖ ≤ 1 := fun w ↦ by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qKernel_succ, Real.norm_eq_abs,
        abs_of_nonneg (BSpline.cardinalBasis_nonneg 0 _)]
      exact BSpline.cardinalBasis_le_one 0 _
    have hbdd_gk : ∀ y, |((fun z ↦ ‖qKernel (q + 1) z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (fun z ↦ ‖qKernel 1 z‖)) y| ≤ ∫ z : ℝ, ‖qKernel (q + 1) z‖ := fun y ↦ by
      rw [convolution_mul, abs_of_nonneg (integral_nonneg fun z ↦ mul_nonneg (norm_nonneg _)
        (norm_nonneg _))]
      have hprod_int : Integrable (fun z ↦ ‖qKernel (q + 1) z‖ * ‖qKernel 1 (y - z)‖) := by
        refine hg.norm.mono' (hg.norm.aestronglyMeasurable.mul
          (hk.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_left_of_right_invariant volume y)))
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_of_le_one_right (norm_nonneg _) (hk1 _)
      exact integral_mono hprod_int hg.norm fun z ↦ mul_le_of_le_one_right (norm_nonneg _) (hk1 _)
    have hassoc := convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (fun a b c ↦ by simp [mul_assoc]) hf.aestronglyMeasurable hg.aestronglyMeasurable
      hk.aestronglyMeasurable (hf.ae_convolution_exists _ hg)
      (hg.norm.ae_convolution_exists _ hk.norm)
      (convolutionExists_of_integrable_of_bdd hf.norm hnorm_gk.aestronglyMeasurable hbdd_gk x)
    rw [hq2, ← hassoc, show (BSpline.cardinalBasis p ⋆[ContinuousLinearMap.mul ℝ ℝ]
        qKernel (q + 1)) = BSpline.cardinalBasis (p + q + 1) from funext (ih p),
      convolution_cardinalBasis_qKernel_one, show p + (q + 1) + 1 = p + q + 1 + 1 by omega]

private lemma convolution_scaled_shift (f g : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (c x : ℝ) :
    ((fun y ↦ f (y / h - c)) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun z ↦ h⁻¹ * g (z / h))) x =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) (x / h - c) := by
  rw [convolution_mul, convolution_mul]; simp_rw [sub_div]
  rw [show (fun y : ℝ ↦ f (y / h - c) * (h⁻¹ * g (x / h - y / h))) =
      fun y ↦ h⁻¹ * (f (y / h - c) * g (x / h - y / h)) from funext fun y ↦ by ring,
    integral_const_mul, Measure.integral_comp_div (fun u ↦ f (u - c) * g (x / h - u)) h,
    smul_eq_mul, abs_of_pos hh, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul,
    ← integral_add_right_eq_self (fun u ↦ f (u - c) * g (x / h - u)) c]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring_nf)

/-- Convolution of a scaled shifted cardinal B-spline with `qKernelScaled (q + 1) h`. -/
theorem convolution_shifted_cardinalBasis_qKernelScaled (p q : ℕ) {h : ℝ} (hh : 0 < h)
    (n : ℤ) (x : ℝ) :
    ((fun y ↦ BSpline.cardinalBasis p (y / h - (n : ℝ))) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        qKernelScaled (q + 1) h) x =
      BSpline.cardinalBasis (p + q + 1) (x / h - (n : ℝ)) := by
  rw [qKernelScaled_def,
    convolution_scaled_shift (BSpline.cardinalBasis p) (qKernel (q + 1)) hh (n : ℝ) x,
    convolution_cardinalBasis_qKernel]

/-- Convolution of two scaled $q$-average kernels: `ω^{p+1}_h ⋆ ω^{q+1}_h = ω^{p+q+2}_h`. -/
theorem convolution_qKernelScaled (p q : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (qKernelScaled (p + 1) h ⋆[ContinuousLinearMap.mul ℝ ℝ] qKernelScaled (q + 1) h) x =
      qKernelScaled (p + q + 2) h x := by
  rw [convolution_mul,
    show (fun t : ℝ ↦ qKernelScaled (p + 1) h t * qKernelScaled (q + 1) h (x - t)) =
      fun t ↦ h⁻¹ * (BSpline.cardinalBasis p (t / h - ((0 : ℤ) : ℝ)) *
        qKernelScaled (q + 1) h (x - t)) from funext fun t ↦ by
      rw [qKernelScaled_apply, qKernel_succ]; simp only [Int.cast_zero, sub_zero]; ring,
    integral_const_mul]
  have hconv := convolution_shifted_cardinalBasis_qKernelScaled p q hh 0 x
  rw [convolution_mul] at hconv
  rw [hconv, qKernelScaled_apply, show p + q + 2 = (p + q + 1) + 1 by omega, qKernel_succ]
  simp only [Int.cast_zero, sub_zero]

/-! ### 3. Main Coefficient Invariance Theorem, Corollary, and Explicit Examples -/

/-- Recursive step `qAvgFn (q + 1) f h x = BSpline.cellAverage (qAvgFn q f h) h x` for
continuous `f` and `0 < h`. -/
theorem qAvgFn_succ_eq_cellAverage (q : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {h : ℝ} (hh : 0 < h)
    (x : ℝ) :
    qAvgFn (q + 1) f h x = BSpline.cellAverage (qAvgFn q f h) h x := by
  cases q with
  | zero => rw [qAvgFn_one_eq_cellAverage f hh x]; rfl
  | succ r =>
    rw [BSpline.cellAverage_eq_integral_unit _ hh.ne' x, qAvgFn_succ]
    simp_rw [qAvgFn_succ, qKernelScaled_apply, qKernel_succ]
    let K : Set ℝ := Set.Icc (x - ((r : ℝ) + 2) / 2 * h) (x + ((r : ℝ) + 2) / 2 * h)
    obtain ⟨M_f, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := K))
    let F : ℝ → ℝ → ℝ := fun s t ↦ f t * (h⁻¹ * BSpline.cardinalBasis r ((t - x) / h + s))
    have hsupp : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ t : ℝ, F s t ≠ 0 → t ∈ K := by
      intro s hs t ht
      have hmem := BSpline.support_cardinalBasis_subset_Icc r
        (right_ne_zero_of_mul (right_ne_zero_of_mul ht))
      rw [Set.mem_Icc] at hs hmem ⊢
      have hdiv : |t - x| / h ≤ ((r : ℝ) + 2) / 2 := by
        rw [← abs_of_pos hh, ← abs_div]
        calc |(t - x) / h| = |((t - x) / h + s) - s| := by ring_nf
          _ ≤ |(t - x) / h + s| + |s| := abs_sub _ _
          _ ≤ ((r : ℝ) + 1) / 2 + 1 / 2 :=
            add_le_add (abs_le.mpr hmem) (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          _ = ((r : ℝ) + 2) / 2 := by ring
      have htx := abs_le.mp ((div_le_iff₀ hh).mp hdiv)
      exact ⟨by linarith [htx.1], by linarith [htx.2]⟩
    have hF_meas : Measurable (Function.uncurry F) :=
      (hf.measurable.comp measurable_snd).mul (measurable_const.mul
        ((BSpline.measurable_cardinalBasis r).comp
          (((measurable_snd.sub measurable_const).div_const h).add measurable_fst)))
    have hF_bound : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ t ∈ K, |F s t| ≤ M_f * h⁻¹ := by
      intro s _ t ht
      have hMf_t : |f t| ≤ M_f := by simpa [Real.norm_eq_abs] using hMf t ht
      dsimp [F]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh),
        abs_of_nonneg (BSpline.cardinalBasis_nonneg r _)]
      calc |f t| * (h⁻¹ * BSpline.cardinalBasis r ((t - x) / h + s))
          ≤ M_f * (h⁻¹ * 1) := mul_le_mul hMf_t
            (mul_le_mul_of_nonneg_left (BSpline.cardinalBasis_le_one r _) (inv_nonneg.mpr hh.le))
            (mul_nonneg (inv_nonneg.mpr hh.le) (BSpline.cardinalBasis_nonneg r _))
            ((abs_nonneg _).trans hMf_t)
        _ = M_f * h⁻¹ := by ring
    have hFs_int : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), Integrable (F s) volume := by
      intro s hIcc
      have hind : K.indicator (F s) = F s := by
        ext t; by_cases ht : t ∈ K
        · exact Set.indicator_of_mem ht _
        · rw [Set.indicator_of_notMem ht]; by_contra hne; exact ht (hsupp s hIcc t (Ne.symm hne))
      rw [← hind, integrable_indicator_iff measurableSet_Icc]
      refine IntegrableOn.of_bound measure_Icc_lt_top (hF_meas.comp (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable.restrict (M_f * h⁻¹) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]; exact hF_bound s hIcc t ht
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (Set.uIoc (-1 / 2 : ℝ) (1 / 2))).prod volume) := by
      rw [Set.uIoc_of_le (by norm_num), integrable_prod_iff hF_meas.aestronglyMeasurable]
      refine ⟨?_, (integrable_const (M_f * h⁻¹ * volume.real K)).mono'
        hF_meas.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hFs_int s (Set.Ioc_subset_Icc_self hs)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hIcc := Set.Ioc_subset_Icc_self hs
        have hle : (fun t ↦ ‖F s t‖) ≤ K.indicator (fun _ ↦ M_f * h⁻¹) := fun t ↦ by
          by_cases ht : t ∈ K
          · rw [Set.indicator_of_mem ht]; dsimp only; rw [Real.norm_eq_abs]
            exact hF_bound s hIcc t ht
          · have hF0 : F s t = 0 := by by_contra hne; exact ht (hsupp s hIcc t hne)
            simp [Set.indicator_of_notMem ht, hF0]
        have hK_int : Integrable (K.indicator (fun _ ↦ M_f * h⁻¹)) volume :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ t : ℝ, ‖F s t‖
            ≤ ∫ t : ℝ, K.indicator (fun _ ↦ M_f * h⁻¹) t :=
              integral_mono (hFs_int s hIcc).norm hK_int hle
          _ = M_f * h⁻¹ * volume.real K := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
    have hRHS_eq :
        (∫ s in (-1 / 2 : ℝ)..(1 / 2), ∫ t : ℝ,
            f t * (h⁻¹ * BSpline.cardinalBasis r ((t - (x - h * s)) / h))) =
          ∫ s in (-1 / 2 : ℝ)..(1 / 2), ∫ t : ℝ, F s t :=
      intervalIntegral.integral_congr fun s _ ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp [F]
          rw [show (t - (x - h * s)) / h = (t - x) / h + s by field_simp [hh.ne']; ring])
    rw [hRHS_eq, MeasureTheory.intervalIntegral_integral_swap hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [F]; simp_rw [← mul_assoc (f t), intervalIntegral.integral_const_mul]; congr 2
    rw [BSpline.cardinalBasis_succ_eq_integral r ((t - x) / h)]
    have hneg := intervalIntegral.integral_comp_neg
      (fun s : ℝ ↦ BSpline.cardinalBasis r ((t - x) / h - s)) (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hneg
    rw [← hneg]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_neg_eq_add]

private noncomputable def qAvgPoly : ℕ → ℝ[X] → ℝ → ℝ[X]
  | 0, P, _ => P
  | q + 1, P, h => BSpline.cellAveragePoly (qAvgPoly q P h) h

private lemma natDegree_qAvgPoly_le (q : ℕ) (P : ℝ[X]) (h : ℝ) :
    (qAvgPoly q P h).natDegree ≤ P.natDegree := by
  induction q with
  | zero => simp [qAvgPoly]
  | succ q ih => rw [qAvgPoly]; exact (BSpline.natDegree_cellAveragePoly_le _ h).trans ih

private lemma eval_qAvgPoly (q : ℕ) (P : ℝ[X]) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (qAvgPoly q P h).eval x = qAvgFn q (fun t ↦ P.eval t) h x := by
  induction q generalizing x with
  | zero => simp [qAvgPoly, qAvgFn_zero]
  | succ q ih =>
    rw [qAvgPoly, BSpline.eval_cellAveragePoly _ hh.ne' x,
      qAvgFn_succ_eq_cellAverage q P.continuous hh x]
    congr 1; exact funext ih

/-- **Main polynomial coefficient invariance theorem**: for `P.natDegree ≤ p`, `0 < h`, `n : ℤ`,
and `q : ℕ`, `BSpline.speleersLinear (p + q)` applied to the $q$-average data of `P` equals
`BSpline.speleersFunctional p` applied to point values of `P`. -/
theorem speleersLinear_qAverage_poly_eq {p q : ℕ} {h : ℝ} (hh : 0 < h) (n : ℤ)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    BSpline.speleersLinear (p + q) (fun j ↦ qAverage q (fun t ↦ P.eval t) h (n + j)) =
      BSpline.speleersFunctional p (fun t ↦ P.eval t) h n := by
  have hfn : ∀ r : ℕ, BSpline.speleersFunctional (p + r)
      (qAvgFn r (fun t ↦ P.eval t) h) h n =
      BSpline.speleersFunctional p (fun t ↦ P.eval t) h n := by
    intro r; induction r with
    | zero => simp only [Nat.add_zero, BSpline.speleersFunctional_apply]; rfl
    | succ r ih =>
      have heq_eval : qAvgFn r (fun s ↦ P.eval s) h = fun t ↦ (qAvgPoly r P h).eval t :=
        funext fun t ↦ (eval_qAvgPoly r P hh t).symm
      have hdeg : (qAvgPoly r P h).natDegree ≤ p + r :=
        (natDegree_qAvgPoly_le r P h).trans (hP.trans (Nat.le_add_right p r))
      have hcell : qAvgFn (r + 1) (fun t ↦ P.eval t) h =
          BSpline.cellAverage (fun t ↦ (qAvgPoly r P h).eval t) h := funext fun t ↦ by
        rw [qAvgFn_succ_eq_cellAverage r P.continuous hh t, heq_eval]
      rw [show p + (r + 1) = (p + r) + 1 by omega, hcell,
        BSpline.speleersFunctional_succ_cellAverage_eq_of_deg_le (p + r) hh.ne' n hdeg,
        ← ih, ← heq_eval]
  calc BSpline.speleersLinear (p + q) (fun j ↦ qAverage q (fun t ↦ P.eval t) h (n + j))
      = BSpline.speleersFunctional (p + q) (qAvgFn q (fun t ↦ P.eval t) h) h n := by
          rw [BSpline.speleersFunctional_apply]; congr 1; ext j
          rw [← qAvgFn_at_grid q (fun t ↦ P.eval t) h (n + j), Int.cast_add]
    _ = BSpline.speleersFunctional p (fun t ↦ P.eval t) h n := hfn q

/-- Invariance of the Speleers coefficient functional across any two $q$-average orders `q₁, q₂`
on polynomials of degree `≤ p`. -/
theorem speleersLinear_qAverage_eq_qAverage (p q₁ q₂ : ℕ) {h : ℝ} (hh : 0 < h) (n : ℤ)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    BSpline.speleersLinear (p + q₁) (fun j ↦ qAverage q₁ (fun t ↦ P.eval t) h (n + j)) =
      BSpline.speleersLinear (p + q₂) (fun j ↦ qAverage q₂ (fun t ↦ P.eval t) h (n + j)) :=
  (speleersLinear_qAverage_poly_eq hh n hP).trans
    (speleersLinear_qAverage_poly_eq hh n hP).symm

private lemma speleersLinear_two_eq (v : ℤ → ℝ) :
    BSpline.speleersLinear 2 v =
      -(1 / 8 : ℝ) * v (-1) + (5 / 4 : ℝ) * v 0 - (1 / 8 : ℝ) * v 1 := by
  have hw := speleersWeight_table_one
  rw [BSpline.speleersLinear_apply, show BSpline.speleersNodes 2 = {-1, 0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    BSpline.speleersWeight_neg, hw.2.1, hw.2.2.1]; ring

private lemma speleersLinear_three_eq (v : ℤ → ℝ) :
    BSpline.speleersLinear 3 v =
      -(1 / 6 : ℝ) * v (-1) + (4 / 3 : ℝ) * v 0 - (1 / 6 : ℝ) * v 1 := by
  have hw := speleersWeight_table_one
  rw [BSpline.speleersLinear_apply, show BSpline.speleersNodes 3 = {-1, 0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    BSpline.speleersWeight_neg, hw.2.2.2.1, hw.2.2.2.2.1]; ring

private lemma speleersLinear_four_eq (v : ℤ → ℝ) :
    BSpline.speleersLinear 4 v =
      (47 / 1152 : ℝ) * (v (-2) + v 2) - (107 / 288 : ℝ) * (v (-1) + v 1) +
        (319 / 192 : ℝ) * v 0 := by
  have hw := speleersWeight_table_one
  rw [BSpline.speleersLinear_apply, show BSpline.speleersNodes 4 = {-2, -1, 0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    BSpline.speleersWeight_neg, BSpline.speleersWeight_neg,
    hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1]; ring

private lemma speleersLinear_five_eq (v : ℤ → ℝ) :
    BSpline.speleersLinear 5 v =
      (13 / 240 : ℝ) * (v (-2) + v 2) - (7 / 15 : ℝ) * (v (-1) + v 1) +
        (73 / 40 : ℝ) * v 0 := by
  have hw := speleersWeight_table_one
  rw [BSpline.speleersLinear_apply, show BSpline.speleersNodes 5 = {-2, -1, 0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    BSpline.speleersWeight_neg, BSpline.speleersWeight_neg,
    hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1]; ring

private lemma speleersLinear_seven_eq (v : ℤ → ℝ) :
    BSpline.speleersLinear 7 v =
      -(311 / 15120 : ℝ) * (v (-3) + v 3) + (22 / 105 : ℝ) * (v (-2) + v 2) -
        (1657 / 1680 : ℝ) * (v (-1) + v 1) + (2452 / 945 : ℝ) * v 0 := by
  have hw := speleersWeight_table_one
  rw [BSpline.speleersLinear_apply,
    show BSpline.speleersNodes 7 = {-3, -2, -1, 0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    BSpline.speleersWeight_neg, BSpline.speleersWeight_neg, BSpline.speleersWeight_neg,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring

private lemma stencil_chain {a b c d : ℝ} (h1 : a = b) (h2 : d = c) (heq : a = d) :
    a = b ∧ b = c ∧ c = d := ⟨h1, by linarith, h2.symm⟩

/-- Explicit stencil identity for `(p = 2, q = 1)` relating cell averages and point values on
quadratic polynomials. -/
theorem example_stencil_p2_q1 {h : ℝ} (hh : 0 < h) (n : ℤ) {P : ℝ[X]} (hP : P.natDegree ≤ 2) :
    let fbar : ℤ → ℝ := fun k ↦ qAverage 1 (fun t ↦ P.eval t) h k
    let fval : ℤ → ℝ := fun k ↦ P.eval ((k : ℝ) * h)
    BSpline.speleersLinear 3 (fun j ↦ fbar (n + j)) =
        -(1 / 6 : ℝ) * fbar (n - 1) + (4 / 3 : ℝ) * fbar n - (1 / 6 : ℝ) * fbar (n + 1) ∧
      -(1 / 6 : ℝ) * fbar (n - 1) + (4 / 3 : ℝ) * fbar n - (1 / 6 : ℝ) * fbar (n + 1) =
        -(1 / 8 : ℝ) * fval (n - 1) + (5 / 4 : ℝ) * fval n - (1 / 8 : ℝ) * fval (n + 1) ∧
      -(1 / 8 : ℝ) * fval (n - 1) + (5 / 4 : ℝ) * fval n - (1 / 8 : ℝ) * fval (n + 1) =
        BSpline.speleersLinear 2 (fun j ↦ fval (n + j)) := by
  intro fbar fval
  refine stencil_chain (by rw [speleersLinear_three_eq]; simp [sub_eq_add_neg])
    (by rw [speleersLinear_two_eq]; simp [sub_eq_add_neg]) ?_
  simpa [fbar, fval, BSpline.speleersFunctional_apply] using
    speleersLinear_qAverage_poly_eq (p := 2) (q := 1) hh n hP

/-- Explicit stencil identity for `(p = 3, q = 1)` relating cell averages and point values on
cubic polynomials. -/
theorem example_stencil_p3_q1 {h : ℝ} (hh : 0 < h) (n : ℤ) {P : ℝ[X]} (hP : P.natDegree ≤ 3) :
    let fbar : ℤ → ℝ := fun k ↦ qAverage 1 (fun t ↦ P.eval t) h k
    let fval : ℤ → ℝ := fun k ↦ P.eval ((k : ℝ) * h)
    BSpline.speleersLinear 4 (fun j ↦ fbar (n + j)) =
        (47 / 1152 : ℝ) * (fbar (n - 2) + fbar (n + 2)) -
          (107 / 288 : ℝ) * (fbar (n - 1) + fbar (n + 1)) + (319 / 192 : ℝ) * fbar n ∧
      (47 / 1152 : ℝ) * (fbar (n - 2) + fbar (n + 2)) -
          (107 / 288 : ℝ) * (fbar (n - 1) + fbar (n + 1)) + (319 / 192 : ℝ) * fbar n =
        -(1 / 6 : ℝ) * fval (n - 1) + (4 / 3 : ℝ) * fval n - (1 / 6 : ℝ) * fval (n + 1) ∧
      -(1 / 6 : ℝ) * fval (n - 1) + (4 / 3 : ℝ) * fval n - (1 / 6 : ℝ) * fval (n + 1) =
        BSpline.speleersLinear 3 (fun j ↦ fval (n + j)) := by
  intro fbar fval
  refine stencil_chain (by rw [speleersLinear_four_eq]; simp [sub_eq_add_neg])
    (by rw [speleersLinear_three_eq]; simp [sub_eq_add_neg]) ?_
  simpa [fbar, fval, BSpline.speleersFunctional_apply] using
    speleersLinear_qAverage_poly_eq (p := 3) (q := 1) hh n hP

/-- Explicit stencil identity for `(p = 3, q = 2)` relating 2-averages and point values on
cubic polynomials. -/
theorem example_stencil_p3_q2 {h : ℝ} (hh : 0 < h) (n : ℤ) {P : ℝ[X]} (hP : P.natDegree ≤ 3) :
    let f2 : ℤ → ℝ := fun k ↦ qAverage 2 (fun t ↦ P.eval t) h k
    let fval : ℤ → ℝ := fun k ↦ P.eval ((k : ℝ) * h)
    BSpline.speleersLinear 5 (fun j ↦ f2 (n + j)) =
        (13 / 240 : ℝ) * (f2 (n - 2) + f2 (n + 2)) -
          (7 / 15 : ℝ) * (f2 (n - 1) + f2 (n + 1)) + (73 / 40 : ℝ) * f2 n ∧
      (13 / 240 : ℝ) * (f2 (n - 2) + f2 (n + 2)) -
          (7 / 15 : ℝ) * (f2 (n - 1) + f2 (n + 1)) + (73 / 40 : ℝ) * f2 n =
        -(1 / 6 : ℝ) * fval (n - 1) + (4 / 3 : ℝ) * fval n - (1 / 6 : ℝ) * fval (n + 1) ∧
      -(1 / 6 : ℝ) * fval (n - 1) + (4 / 3 : ℝ) * fval n - (1 / 6 : ℝ) * fval (n + 1) =
        BSpline.speleersLinear 3 (fun j ↦ fval (n + j)) := by
  intro f2 fval
  refine stencil_chain (by rw [speleersLinear_five_eq]; simp [sub_eq_add_neg])
    (by rw [speleersLinear_three_eq]; simp [sub_eq_add_neg]) ?_
  simpa [f2, fval, BSpline.speleersFunctional_apply] using
    speleersLinear_qAverage_poly_eq (p := 3) (q := 2) hh n hP

/-- Explicit stencil identity for `(p = 5, q = 2)` relating 2-averages and point values on
degree-5 polynomials. -/
theorem example_stencil_p5_q2 {h : ℝ} (hh : 0 < h) (n : ℤ) {P : ℝ[X]} (hP : P.natDegree ≤ 5) :
    let f2 : ℤ → ℝ := fun k ↦ qAverage 2 (fun t ↦ P.eval t) h k
    let fval : ℤ → ℝ := fun k ↦ P.eval ((k : ℝ) * h)
    BSpline.speleersLinear 7 (fun j ↦ f2 (n + j)) =
        -(311 / 15120 : ℝ) * (f2 (n - 3) + f2 (n + 3)) +
          (22 / 105 : ℝ) * (f2 (n - 2) + f2 (n + 2)) -
          (1657 / 1680 : ℝ) * (f2 (n - 1) + f2 (n + 1)) + (2452 / 945 : ℝ) * f2 n ∧
      -(311 / 15120 : ℝ) * (f2 (n - 3) + f2 (n + 3)) +
          (22 / 105 : ℝ) * (f2 (n - 2) + f2 (n + 2)) -
          (1657 / 1680 : ℝ) * (f2 (n - 1) + f2 (n + 1)) + (2452 / 945 : ℝ) * f2 n =
        (13 / 240 : ℝ) * (fval (n - 2) + fval (n + 2)) -
          (7 / 15 : ℝ) * (fval (n - 1) + fval (n + 1)) + (73 / 40 : ℝ) * fval n ∧
      (13 / 240 : ℝ) * (fval (n - 2) + fval (n + 2)) -
          (7 / 15 : ℝ) * (fval (n - 1) + fval (n + 1)) + (73 / 40 : ℝ) * fval n =
        BSpline.speleersLinear 5 (fun j ↦ fval (n + j)) := by
  intro f2 fval
  refine stencil_chain (by rw [speleersLinear_seven_eq]; simp [sub_eq_add_neg])
    (by rw [speleersLinear_five_eq]; simp [sub_eq_add_neg]) ?_
  simpa [f2, fval, BSpline.speleersFunctional_apply] using
    speleersLinear_qAverage_poly_eq (p := 5) (q := 2) hh n hP

/-! ### 4. Operator Equivalence and Exact Polynomial Reproduction -/

/-- For `P.natDegree ≤ p` and `0 < h`, `qQuasiInterp p q P h` agrees pointwise with
`BSpline.speleersQuasiInterp p P h`. -/
theorem qQuasiInterp_poly_eq_speleersQuasiInterp (p q : ℕ) {h : ℝ} (hh : 0 < h)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) (x : ℝ) :
    qQuasiInterp p q (fun t ↦ P.eval t) h x =
      BSpline.speleersQuasiInterp p (fun t ↦ P.eval t) h x := by
  rw [qQuasiInterp_apply, BSpline.speleersQuasiInterp_apply]
  refine tsum_congr fun n ↦ ?_
  rw [speleersLinear_qAverage_poly_eq hh n hP]

/-- Exact reproduction of polynomials of degree `≤ p` by `qQuasiInterp p q` for `0 < h`. -/
theorem qQuasiInterp_poly_eq (p q : ℕ) {h : ℝ} (hh : 0 < h)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) (x : ℝ) :
    qQuasiInterp p q (fun t ↦ P.eval t) h x = P.eval x := by
  rw [qQuasiInterp_poly_eq_speleersQuasiInterp p q hh hP x]
  exact BSpline.speleersQuasiInterp_poly_eq p hh.ne' hP x

/-! ### 5. Error Estimate, Asymptotics, and Point-Value Specialization -/

private lemma qQuasiInterp_eq_sum_active (p q : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    qQuasiInterp p q f h x = ∑ n ∈ BSpline.activeCardinalIndices p (x / h),
      BSpline.speleersLinear (p + q) (fun j ↦ qAverage q f h (n + j)) *
        BSpline.cardinalBasis p (x / h - (n : ℝ)) := by
  rw [qQuasiInterp_apply]
  exact tsum_eq_sum fun n hn ↦ by
    by_contra hne
    exact hn (BSpline.mem_activeCardinalIndices_of_ne_zero (right_ne_zero_of_mul hne))

private lemma abs_sub_div_le_of_mem_activeCardinalIndices {p : ℕ} {y : ℝ} {n : ℤ}
    (hn : n ∈ BSpline.activeCardinalIndices p y) :
    |(n : ℝ) - y| ≤ ((p : ℝ) + 1) / 2 := by
  rw [BSpline.activeCardinalIndices_def, Finset.mem_Icc] at hn
  have h1 := Int.floor_le (y + ((p : ℝ) + 1) / 2)
  have h2 := Int.lt_floor_add_one (y + ((p : ℝ) + 1) / 2)
  have hn1 : (⌊y + ((p : ℝ) + 1) / 2⌋ : ℝ) - (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hn2 : (n : ℝ) ≤ (⌊y + ((p : ℝ) + 1) / 2⌋ : ℝ) := by exact_mod_cast hn.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integrable_mul_qKernelScaled_of_continuousOn {r : ℕ} {h : ℝ} (hh : 0 < h)
    {k : ℤ} {a b : ℝ} (_hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ t : ℝ, qKernelScaled (r + 1) h (t - (k : ℝ) * h) ≠ 0 → t ∈ Set.Icc a b) :
    Integrable (fun t : ℝ ↦ g t * qKernelScaled (r + 1) h (t - (k : ℝ) * h)) := by
  have hind : (Set.Icc a b).indicator
      (fun t : ℝ ↦ g t * qKernelScaled (r + 1) h (t - (k : ℝ) * h)) =
      fun t : ℝ ↦ g t * qKernelScaled (r + 1) h (t - (k : ℝ) * h) := by
    ext t
    by_cases ht : t ∈ Set.Icc a b
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]
      by_contra hne
      exact ht (hsupp t (right_ne_zero_of_mul (Ne.symm hne)))
  rw [← hind, integrable_indicator_iff measurableSet_Icc]
  obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hae : AEStronglyMeasurable
      (fun t : ℝ ↦ g t * qKernelScaled (r + 1) h (t - (k : ℝ) * h))
      (volume.restrict (Set.Icc a b)) :=
    (hg.aestronglyMeasurable measurableSet_Icc).mul (Measurable.aestronglyMeasurable (by
      simp_rw [qKernelScaled_apply, qKernel_succ]
      exact measurable_const.mul ((BSpline.measurable_cardinalBasis r).comp
        ((measurable_id.sub_const _).div_const h))))
  refine IntegrableOn.of_bound measure_Icc_lt_top hae (M_g * h⁻¹) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hMg_t : |g t| ≤ M_g := by simpa [Real.norm_eq_abs] using hMg t ht
  rw [Real.norm_eq_abs, abs_mul, qKernelScaled_apply, qKernel_succ, abs_mul,
    abs_of_pos (inv_pos.mpr hh), abs_of_nonneg (BSpline.cardinalBasis_nonneg r _)]
  calc |g t| * (h⁻¹ * BSpline.cardinalBasis r ((t - (k : ℝ) * h) / h))
      ≤ M_g * (h⁻¹ * 1) := mul_le_mul hMg_t
        (mul_le_mul_of_nonneg_left (BSpline.cardinalBasis_le_one r _) (inv_nonneg.mpr hh.le))
        (mul_nonneg (inv_nonneg.mpr hh.le) (BSpline.cardinalBasis_nonneg r _))
        ((abs_nonneg _).trans hMg_t)
    _ = M_g * h⁻¹ := by ring

private noncomputable def taylorPolyWithin (f : ℝ → ℝ) (p : ℕ) (s : Set ℝ) (x₀ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (p + 1),
    Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDerivWithin k f s x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ k

private lemma natDegree_taylorPolyWithin_le (f : ℝ → ℝ) (p : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    (taylorPolyWithin f p s x₀).natDegree ≤ p := by
  rw [taylorPolyWithin]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le).trans (by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]))

private lemma eval_taylorPolyWithin (f : ℝ → ℝ) (p : ℕ) (s : Set ℝ) (x₀ t : ℝ) :
    (taylorPolyWithin f p s x₀).eval t = taylorWithinEval f p s x₀ t := by
  rw [taylorPolyWithin, Polynomial.eval_finsetSum, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul]
  ring

private lemma taylorPolyWithin_remainder_bound {f : ℝ → ℝ} {p : ℕ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (p + 1) f (Set.Icc a b)) {x₀ t : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    let tildeΩ : Set ℝ := Set.Icc a b
    let C : ℝ :=
      sSup ((fun y ↦ |iteratedDerivWithin (p + 1) f tildeΩ y|) '' tildeΩ) /
        (((p + 1).factorial : ℕ) : ℝ)
    |f t - (taylorPolyWithin f p tildeΩ x₀).eval t| ≤ C * |t - x₀| ^ (p + 1) := by
  intro tildeΩ C
  have huniq : UniqueDiffOn ℝ tildeΩ := uniqueDiffOn_Icc hab
  have hbdd : BddAbove ((fun y ↦ |iteratedDerivWithin (p + 1) f tildeΩ y|) '' tildeΩ) :=
    isCompact_Icc.bddAbove_image (hf.continuousOn_iteratedDerivWithin le_rfl huniq).abs
  have hC0 : 0 ≤ C :=
    div_nonneg (le_csSup_of_le hbdd ⟨x₀, hx₀, rfl⟩ (abs_nonneg _)) (by positivity)
  rcases eq_or_ne x₀ t with rfl | hne
  · rw [eval_taylorPolyWithin, taylorWithinEval_self, sub_self, abs_zero, sub_self, abs_zero,
      zero_pow (Nat.succ_ne_zero p), mul_zero]
  · have hsub : Set.uIcc x₀ t ⊆ tildeΩ := Set.uIcc_subset_Icc hx₀ ht
    have hu_uIcc : UniqueDiffOn ℝ (Set.uIcc x₀ t) := uniqueDiffOn_uIcc hne
    have hf_uIcc : ContDiffOn ℝ (p + 1) f (Set.uIcc x₀ t) := hf.mono hsub
    have hf'_uIcc : DifferentiableOn ℝ (iteratedDerivWithin p f (Set.uIcc x₀ t))
        (Set.uIoo x₀ t) :=
      (hf_uIcc.differentiableOn_iteratedDerivWithin (by norm_cast; exact Nat.lt_succ_self p)
        hu_uIcc).mono Set.Ioo_subset_Icc_self
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne hf_uIcc.of_succ hf'_uIcc
    have htaylor_eq : taylorWithinEval f p (Set.uIcc x₀ t) x₀ t =
        (taylorPolyWithin f p tildeΩ x₀).eval t := by
      rw [eval_taylorPolyWithin, taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1; simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub hu_uIcc huniq (hf.of_le (by norm_cast; omega))
        Set.left_mem_uIcc]
    have hderiv_eq : iteratedDerivWithin (p + 1) f (Set.uIcc x₀ t) x' =
        iteratedDerivWithin (p + 1) f tildeΩ x' := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact congrArg (fun L ↦ L (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub hu_uIcc huniq hf (Set.Ioo_subset_Icc_self hx'))
    rw [← htaylor_eq, hrem, hderiv_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast,
      mul_div_right_comm]
    dsimp [C]; gcongr; exact le_csSup hbdd ⟨x', hsub (Set.Ioo_subset_Icc_self hx'), rfl⟩

/-- **Pointwise error estimate**: for `0 < h` and `f ∈ C^{p+1}(tildeΩ)`, `qQuasiInterp p q f h`
achieves the exact `O(h^{p+1})` bound over `Ω = [-N * h, N * h]`. -/
theorem qQuasiInterp_error_bound (p q N : ℕ) {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (p + 1) f
      (Set.Icc
        (-((q : ℝ) / 2 + (N : ℝ) + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)) * h)
        (((q : ℝ) / 2 + (N : ℝ) + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)) * h))) :
    let M : ℝ := (q : ℝ) / 2 + (N : ℝ) + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)
    let Ω : Set ℝ := Set.Icc (-(N : ℝ) * h) ((N : ℝ) * h)
    let tildeΩ : Set ℝ := Set.Icc (-M * h) (M * h)
    let C : ℝ :=
      sSup ((fun y ↦ |iteratedDerivWithin (p + 1) f tildeΩ y|) '' tildeΩ) /
        (((p + 1).factorial : ℕ) : ℝ)
    let α : ℝ := ((q : ℝ) / 2 + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)) ^ (p + 1)
    ∀ x ∈ Ω, |f x - qQuasiInterp p q f h x| ≤
      (((p : ℝ) + 2) * α * speleersNorm (p + q) + 1) * C * h ^ (p + 1) := by
  intro M Ω tildeΩ C α x₀ hx₀
  have hMpos : 0 < M := by dsimp [M]; positivity
  have htilde_lt : -M * h < M * h := by nlinarith
  have hbdd : BddAbove ((fun y ↦ |iteratedDerivWithin (p + 1) f tildeΩ y|) '' tildeΩ) :=
    isCompact_Icc.bddAbove_image
      (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc htilde_lt)).abs
  have hx₀_tilde : x₀ ∈ tildeΩ := by
    rw [Set.mem_Icc] at hx₀ ⊢
    have hMN : (N : ℝ) ≤ M := by
      dsimp [M]; linarith [show (0 : ℝ) ≤ (q : ℝ) / 2 + ((p : ℝ) + 1) / 2 +
        (((p + q) / 2 : ℕ) : ℝ) by positivity]
    exact ⟨by nlinarith [hx₀.1], by nlinarith [hx₀.2]⟩
  have hC0 : 0 ≤ C :=
    div_nonneg (le_csSup_of_le hbdd ⟨x₀, hx₀_tilde, rfl⟩ (abs_nonneg _)) (by positivity)
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  let P : ℝ[X] := taylorPolyWithin f p tildeΩ x₀
  have hPdeg : P.natDegree ≤ p := natDegree_taylorPolyWithin_le f p tildeΩ x₀
  have hPx₀ : P.eval x₀ = f x₀ := by dsimp [P]; rw [eval_taylorPolyWithin, taylorWithinEval_self]
  have hR_bound : ∀ t ∈ tildeΩ, |f t - P.eval t| ≤ C * |t - x₀| ^ (p + 1) := fun t ht ↦
    taylorPolyWithin_remainder_bound htilde_lt hf hx₀_tilde ht
  have havg_diff : ∀ n ∈ BSpline.activeCardinalIndices p (x₀ / h),
      ∀ j ∈ BSpline.speleersNodes (p + q),
        |qAverage q f h (n + j) - qAverage q (fun t ↦ P.eval t) h (n + j)| ≤
          α * C * h ^ (p + 1) := by
    intro n hn j hj
    have hn_le : |(n : ℝ) - x₀ / h| ≤ ((p : ℝ) + 1) / 2 :=
      abs_sub_div_le_of_mem_activeCardinalIndices hn
    have hj_le : |(j : ℝ)| ≤ (((p + q) / 2 : ℕ) : ℝ) := by
      rw [BSpline.mem_speleersNodes] at hj
      exact abs_le.mpr
        ⟨by simpa only [Int.cast_neg, Int.cast_natCast] using Int.cast_le (R := ℝ).mpr hj.1,
         by simpa only [Int.cast_natCast] using Int.cast_le (R := ℝ).mpr hj.2⟩
    have hx₀_abs : |x₀| ≤ (N : ℝ) * h := by
      rw [Set.mem_Icc] at hx₀; exact abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    cases q with
    | zero =>
      simp only [qAverage_zero, Nat.cast_zero, zero_div, zero_add] at *
      let t : ℝ := ((n + j : ℤ) : ℝ) * h
      have htx₀ : |t - x₀| ≤ (((p : ℝ) + 1) / 2 + (((p + 0) / 2 : ℕ) : ℝ)) * h := by
        have h1 : |(n : ℝ) + (j : ℝ) - x₀ / h| ≤
            ((p : ℝ) + 1) / 2 + (((p + 0) / 2 : ℕ) : ℝ) :=
          calc |(n : ℝ) + (j : ℝ) - x₀ / h| = |((n : ℝ) - x₀ / h) + (j : ℝ)| := by ring_nf
            _ ≤ |(n : ℝ) - x₀ / h| + |(j : ℝ)| := abs_add_le _ _
            _ ≤ ((p : ℝ) + 1) / 2 + (((p + 0) / 2 : ℕ) : ℝ) := add_le_add hn_le hj_le
        rw [show t - x₀ = ((n : ℝ) + (j : ℝ) - x₀ / h) * h by
          dsimp [t]; push_cast; field_simp [hh.ne'], abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_right h1 hh.le
      have htabs : |t| ≤ M * h := calc
        |t| = |x₀ + (t - x₀)| := by ring_nf
        _ ≤ |x₀| + |t - x₀| := abs_add_le _ _
        _ ≤ (N : ℝ) * h + (((p : ℝ) + 1) / 2 + (((p + 0) / 2 : ℕ) : ℝ)) * h :=
            add_le_add hx₀_abs htx₀
        _ = M * h := by dsimp [M]; simp only [Nat.cast_zero, zero_div, zero_add]; ring
      have hRt := hR_bound t
        ⟨by linarith [(abs_le.mp htabs).1], by linarith [(abs_le.mp htabs).2]⟩
      have hpow : |t - x₀| ^ (p + 1) ≤ α * h ^ (p + 1) := by
        dsimp [α]; simp only [Nat.cast_zero, zero_div, zero_add]
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) htx₀ (p + 1)
      exact hRt.trans ((mul_le_mul_of_nonneg_left hpow hC0).trans_eq (by ring))
    | succ r =>
      have hk_loc : ∀ t : ℝ, qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h) ≠ 0 →
          |t - x₀| ≤ ((r + 1 : ℕ) / 2 + ((p : ℝ) + 1) / 2 +
            (((p + (r + 1)) / 2 : ℕ) : ℝ)) * h ∧ t ∈ tildeΩ := by
        intro t ht
        rw [qKernelScaled_apply, qKernel_succ] at ht
        have hb := BSpline.support_cardinalBasis_subset_Icc r (right_ne_zero_of_mul ht)
        rw [Set.mem_Icc] at hb; push_cast at hb
        have hz_le : |t / h - ((n : ℝ) + (j : ℝ))| ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
          rw [show t / h - ((n : ℝ) + (j : ℝ)) = (t - ((n + j : ℤ) : ℝ) * h) / h by
            push_cast; field_simp [hh.ne']]
          push_cast; exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
        have hfrac : |t / h - x₀ / h| ≤ ((r + 1 : ℕ) : ℝ) / 2 + ((p : ℝ) + 1) / 2 +
            (((p + (r + 1)) / 2 : ℕ) : ℝ) :=
          calc |t / h - x₀ / h|
              = |(t / h - ((n : ℝ) + (j : ℝ))) + (((n : ℝ) - x₀ / h) + (j : ℝ))| := by ring_nf
            _ ≤ |t / h - ((n : ℝ) + (j : ℝ))| + (|(n : ℝ) - x₀ / h| + |(j : ℝ)|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ _ := by linarith [add_le_add hz_le (add_le_add hn_le hj_le)]
        have htx₀ : |t - x₀| ≤ (((r + 1 : ℕ) : ℝ) / 2 + ((p : ℝ) + 1) / 2 +
            (((p + (r + 1)) / 2 : ℕ) : ℝ)) * h := by
          rw [show t - x₀ = (t / h - x₀ / h) * h by field_simp [hh.ne'], abs_mul, abs_of_pos hh]
          exact mul_le_mul_of_nonneg_right hfrac hh.le
        have htabs : |t| ≤ M * h := calc
          |t| = |x₀ + (t - x₀)| := by ring_nf
          _ ≤ |x₀| + |t - x₀| := abs_add_le _ _
          _ ≤ M * h := by dsimp [M]; linarith [add_le_add hx₀_abs htx₀]
        exact ⟨htx₀, ⟨by linarith [(abs_le.mp htabs).1], by linarith [(abs_le.mp htabs).2]⟩⟩
      have hsupp_t : ∀ t : ℝ, qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h) ≠ 0 →
          t ∈ tildeΩ := fun t ht ↦ (hk_loc t ht).2
      have hf_int := integrable_mul_qKernelScaled_of_continuousOn hh htilde_lt.le
        hf.continuousOn hsupp_t
      have hP_int := integrable_mul_qKernelScaled_of_continuousOn hh htilde_lt.le
        P.continuous.continuousOn hsupp_t
      have h1_int : Integrable
          (fun t : ℝ ↦ qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h)) := by
        simpa only [one_mul] using integrable_mul_qKernelScaled_of_continuousOn hh htilde_lt.le
          (continuousOn_const (c := (1 : ℝ))) hsupp_t
      rw [qAverage_succ, qAverage_succ, ← integral_sub hf_int hP_int,
        show (fun t : ℝ ↦ f t * qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h) -
            P.eval t * qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h)) =
          fun t ↦ (f t - P.eval t) * qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h) from
            funext fun t ↦ by ring]
      have hnorm_le :
          ∀ t : ℝ, ‖(f t - P.eval t) * qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h)‖ ≤
            (α * C * h ^ (p + 1)) * qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h) := by
        intro t; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (qKernelScaled_nonneg (r + 1) hh _)]
        by_cases hq0 : qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h) = 0
        · rw [hq0, mul_zero, mul_zero]
        · obtain ⟨htx₀, ht_tilde⟩ := hk_loc t hq0
          have hpow : |t - x₀| ^ (p + 1) ≤ α * h ^ (p + 1) := by
            dsimp [α]; rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) htx₀ (p + 1)
          have hR_alpha : |f t - P.eval t| ≤ α * C * h ^ (p + 1) :=
            (hR_bound t ht_tilde).trans ((mul_le_mul_of_nonneg_left hpow hC0).trans_eq (by ring))
          exact mul_le_mul_of_nonneg_right hR_alpha (qKernelScaled_nonneg (r + 1) hh _)
      have hdiff_int : Integrable
          (fun t ↦ (f t - P.eval t) * qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h)) :=
        (hf_int.sub hP_int).congr (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)
      calc |∫ t : ℝ, (f t - P.eval t) * qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h)|
          = ‖∫ t : ℝ, (f t - P.eval t) *
              qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t : ℝ, ‖(f t - P.eval t) *
              qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (α * C * h ^ (p + 1)) *
              qKernelScaled (r + 1) h (t - ((n + j : ℤ) : ℝ) * h) :=
            integral_mono hdiff_int.norm (h1_int.const_mul _) hnorm_le
        _ = α * C * h ^ (p + 1) := by
            rw [integral_const_mul, integral_sub_right_eq_self (qKernelScaled (r + 1) h),
              integral_qKernelScaled_eq_one (Nat.succ_pos r) hh, mul_one]
  have hlin_diff : ∀ n ∈ BSpline.activeCardinalIndices p (x₀ / h),
      |BSpline.speleersLinear (p + q) (fun j ↦ qAverage q f h (n + j)) -
        BSpline.speleersLinear (p + q) (fun j ↦ qAverage q (fun t ↦ P.eval t) h (n + j))| ≤
        speleersNorm (p + q) * (α * C * h ^ (p + 1)) := fun n hn ↦ by
    rw [BSpline.speleersLinear_apply, BSpline.speleersLinear_apply, ← Finset.sum_sub_distrib,
      speleersNorm_def, Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (havg_diff n hn j hj) (abs_nonneg _)
  have hQ_sub : |f x₀ - qQuasiInterp p q f h x₀| ≤
      speleersNorm (p + q) * (α * C * h ^ (p + 1)) := by
    rw [abs_sub_comm, ← hPx₀, ← qQuasiInterp_poly_eq p q hh hPdeg x₀,
      qQuasiInterp_eq_sum_active, qQuasiInterp_eq_sum_active, ← Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← mul_one (speleersNorm (p + q) * (α * C * h ^ (p + 1))),
      ← BSpline.sum_cardinalBasis_active_eq_one p (x₀ / h), Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (BSpline.cardinalBasis_nonneg p _)]
    exact mul_le_mul_of_nonneg_right (hlin_diff n hn) (BSpline.cardinalBasis_nonneg p _)
  have hnonneg : 0 ≤ α * speleersNorm (p + q) * C * h ^ (p + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hα0 (speleersNorm_nonneg _)) hC0) (pow_nonneg hh.le _)
  have hp2 : (1 : ℝ) ≤ (p : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (p : ℝ) by positivity]
  calc |f x₀ - qQuasiInterp p q f h x₀|
      ≤ 1 * (α * speleersNorm (p + q) * C * h ^ (p + 1)) := by linarith [hQ_sub]
    _ ≤ ((p : ℝ) + 2) * (α * speleersNorm (p + q) * C * h ^ (p + 1)) :=
        mul_le_mul_of_nonneg_right hp2 hnonneg
    _ ≤ ((p : ℝ) + 2) * (α * speleersNorm (p + q) * C * h ^ (p + 1)) + C * h ^ (p + 1) :=
        le_add_of_nonneg_right (mul_nonneg hC0 (pow_nonneg hh.le _))
    _ = (((p : ℝ) + 2) * α * speleersNorm (p + q) + 1) * C * h ^ (p + 1) := by ring

/-- Uniform supremum error bound on `Ω = [-N * h, N * h]` for `qQuasiInterp p q f h`. -/
theorem qQuasiInterp_sSup_error_bound (p q N : ℕ) {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (p + 1) f
      (Set.Icc
        (-((q : ℝ) / 2 + (N : ℝ) + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)) * h)
        (((q : ℝ) / 2 + (N : ℝ) + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)) * h))) :
    let M : ℝ := (q : ℝ) / 2 + (N : ℝ) + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)
    let Ω : Set ℝ := Set.Icc (-(N : ℝ) * h) ((N : ℝ) * h)
    let tildeΩ : Set ℝ := Set.Icc (-M * h) (M * h)
    let C : ℝ :=
      sSup ((fun y ↦ |iteratedDerivWithin (p + 1) f tildeΩ y|) '' tildeΩ) /
        (((p + 1).factorial : ℕ) : ℝ)
    let α : ℝ := ((q : ℝ) / 2 + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)) ^ (p + 1)
    sSup ((fun x ↦ |f x - qQuasiInterp p q f h x|) '' Ω) ≤
      (((p : ℝ) + 2) * α * speleersNorm (p + q) + 1) * C * h ^ (p + 1) := by
  intro M Ω tildeΩ C α
  refine csSup_le
    ⟨|f 0 - qQuasiInterp p q f h 0|, 0, Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, rfl⟩ ?_
  rintro y ⟨x, hx, rfl⟩; exact qQuasiInterp_error_bound p q N hh f hf x hx

/-- Asymptotic $O(h^{p+1})$ error convergence of `qQuasiInterp p q f h` on any compact symmetric
interval `[-A, A]` as `h → 0⁺`. -/
theorem qQuasiInterp_isBigO (p q : ℕ) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (Set.Icc (-(A + δ)) (A + δ))) :
    (fun h : ℝ ↦ sSup ((fun x ↦ |f x - qQuasiInterp p q f h x|) '' Set.Icc (-A) A))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (p + 1)) := by
  let R : ℝ := (q : ℝ) / 2 + 1 + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)
  have hRpos : 0 < R := by dsimp [R]; positivity
  let h₀ : ℝ := δ / R
  let S₀ : Set ℝ := Set.Icc (-(A + δ)) (A + δ)
  have huniq₀ : UniqueDiffOn ℝ S₀ := uniqueDiffOn_Icc (by linarith)
  have hbdd₀ : BddAbove ((fun y ↦ |iteratedDerivWithin (p + 1) f S₀ y|) '' S₀) :=
    isCompact_Icc.bddAbove_image (hf.continuousOn_iteratedDerivWithin le_rfl huniq₀).abs
  let C₀ : ℝ :=
    sSup ((fun y ↦ |iteratedDerivWithin (p + 1) f S₀ y|) '' S₀) /
      (((p + 1).factorial : ℕ) : ℝ)
  let α : ℝ := ((q : ℝ) / 2 + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)) ^ (p + 1)
  let K₀ : ℝ := (((p : ℝ) + 2) * α * speleersNorm (p + q) + 1) * C₀
  refine Asymptotics.IsBigO.of_bound K₀ ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hδ hRpos)),
    self_mem_nhdsWithin] with h hh_lt hh_pos
  change h < h₀ at hh_lt; change 0 < h at hh_pos
  let N : ℕ := Nat.ceil (A / h)
  have hNA : A ≤ (N : ℝ) * h := (div_le_iff₀ hh_pos).mp (Nat.le_ceil (A / h))
  have hNA_upper : (N : ℝ) * h ≤ A + h := by
    rcases eq_or_lt_of_le hA with rfl | hApos
    · simp [N, hh_pos.le]
    · have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hApos.le hh_pos.le)) hh_pos
      rw [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this; exact this.le
  let M : ℝ := (q : ℝ) / 2 + (N : ℝ) + ((p : ℝ) + 1) / 2 + (((p + q) / 2 : ℕ) : ℝ)
  let tildeΩ : Set ℝ := Set.Icc (-M * h) (M * h)
  have hM_bound : M * h ≤ A + δ := by
    have hRh : R * h ≤ δ := by
      have : h * R ≤ h₀ * R := mul_le_mul_of_nonneg_right hh_lt.le hRpos.le
      rw [show h₀ * R = δ by dsimp [h₀]; field_simp [hRpos.ne']] at this; linarith
    have hMR : M * h = (R - 1) * h + (N : ℝ) * h := by dsimp [M, R]; ring
    linarith
  have hsub_tilde : tildeΩ ⊆ S₀ := Set.Icc_subset_Icc (by linarith) hM_bound
  have hsub_Ω : Set.Icc (-A) A ⊆ Set.Icc (-(N : ℝ) * h) ((N : ℝ) * h) :=
    Set.Icc_subset_Icc (by linarith) hNA
  have hMpos : 0 < M := by dsimp [M]; positivity
  have huniq_tilde : UniqueDiffOn ℝ tildeΩ := uniqueDiffOn_Icc (by nlinarith)
  have hpt := qQuasiInterp_error_bound p q N hh_pos f (hf.mono hsub_tilde)
  have hC_le :
      sSup ((fun y ↦ |iteratedDerivWithin (p + 1) f tildeΩ y|) '' tildeΩ) /
          (((p + 1).factorial : ℕ) : ℝ) ≤ C₀ := by
    refine div_le_div_of_nonneg_right (csSup_le
      ⟨|iteratedDerivWithin (p + 1) f tildeΩ 0|, 0, Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
        rfl⟩ ?_) (by positivity)
    rintro _ ⟨y, hy, rfl⟩
    have hderiv_eq : iteratedDerivWithin (p + 1) f tildeΩ y =
        iteratedDerivWithin (p + 1) f S₀ y := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact congrArg (fun L ↦ L (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub_tilde huniq_tilde huniq₀ hf hy)
    dsimp only; rw [hderiv_eq]; exact le_csSup hbdd₀ ⟨y, hsub_tilde hy, rfl⟩
  have hpt_K₀ : ∀ x ∈ Set.Icc (-A) A, |f x - qQuasiInterp p q f h x| ≤ K₀ * h ^ (p + 1) := by
    intro x hx; refine (hpt x (hsub_Ω hx)).trans ?_; dsimp [K₀]
    have hpow0 : 0 ≤ h ^ (p + 1) := pow_nonneg hh_pos.le _
    have hpref0 : 0 ≤ ((p : ℝ) + 2) * α * speleersNorm (p + q) + 1 :=
      add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by dsimp [α]; positivity))
        (speleersNorm_nonneg _)) zero_le_one
    gcongr
  have hsup_le : sSup ((fun x ↦ |f x - qQuasiInterp p q f h x|) '' Set.Icc (-A) A) ≤
      K₀ * h ^ (p + 1) :=
    csSup_le ⟨|f 0 - qQuasiInterp p q f h 0|, 0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hpt_K₀ x hx)
  have hsup_nonneg : 0 ≤ sSup ((fun x ↦ |f x - qQuasiInterp p q f h x|) '' Set.Icc (-A) A) :=
    le_csSup_of_le ⟨K₀ * h ^ (p + 1), by rintro _ ⟨x, hx, rfl⟩; exact hpt_K₀ x hx⟩
      ⟨0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, rfl⟩ (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nonneg, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hh_pos.le _)]
  exact hsup_le

/-- Classical point-value Speleers quasi-interpolation reproduces degree-`p` polynomials and
achieves $O(h^{p+1})$ approximation order on compact intervals (obtained by specializing
`qQuasiInterp` at `q = 0`). -/
theorem speleersQuasiInterp_poly_and_error (p : ℕ) :
    (∀ {P : ℝ[X]}, P.natDegree ≤ p → ∀ {h : ℝ}, h ≠ 0 → ∀ x : ℝ,
      BSpline.speleersQuasiInterp p (fun t ↦ P.eval t) h x = P.eval x) ∧
    (∀ {A δ : ℝ}, 0 ≤ A → 0 < δ → ∀ {f : ℝ → ℝ},
      ContDiffOn ℝ (p + 1) f (Set.Icc (-(A + δ)) (A + δ)) →
      (fun h : ℝ ↦ sSup ((fun x ↦ |f x - BSpline.speleersQuasiInterp p f h x|) ''
        Set.Icc (-A) A)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (p + 1))) := by
  refine ⟨fun {_} hP {_} hh x ↦ BSpline.speleersQuasiInterp_poly_eq p hh hP x, ?_⟩
  intro A δ hA hδ f hf
  simpa only [qQuasiInterp_zero] using qQuasiInterp_isBigO p 0 hA hδ hf

/-- Non-vacuity witness for `qQuasiInterp_error_bound` on `p = 1, q = 1, N = 1, h = 1` and
`f x = x^2`, exhibiting strictly positive error `1 / 6` at `x = 0` inside the proven bound. -/
theorem exists_qQuasiInterp_error_bound_nonvacuous :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let M : ℝ := (1 : ℝ) / 2 + 1 + ((1 : ℝ) + 1) / 2 + (((1 + 1) / 2 : ℕ) : ℝ)
    let tildeΩ : Set ℝ := Set.Icc (-M * 1) (M * 1)
    let C : ℝ :=
      sSup ((fun y ↦ |iteratedDerivWithin (1 + 1) f tildeΩ y|) '' tildeΩ) /
        (((1 + 1).factorial : ℕ) : ℝ)
    let α : ℝ := ((1 : ℝ) / 2 + ((1 : ℝ) + 1) / 2 + (((1 + 1) / 2 : ℕ) : ℝ)) ^ (1 + 1)
    ContDiffOn ℝ (1 + 1) f tildeΩ ∧
      (0 : ℝ) ∈ Set.Icc (-(1 : ℕ) * (1 : ℝ)) ((1 : ℕ) * (1 : ℝ)) ∧
      |f 0 - qQuasiInterp 1 1 f 1 0| = 1 / 6 ∧
      (0 : ℝ) < |f 0 - qQuasiInterp 1 1 f 1 0| ∧
      |f 0 - qQuasiInterp 1 1 f 1 0| ≤
        (((1 : ℝ) + 2) * α * speleersNorm (1 + 1) + 1) * C * (1 : ℝ) ^ (1 + 1) := by
  intro f M tildeΩ C α
  have hcont : ContDiffOn ℝ (1 + 1) f tildeΩ := (contDiff_id.pow 2).contDiffOn
  have h0 : (0 : ℝ) ∈ Set.Icc (-(1 : ℕ) * (1 : ℝ)) ((1 : ℕ) * (1 : ℝ)) := by norm_num
  have hbound : |f 0 - qQuasiInterp 1 1 f 1 0| ≤
      (((1 : ℝ) + 2) * α * speleersNorm (1 + 1) + 1) * C * (1 : ℝ) ^ (1 + 1) := by
    have hpt := qQuasiInterp_error_bound 1 1 1 zero_lt_one f
      (by simpa only [Nat.cast_one] using hcont) 0 h0
    simpa only [Nat.cast_one] using hpt
  have havg_sq : ∀ n : ℤ, qAverage 1 f 1 n = (n : ℝ) ^ 2 + 1 / 12 := fun n ↦ by
    rw [qAverage_one_eq_cellAverage f zero_lt_one n, BSpline.cellAverage_apply, inv_one, one_mul]
    simp [f, integral_pow]; ring_nf
  have hq0 : qQuasiInterp 1 1 f 1 0 = -(1 / 6 : ℝ) := by
    rw [qQuasiInterp_eq_sum_active]
    have hact : BSpline.activeCardinalIndices 1 (0 / 1) = {0, 1} := by
      rw [BSpline.activeCardinalIndices_def]; norm_num; decide
    rw [hact, Finset.sum_pair (by decide)]
    have hL0 : BSpline.speleersLinear 2 (fun j ↦ qAverage 1 f 1 (0 + j)) = -(1 / 6 : ℝ) := by
      rw [speleersLinear_two_eq]; simp only [zero_add, havg_sq, Int.cast_neg, Int.cast_one,
        Int.cast_zero]; ring
    have hb_0 : BSpline.cardinalBasis 1 (0 / 1 - ((0 : ℤ) : ℝ)) = 1 := by
      rw [BSpline.cardinalBasis_one_apply]; norm_num
    have hb_1 : BSpline.cardinalBasis 1 (0 / 1 - ((1 : ℤ) : ℝ)) = 0 := by
      rw [BSpline.cardinalBasis_one_apply]; norm_num
    rw [hL0, hb_0, hb_1, mul_one, mul_zero, add_zero]
  have herr : |f 0 - qQuasiInterp 1 1 f 1 0| = 1 / 6 := by rw [hq0]; norm_num [f]
  exact ⟨hcont, h0, herr, by rw [herr]; norm_num, hbound⟩

end Papers.arxiv_2112_10119
