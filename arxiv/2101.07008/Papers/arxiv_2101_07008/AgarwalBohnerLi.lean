module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Agarwal–Bohner–Li Positive-Solution Existence Criterion

Unconditional Lean 4 formalization of the Agarwal–Bohner–Li existence criterion for positive
solutions to half-linear second-order ordinary differential equations of the form
`(a(r) * (y'(r)) ^ (p - 1))' + b(r) * (y(r)) ^ (p - 1) = 0` on `[r₀, ∞)`, proved in Lean with
standard axioms via monotone fixed-point iteration and dominated convergence.

## Main declarations

* `Papers.arxiv_2101_07008.ablPhi`: the tail integral `r ↦ 2 * ∫ s in Set.Ici r, b s`,
  together with its definition, evaluation, nonnegativity, positivity, antitonicity, continuity,
  and derivative API.
* `Papers.arxiv_2101_07008.exists_positive_halfLinear_sol_of_agarwalBohnerLi`: existence of a
  positive `C¹` solution `y` on `(r₀, ∞)` (continuous on `[r₀, ∞)` with `1 ≤ y r < 2` and
  `0 < y' r`) under the Agarwal–Bohner–Li integral smallness hypothesis.
* `Papers.arxiv_2101_07008.exists_positive_halfLinear_sol_within_of_agarwalBohnerLi`: half-closed
  `[r₀, ∞)` `ContDiffOn ℝ 1` / `derivWithin` formulation of the same existence theorem.
* `Papers.arxiv_2101_07008.exists_positive_halfLinear_sol_Ici_of_lt`: half-closed `[r₀, ∞)`
  two-sided `deriv` corollary when the hypotheses hold on `[r₀', ∞)` for some `r₀' < r₀`.
* `Papers.arxiv_2101_07008.exists_positive_halfLinear_sol_inv_sq_witness`: concrete non-vacuity
  witness with `p = 2`, `r₀ = 1`, `a(r) = r ^ 2`, and `b(r) = 1 / (8 * r ^ 2)`.

## Source correspondence

* `main.tex` (arXiv:2101.07008), Section 2, Theorem 2.1
  (lines 280–294), citing Agarwal–Bohner–Li (`[ABL_book, Theorem 4.6.13]`).

## Formalization Notes

Theorem 2.1 in the source states existence of a nonnegative solution
while assuming `1 < p` from Section 2; the constructive monotone iteration naturally yields a
strictly positive solution `1 ≤ y r < 2` with positive derivative `y'(r) > 0`, as required in
downstream Picone-identity applications.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open MeasureTheory Set Filter
open scoped Topology

section TailPhi

/-- The doubled tail integral `2 * ∫ s in Set.Ici r, b s` appearing in the Agarwal–Bohner–Li
existence criterion. -/
noncomputable def ablPhi (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * ∫ s in Set.Ici r, b s

/-- Definitional equation for `ablPhi`. -/
lemma ablPhi_def (b : ℝ → ℝ) :
    ablPhi b = fun r ↦ 2 * ∫ s in Set.Ici r, b s :=
  rfl

@[simp]
lemma ablPhi_apply (b : ℝ → ℝ) (r : ℝ) :
    ablPhi b r = 2 * ∫ s in Set.Ici r, b s :=
  rfl

/-- Nonnegativity of `ablPhi b r` whenever `b` is nonnegative on `Set.Ici r`. -/
lemma ablPhi_nonneg {b : ℝ → ℝ} {r : ℝ} (hb : ∀ s ∈ Set.Ici r, 0 ≤ b s) :
    0 ≤ ablPhi b r := by
  rw [ablPhi_apply]
  refine mul_nonneg zero_le_two ?_
  exact setIntegral_nonneg measurableSet_Ici hb

private lemma setIntegral_Ici_pos_of_pos {f : ℝ → ℝ} {r : ℝ}
    (hf_int : IntegrableOn f (Set.Ici r)) (hf_pos : ∀ s ∈ Set.Ici r, 0 < f s) :
    0 < ∫ s in Set.Ici r, f s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ (hf_pos s hs).le) hf_int]
  have hsub : Set.Ici r ⊆ Function.support f ∩ Set.Ici r :=
    Set.subset_inter (fun s hs ↦ (hf_pos s hs).ne') Set.Subset.rfl
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp [Real.volume_Ici]

/-- Strict positivity of `ablPhi b r` when `b` is integrable and strictly positive on
`Set.Ici r`. -/
lemma ablPhi_pos {b : ℝ → ℝ} {r : ℝ} (hb_int : IntegrableOn b (Set.Ici r))
    (hb_pos : ∀ s ∈ Set.Ici r, 0 < b s) :
    0 < ablPhi b r := by
  rw [ablPhi_apply]
  exact mul_pos zero_lt_two (setIntegral_Ici_pos_of_pos hb_int hb_pos)

/-- Antitonicity of `ablPhi b` for nonnegative integrable `b`. -/
lemma ablPhi_anti {b : ℝ → ℝ} {r₁ r₂ : ℝ} (hb_int : IntegrableOn b (Set.Ici r₁))
    (hb_nonneg : ∀ s ∈ Set.Ici r₁, 0 ≤ b s) (h : r₁ ≤ r₂) :
    ablPhi b r₂ ≤ ablPhi b r₁ := by
  rw [ablPhi_apply, ablPhi_apply]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact setIntegral_mono_set hb_int
    (ae_restrict_of_forall_mem measurableSet_Ici hb_nonneg)
    (Eventually.of_forall fun _ hx ↦ Set.Ici_subset_Ici.mpr h hx)

/-- Antitonicity of `ablPhi b` on `Set.Ici r₀` for nonnegative integrable `b`. -/
lemma ablPhi_antitoneOn {b : ℝ → ℝ} {r₀ : ℝ} (hb_int : IntegrableOn b (Set.Ici r₀))
    (hb_nonneg : ∀ s ∈ Set.Ici r₀, 0 ≤ b s) :
    AntitoneOn (ablPhi b) (Set.Ici r₀) :=
  fun _ hr₁ _ _ h ↦ ablPhi_anti (hb_int.mono_set (Set.Ici_subset_Ici.mpr hr₁))
    (fun s hs ↦ hb_nonneg s (Set.Ici_subset_Ici.mpr hr₁ hs)) h

private lemma continuousOn_Ici_of_forall_Icc {f : ℝ → ℝ} {r₀ : ℝ}
    (hf : ∀ R, r₀ ≤ R → ContinuousOn f (Set.Icc r₀ R)) :
    ContinuousOn f (Set.Ici r₀) := by
  intro r hr
  have hcont_Icc : ContinuousOn f (Set.Icc r₀ (r + 1)) := hf (r + 1) (by linarith [mem_Ici.mp hr])
  have hmem : r ∈ Set.Icc r₀ (r + 1) := ⟨hr, by linarith⟩
  have h_ico : ContinuousWithinAt f (Set.Ici r₀ ∩ Set.Iio (r + 1)) r :=
    (hcont_Icc r hmem).mono fun x hx ↦ ⟨hx.1, hx.2.le⟩
  exact (continuousWithinAt_inter (Iio_mem_nhds (lt_add_one r))).mp h_ico

private lemma setIntegral_Ici_eq_sub_interval {f : ℝ → ℝ} {r₀ r : ℝ}
    (hf : IntegrableOn f (Set.Ici r₀)) (hr : r₀ ≤ r) :
    ∫ s in Set.Ici r, f s = (∫ s in Set.Ici r₀, f s) - ∫ s in r₀..r, f s := by
  have hsub := intervalIntegral.integral_Ici_sub_Ici' hf (hf.mono_set (Set.Ici_subset_Ici.mpr hr))
  linarith

private lemma hasDerivWithinAt_intervalIntegral_Ici {f : ℝ → ℝ} {r₀ r : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici r₀))
    (hf_int : ∀ b, r₀ ≤ b → IntervalIntegrable f volume r₀ b)
    (hr : r ∈ Set.Ici r₀) :
    HasDerivWithinAt (fun u ↦ ∫ t in r₀..u, f t) (f r) (Set.Ici r₀) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · refine intervalIntegral.integral_hasDerivWithinAt_right (hf_int r₀ le_rfl) ?_ ?_
    · exact (hf_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi r₀
    · exact (hf_cont r₀ Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  · refine (intervalIntegral.integral_hasDerivAt_right (hf_int r hr_lt.le) ?_ ?_).hasDerivWithinAt
    · exact (hf_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr_lt
    · exact (hf_cont r hr).continuousAt (Ici_mem_nhds hr_lt)

private lemma hasDerivWithinAt_setIntegral_Ici {f : ℝ → ℝ} {r₀ r : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ici r₀))
    (hr : r ∈ Set.Ici r₀) :
    HasDerivWithinAt (fun u ↦ ∫ t in Set.Ici u, f t) (-f r) (Set.Ici r₀) r := by
  have hint_ivl : ∀ b, r₀ ≤ b → IntervalIntegrable f volume r₀ b := fun b hb ↦
    (hf_int.mono_set (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hd : HasDerivWithinAt (fun u ↦ (∫ t in Set.Ici r₀, f t) - ∫ t in r₀..u, f t)
      (-f r) (Set.Ici r₀) r :=
    (hasDerivWithinAt_intervalIntegral_Ici hf_cont hint_ivl hr).const_sub _
  refine hd.congr_of_eventuallyEq ?_ (setIntegral_Ici_eq_sub_interval hf_int hr)
  exact eventually_nhdsWithin_of_forall fun u hu ↦ setIntegral_Ici_eq_sub_interval hf_int hu

/-- Continuity of `ablPhi b` on `Set.Ici r₀` whenever `b` is integrable on `Set.Ici r₀`. -/
lemma ablPhi_continuousOn {b : ℝ → ℝ} {r₀ : ℝ} (hb_int : IntegrableOn b (Set.Ici r₀)) :
    ContinuousOn (ablPhi b) (Set.Ici r₀) := by
  refine continuousOn_Ici_of_forall_Icc fun R hR ↦ ?_
  have heq : Set.EqOn (ablPhi b) (fun r ↦ 2 * ((∫ s in Set.Ici r₀, b s) - ∫ s in r₀..r, b s))
      (Set.Icc r₀ R) := fun r hr ↦ by
    rw [ablPhi_apply, setIntegral_Ici_eq_sub_interval hb_int hr.1]
  refine ContinuousOn.congr ?_ heq
  have hint_uIcc : IntegrableOn b (Set.uIcc r₀ R) := by
    rw [Set.uIcc_of_le hR]
    exact hb_int.mono_set Set.Icc_subset_Ici_self
  rw [← Set.uIcc_of_le hR]
  exact continuousOn_const.mul
    (continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval hint_uIcc))

/-- Right/within derivative of `ablPhi b` on `Set.Ici r₀` for continuous integrable `b`. -/
lemma ablPhi_hasDerivWithinAt {b : ℝ → ℝ} {r₀ r : ℝ} (hb_cont : ContinuousOn b (Set.Ici r₀))
    (hb_int : IntegrableOn b (Set.Ici r₀)) (hr : r ∈ Set.Ici r₀) :
    HasDerivWithinAt (ablPhi b) (-(2 * b r)) (Set.Ici r₀) r := by
  have hd := (hasDerivWithinAt_setIntegral_Ici hb_cont hb_int hr).const_mul (2 : ℝ)
  simpa [ablPhi_def, mul_neg] using hd

/-- Two-sided derivative of `ablPhi b` on `Set.Ioi r₀` for continuous integrable `b`. -/
lemma ablPhi_hasDerivAt {b : ℝ → ℝ} {r₀ r : ℝ} (hb_cont : ContinuousOn b (Set.Ici r₀))
    (hb_int : IntegrableOn b (Set.Ici r₀)) (hr : r ∈ Set.Ioi r₀) :
    HasDerivAt (ablPhi b) (-(2 * b r)) r :=
  (ablPhi_hasDerivWithinAt hb_cont hb_int hr.le).hasDerivAt (Ici_mem_nhds hr)

end TailPhi

section PicardIteration

private lemma lt_two_rpow {x : ℝ} (hx : 0 < x) : x < (2 : ℝ) ^ x := by
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
  have hexp_half_sq : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact hexp_lt
  have hexp_half : Real.exp (1 / 2) < 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hexp_half_sq
  have hlog2_half : 1 / 2 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_half
  have hmul : 1 < Real.exp 1 * Real.log 2 := by
    nlinarith [Real.exp_one_gt_two]
  have hexp_lin : ∀ u : ℝ, Real.exp 1 * u ≤ Real.exp u := fun u ↦ by
    have h1 := Real.add_one_le_exp (u - 1)
    rw [sub_add_cancel, Real.exp_sub, le_div_iff₀ (Real.exp_pos 1), mul_comm] at h1
    exact h1
  calc
    x = x * 1 := (mul_one x).symm
    _ < x * (Real.exp 1 * Real.log 2) := mul_lt_mul_of_pos_left hmul hx
    _ = Real.exp 1 * (x * Real.log 2) := by ring
    _ ≤ Real.exp (x * Real.log 2) := hexp_lin (x * Real.log 2)
    _ = (2 : ℝ) ^ x := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]

private noncomputable def ablTail (b : ℝ → ℝ) (p : ℝ) (y : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ici s, b t * (y t) ^ (p - 1)

private noncomputable def ablSlope (a b : ℝ → ℝ) (p : ℝ) (y : ℝ → ℝ) (s : ℝ) : ℝ :=
  (ablTail b p y s / a s) ^ (1 / (p - 1))

private noncomputable def ablStep (a b : ℝ → ℝ) (p r₀ : ℝ) (y : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ r₀ then 1 else 1 + ∫ s in r₀..r, ablSlope a b p y s

private lemma rpow_two_sub_two_mul {p : ℝ} (hp : 1 < p) :
    ((2 : ℝ) ^ (p - 2)) ^ (1 / (p - 1)) = 2 / (2 : ℝ) ^ (1 / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  calc
    ((2 : ℝ) ^ (p - 2)) ^ (1 / (p - 1))
        = (2 : ℝ) ^ ((p - 2) * (1 / (p - 1))) := (Real.rpow_mul zero_le_two _ _).symm
    _ = (2 : ℝ) ^ (1 - 1 / (p - 1)) := by
      congr 1
      field_simp
      ring
    _ = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (1 / (p - 1)) := Real.rpow_sub zero_lt_two 1 (1 / (p - 1))
    _ = 2 / (2 : ℝ) ^ (1 / (p - 1)) := by rw [Real.rpow_one]

private lemma integrableOn_tailIntegrand {p r₀ : ℝ} (hp : 1 < p) {b y : ℝ → ℝ}
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) :
    IntegrableOn (fun t ↦ b t * (y t) ^ (p - 1)) (Set.Ici r₀) := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hy_pow_meas : AEStronglyMeasurable (fun t ↦ (y t) ^ (p - 1))
      (volume.restrict (Set.Ici r₀)) :=
    (Real.continuous_rpow_const hp1).comp_aestronglyMeasurable hy_meas
  have hmeas : AEStronglyMeasurable (fun t ↦ b t * (y t) ^ (p - 1))
      (volume.restrict (Set.Ici r₀)) :=
    (hb_cont.aestronglyMeasurable measurableSet_Ici).mul hy_pow_meas
  refine (hb_int.mul_const ((2 : ℝ) ^ (p - 1))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hb_nonneg : 0 ≤ b t := (hb_pos t ht).le
  have hyt_nonneg : 0 ≤ y t := zero_le_one.trans (hy_bound t ht).1
  have hyt_pow_nonneg : 0 ≤ (y t) ^ (p - 1) := Real.rpow_nonneg hyt_nonneg _
  have hyt_pow_le : (y t) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow hyt_nonneg (hy_bound t ht).2 hp1
  rw [Real.norm_of_nonneg (mul_nonneg hb_nonneg hyt_pow_nonneg)]
  exact mul_le_mul_of_nonneg_left hyt_pow_le hb_nonneg

private lemma ablTail_nonneg {p r₀ s : ℝ} {b y : ℝ → ℝ}
    (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r) (hy_nonneg : ∀ r ∈ Set.Ici r₀, 0 ≤ y r)
    (hs : s ∈ Set.Ici r₀) :
    0 ≤ ablTail b p y s := by
  refine setIntegral_nonneg measurableSet_Ici fun t ht ↦ ?_
  have ht0 : t ∈ Set.Ici r₀ := Set.Ici_subset_Ici.mpr hs ht
  exact mul_nonneg (hb_pos t ht0).le (Real.rpow_nonneg (hy_nonneg t ht0) _)

private lemma ablTail_pos {p r₀ s : ℝ} (hp : 1 < p) {b y : ℝ → ℝ}
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) (hs : s ∈ Set.Ici r₀) :
    0 < ablTail b p y s := by
  have hint := (integrableOn_tailIntegrand hp hb_cont hb_pos hb_int hy_meas hy_bound).mono_set
    (Set.Ici_subset_Ici.mpr hs)
  have hpos : ∀ t ∈ Set.Ici s, 0 < b t * (y t) ^ (p - 1) := fun t ht ↦ by
    have ht0 : t ∈ Set.Ici r₀ := Set.Ici_subset_Ici.mpr hs ht
    have hyt_pos : 0 < y t := lt_of_lt_of_le zero_lt_one (hy_bound t ht0).1
    exact mul_pos (hb_pos t ht0) (Real.rpow_pos_of_pos hyt_pos _)
  exact setIntegral_Ici_pos_of_pos hint hpos

private lemma ablTail_continuousOn {p r₀ : ℝ} (hp : 1 < p) {b y : ℝ → ℝ}
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) :
    ContinuousOn (ablTail b p y) (Set.Ici r₀) := by
  have hint := integrableOn_tailIntegrand hp hb_cont hb_pos hb_int hy_meas hy_bound
  refine continuousOn_Ici_of_forall_Icc fun R hR ↦ ?_
  have heq : Set.EqOn (ablTail b p y)
      (fun s ↦ ablTail b p y r₀ - ∫ t in r₀..s, b t * (y t) ^ (p - 1)) (Set.Icc r₀ R) :=
    fun s hs ↦ setIntegral_Ici_eq_sub_interval hint hs.1
  refine ContinuousOn.congr ?_ heq
  have hint_uIcc : IntegrableOn (fun t ↦ b t * (y t) ^ (p - 1)) (Set.uIcc r₀ R) := by
    rw [Set.uIcc_of_le hR]
    exact hint.mono_set Set.Icc_subset_Ici_self
  rw [← Set.uIcc_of_le hR]
  exact continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval hint_uIcc)

private lemma ablTail_le {p r₀ s : ℝ} (hp : 1 < p) {b y : ℝ → ℝ}
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) (hs : s ∈ Set.Ici r₀) :
    ablTail b p y s ≤ (2 : ℝ) ^ (p - 2) * ablPhi b s := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hint_y := (integrableOn_tailIntegrand hp hb_cont hb_pos hb_int hy_meas hy_bound).mono_set
    (Set.Ici_subset_Ici.mpr hs)
  have hint_b := (hb_int.mono_set (Set.Ici_subset_Ici.mpr hs)).mul_const ((2 : ℝ) ^ (p - 1))
  have hmono : ablTail b p y s ≤ ∫ t in Set.Ici s, b t * (2 : ℝ) ^ (p - 1) := by
    refine setIntegral_mono_on hint_y hint_b measurableSet_Ici fun t ht ↦ ?_
    have ht0 : t ∈ Set.Ici r₀ := Set.Ici_subset_Ici.mpr hs ht
    have hyt_nonneg : 0 ≤ y t := zero_le_one.trans (hy_bound t ht0).1
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hyt_nonneg (hy_bound t ht0).2 hp1) (hb_pos t ht0).le
  have hpow : (2 : ℝ) ^ (p - 1) / 2 = (2 : ℝ) ^ (p - 2) := by
    calc
      (2 : ℝ) ^ (p - 1) / 2 = (2 : ℝ) ^ (p - 1) / (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (p - 1 - 1) := (Real.rpow_sub zero_lt_two (p - 1) 1).symm
      _ = (2 : ℝ) ^ (p - 2) := by ring_nf
  calc
    ablTail b p y s ≤ ∫ t in Set.Ici s, b t * (2 : ℝ) ^ (p - 1) := hmono
    _ = (∫ t in Set.Ici s, b t) * (2 : ℝ) ^ (p - 1) := integral_mul_const _ _
    _ = ((2 : ℝ) ^ (p - 1) / 2) * (2 * ∫ t in Set.Ici s, b t) := by ring
    _ = (2 : ℝ) ^ (p - 2) * ablPhi b s := by rw [hpow, ablPhi_apply]

private lemma ablSlope_continuousOn {p r₀ : ℝ} (hp : 1 < p) {a b y : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) :
    ContinuousOn (ablSlope a b p y) (Set.Ici r₀) := by
  have htail_cont := ablTail_continuousOn hp hb_cont hb_pos hb_int hy_meas hy_bound
  have hdiv_cont : ContinuousOn (fun s ↦ ablTail b p y s / a s) (Set.Ici r₀) :=
    htail_cont.div ha_cont fun s hs ↦ (ha_pos s hs).ne'
  have hq : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr (sub_nonneg.mpr hp.le)
  exact (Real.continuous_rpow_const hq).comp_continuousOn hdiv_cont

private lemma ablSlope_le {p r₀ s : ℝ} (hp : 1 < p) {a b y : ℝ → ℝ}
    (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) (hs : s ∈ Set.Ici r₀) :
    ablSlope a b p y s ≤ (2 / (2 : ℝ) ^ (1 / (p - 1))) * (ablPhi b s / a s) ^ (1 / (p - 1)) := by
  have htail_nonneg : 0 ≤ ablTail b p y s :=
    ablTail_nonneg hb_pos (fun r hr ↦ zero_le_one.trans (hy_bound r hr).1) hs
  have hphi_nonneg : 0 ≤ ablPhi b s :=
    ablPhi_nonneg fun t ht ↦ (hb_pos t (Set.Ici_subset_Ici.mpr hs ht)).le
  have has_pos : 0 < a s := ha_pos s hs
  have htail_le := ablTail_le hp hb_cont hb_pos hb_int hy_meas hy_bound hs
  have hdiv_le : ablTail b p y s / a s ≤ (2 : ℝ) ^ (p - 2) * (ablPhi b s / a s) := by
    calc
      ablTail b p y s / a s ≤ ((2 : ℝ) ^ (p - 2) * ablPhi b s) / a s :=
        div_le_div_of_nonneg_right htail_le has_pos.le
      _ = (2 : ℝ) ^ (p - 2) * (ablPhi b s / a s) := mul_div_assoc _ _ _
  have hq : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr (sub_nonneg.mpr hp.le)
  have hrpow_le := Real.rpow_le_rpow (div_nonneg htail_nonneg has_pos.le) hdiv_le hq
  rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (div_nonneg hphi_nonneg has_pos.le),
    rpow_two_sub_two_mul hp] at hrpow_le
  exact hrpow_le

private lemma ablSlope_integrableOn {p r₀ : ℝ} (hp : 1 < p) {a b y : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) :
    IntegrableOn (ablSlope a b p y) (Set.Ici r₀) := by
  have hS_meas : AEStronglyMeasurable (ablSlope a b p y) (volume.restrict (Set.Ici r₀)) :=
    (ablSlope_continuousOn hp ha_cont ha_pos hb_cont hb_pos hb_int hy_meas
      hy_bound).aestronglyMeasurable measurableSet_Ici
  refine (hcond_int.const_mul (2 / (2 : ℝ) ^ (1 / (p - 1)))).mono' hS_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hS_nonneg : 0 ≤ ablSlope a b p y s := Real.rpow_nonneg
    (div_nonneg (ablTail_nonneg hb_pos (fun r hr ↦ zero_le_one.trans (hy_bound r hr).1) hs)
      (ha_pos s hs).le) _
  rw [Real.norm_of_nonneg hS_nonneg]
  exact ablSlope_le hp ha_pos hb_cont hb_pos hb_int hy_meas hy_bound hs

private lemma ablStep_bounds {p r₀ : ℝ} (hp : 1 < p) {a b y : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1)))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) (r : ℝ) :
    1 ≤ ablStep a b p r₀ y r ∧ ablStep a b p r₀ y r < 2 := by
  by_cases hr : r ≤ r₀
  · simp [ablStep, hr]
  · have hr_gt : r₀ < r := lt_of_not_ge hr
    have hS_int : IntegrableOn (ablSlope a b p y) (Set.Ici r₀) :=
      ablSlope_integrableOn hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hy_meas hy_bound
    have hS_nonneg : ∀ s ∈ Set.Ici r₀, 0 ≤ ablSlope a b p y s := fun s hs ↦ Real.rpow_nonneg
      (div_nonneg (ablTail_nonneg hb_pos (fun t ht ↦ zero_le_one.trans (hy_bound t ht).1) hs)
        (ha_pos s hs).le) _
    have hIoc_nonneg : 0 ≤ ∫ s in r₀..r, ablSlope a b p y s := by
      rw [intervalIntegral.integral_of_le hr_gt.le]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hS_nonneg s hs.1.le
    have hIoc_le_Ici :
        ∫ s in r₀..r, ablSlope a b p y s ≤ ∫ s in Set.Ici r₀, ablSlope a b p y s := by
      rw [intervalIntegral.integral_of_le hr_gt.le]
      exact setIntegral_mono_set hS_int
        (ae_restrict_of_forall_mem measurableSet_Ici hS_nonneg)
        (Eventually.of_forall fun _ hx ↦
          (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self) hx)
    have hIci_le : ∫ s in Set.Ici r₀, ablSlope a b p y s ≤
        (2 / (2 : ℝ) ^ (1 / (p - 1))) * ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hS_int (hcond_int.const_mul _) measurableSet_Ici fun s hs ↦ ?_
      exact ablSlope_le hp ha_pos hb_cont hb_pos hb_int hy_meas hy_bound hs
    have hq_pos : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
    have hlt_one : (1 / (p - 1)) / (2 : ℝ) ^ (1 / (p - 1)) < 1 :=
      (div_lt_one (Real.rpow_pos_of_pos zero_lt_two _)).mpr (lt_two_rpow hq_pos)
    have hbound : ∫ s in r₀..r, ablSlope a b p y s < 1 := by
      have hc_nonneg : 0 ≤ 2 / (2 : ℝ) ^ (1 / (p - 1)) := by positivity
      calc
        ∫ s in r₀..r, ablSlope a b p y s ≤ ∫ s in Set.Ici r₀, ablSlope a b p y s := hIoc_le_Ici
        _ ≤ (2 / (2 : ℝ) ^ (1 / (p - 1))) *
            ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) := hIci_le
        _ ≤ (2 / (2 : ℝ) ^ (1 / (p - 1))) * (1 / (2 * (p - 1))) :=
            mul_le_mul_of_nonneg_left hcond_le hc_nonneg
        _ = (1 / (p - 1)) / (2 : ℝ) ^ (1 / (p - 1)) := by
            have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
            field_simp
        _ < 1 := hlt_one
    simp only [ablStep, hr, ↓reduceIte]
    exact ⟨by linarith, by linarith⟩

private lemma ablStep_continuousOn {p r₀ : ℝ} (hp : 1 < p) {a b y : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Ici r₀)))
    (hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2) :
    ContinuousOn (ablStep a b p r₀ y) (Set.Ici r₀) := by
  have hS_int := ablSlope_integrableOn hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int
    hy_meas hy_bound
  refine continuousOn_Ici_of_forall_Icc fun R hR ↦ ?_
  have heq : Set.EqOn (ablStep a b p r₀ y) (fun r ↦ 1 + ∫ s in r₀..r, ablSlope a b p y s)
      (Set.Icc r₀ R) := fun r hr ↦ by
    by_cases hle : r ≤ r₀
    · have hrr0 : r = r₀ := le_antisymm hle hr.1
      subst hrr0
      simp [ablStep]
    · simp [ablStep, hle]
  refine ContinuousOn.congr ?_ heq
  have hint_uIcc : IntegrableOn (ablSlope a b p y) (Set.uIcc r₀ R) := by
    rw [Set.uIcc_of_le hR]
    exact hS_int.mono_set Set.Icc_subset_Ici_self
  rw [← Set.uIcc_of_le hR]
  exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hint_uIcc)

private lemma ablStep_mono {p r₀ : ℝ} (hp : 1 < p) {a b y₁ y₂ : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hy₁_meas : AEStronglyMeasurable y₁ (volume.restrict (Set.Ici r₀)))
    (hy₁_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y₁ r ∧ y₁ r ≤ 2)
    (hy₂_meas : AEStronglyMeasurable y₂ (volume.restrict (Set.Ici r₀)))
    (hy₂_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y₂ r ∧ y₂ r ≤ 2)
    (hle : ∀ r ∈ Set.Ici r₀, y₁ r ≤ y₂ r) (r : ℝ) :
    ablStep a b p r₀ y₁ r ≤ ablStep a b p r₀ y₂ r := by
  by_cases hr : r ≤ r₀
  · simp [ablStep, hr]
  · have hr_gt : r₀ < r := lt_of_not_ge hr
    have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
    have hq : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr hp1
    have ht₁ := integrableOn_tailIntegrand hp hb_cont hb_pos hb_int hy₁_meas hy₁_bound
    have ht₂ := integrableOn_tailIntegrand hp hb_cont hb_pos hb_int hy₂_meas hy₂_bound
    have hS_mono : ∀ s ∈ Set.Ici r₀, ablSlope a b p y₁ s ≤ ablSlope a b p y₂ s := fun s hs ↦ by
      have hC_mono : ablTail b p y₁ s ≤ ablTail b p y₂ s := by
        refine setIntegral_mono_on (ht₁.mono_set (Set.Ici_subset_Ici.mpr hs))
          (ht₂.mono_set (Set.Ici_subset_Ici.mpr hs)) measurableSet_Ici fun t ht ↦ ?_
        have ht0 : t ∈ Set.Ici r₀ := Set.Ici_subset_Ici.mpr hs ht
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (zero_le_one.trans (hy₁_bound t ht0).1) (hle t ht0) hp1)
          (hb_pos t ht0).le
      have hdiv : ablTail b p y₁ s / a s ≤ ablTail b p y₂ s / a s :=
        div_le_div_of_nonneg_right hC_mono (ha_pos s hs).le
      have hC₁_nonneg : 0 ≤ ablTail b p y₁ s / a s :=
        div_nonneg (ablTail_nonneg hb_pos (fun t ht ↦ zero_le_one.trans (hy₁_bound t ht).1) hs)
          (ha_pos s hs).le
      exact Real.rpow_le_rpow hC₁_nonneg hdiv hq
    have hsub : Set.uIcc r₀ r ⊆ Set.Ici r₀ := by
      rw [Set.uIcc_of_le hr_gt.le]
      exact Set.Icc_subset_Ici_self
    have hS₁_int := (ablSlope_integrableOn hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int
      hy₁_meas hy₁_bound).mono_set hsub
    have hS₂_int := (ablSlope_integrableOn hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int
      hy₂_meas hy₂_bound).mono_set hsub
    simp only [ablStep, hr, ↓reduceIte]
    refine add_le_add le_rfl ?_
    exact intervalIntegral.integral_mono_on hr_gt.le hS₁_int.intervalIntegrable
      hS₂_int.intervalIntegrable fun s hs ↦ hS_mono s hs.1

private noncomputable def ablIter (a b : ℝ → ℝ) (p r₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, r => ablStep a b p r₀ (ablIter a b p r₀ k) r

private lemma ablIter_properties {p r₀ : ℝ} (hp : 1 < p) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1))) :
    ∀ k : ℕ,
      ContinuousOn (ablIter a b p r₀ k) (Set.Ici r₀) ∧
      (∀ r, 1 ≤ ablIter a b p r₀ k r ∧ ablIter a b p r₀ k r < 2) ∧
      (∀ r ≤ r₀, ablIter a b p r₀ k r = 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨continuousOn_const, fun _ ↦ ⟨le_rfl, one_lt_two⟩, fun _ _ ↦ rfl⟩
  | succ k ih =>
    have hmeas : AEStronglyMeasurable (ablIter a b p r₀ k) (volume.restrict (Set.Ici r₀)) :=
      ih.1.aestronglyMeasurable measurableSet_Ici
    have hbnd : ∀ r ∈ Set.Ici r₀, 1 ≤ ablIter a b p r₀ k r ∧ ablIter a b p r₀ k r ≤ 2 :=
      fun r _ ↦ ⟨(ih.2.1 r).1, (ih.2.1 r).2.le⟩
    refine ⟨?_, ?_, ?_⟩
    · exact ablStep_continuousOn hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hmeas hbnd
    · exact ablStep_bounds hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le hmeas hbnd
    · intro r hr
      simp [ablIter, ablStep, hr]

private lemma ablIter_mono {p r₀ : ℝ} (hp : 1 < p) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1)))
    (k : ℕ) (r : ℝ) :
    ablIter a b p r₀ k r ≤ ablIter a b p r₀ (k + 1) r := by
  have hprop := ablIter_properties hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le
  induction k generalizing r with
  | zero =>
    exact ((hprop 1).2.1 r).1
  | succ k ih =>
    exact ablStep_mono hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int
      ((hprop k).1.aestronglyMeasurable measurableSet_Ici)
      (fun t _ ↦ ⟨((hprop k).2.1 t).1, ((hprop k).2.1 t).2.le⟩)
      ((hprop (k + 1)).1.aestronglyMeasurable measurableSet_Ici)
      (fun t _ ↦ ⟨((hprop (k + 1)).2.1 t).1, ((hprop (k + 1)).2.1 t).2.le⟩)
      (fun t _ ↦ ih t) r

private noncomputable def ablLimit (a b : ℝ → ℝ) (p r₀ : ℝ) (r : ℝ) : ℝ :=
  ⨆ k, ablIter a b p r₀ k r

private lemma ablLimit_tendsto {p r₀ : ℝ} (hp : 1 < p) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1)))
    (r : ℝ) :
    Tendsto (fun k ↦ ablIter a b p r₀ k r) atTop (𝓝 (ablLimit a b p r₀ r)) := by
  have hprop := ablIter_properties hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le
  have hmono : Monotone (fun k ↦ ablIter a b p r₀ k r) :=
    monotone_nat_of_le_succ fun k ↦
      ablIter_mono hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le k r
  have hbdd : BddAbove (Set.range fun k ↦ ablIter a b p r₀ k r) :=
    ⟨2, by rintro _ ⟨k, rfl⟩; exact ((hprop k).2.1 r).2.le⟩
  exact tendsto_atTop_ciSup hmono hbdd

private lemma ablLimit_fixedPoint {p r₀ : ℝ} (hp : 1 < p) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1))) :
    (∀ r, 1 ≤ ablLimit a b p r₀ r ∧ ablLimit a b p r₀ r ≤ 2) ∧
    AEStronglyMeasurable (ablLimit a b p r₀) (volume.restrict (Set.Ici r₀)) ∧
    ∀ r, ablLimit a b p r₀ r = ablStep a b p r₀ (ablLimit a b p r₀) r := by
  have hprop := ablIter_properties hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le
  have htend : ∀ r, Tendsto (fun k ↦ ablIter a b p r₀ k r) atTop (𝓝 (ablLimit a b p r₀ r)) :=
    ablLimit_tendsto hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le
  have hlim_bounds : ∀ r, 1 ≤ ablLimit a b p r₀ r ∧ ablLimit a b p r₀ r ≤ 2 := fun r ↦ by
    have hbdd : BddAbove (Set.range fun k ↦ ablIter a b p r₀ k r) :=
      ⟨2, by rintro _ ⟨k, rfl⟩; exact ((hprop k).2.1 r).2.le⟩
    refine ⟨?_, ciSup_le fun k ↦ ((hprop k).2.1 r).2.le⟩
    exact le_trans ((hprop 0).2.1 r).1 (le_ciSup hbdd 0)
  have hlim_meas : AEStronglyMeasurable (ablLimit a b p r₀) (volume.restrict (Set.Ici r₀)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hprop k).1.aestronglyMeasurable measurableSet_Ici)
      (Eventually.of_forall htend)
  have htail_tend : ∀ s ∈ Set.Ici r₀,
      Tendsto (fun k ↦ ablTail b p (ablIter a b p r₀ k) s) atTop
        (𝓝 (ablTail b p (ablLimit a b p r₀) s)) := fun s hs ↦ by
    have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
    refine tendsto_integral_of_dominated_convergence (fun t ↦ b t * (2 : ℝ) ^ (p - 1)) ?_ ?_ ?_ ?_
    · intro k
      have hmeas_k : AEStronglyMeasurable (ablIter a b p r₀ k) (volume.restrict (Set.Ici s)) :=
        ((hprop k).1.aestronglyMeasurable measurableSet_Ici).mono_set (Set.Ici_subset_Ici.mpr hs)
      exact ((hb_cont.mono (Set.Ici_subset_Ici.mpr hs)).aestronglyMeasurable measurableSet_Ici).mul
        ((Real.continuous_rpow_const hp1).comp_aestronglyMeasurable hmeas_k)
    · exact (hb_int.mono_set (Set.Ici_subset_Ici.mpr hs)).mul_const ((2 : ℝ) ^ (p - 1))
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht0 : t ∈ Set.Ici r₀ := Set.Ici_subset_Ici.mpr hs ht
      have hb_nn : 0 ≤ b t := (hb_pos t ht0).le
      have hy_nn : 0 ≤ ablIter a b p r₀ k t := zero_le_one.trans ((hprop k).2.1 t).1
      have hpow_le : (ablIter a b p r₀ k t) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
        Real.rpow_le_rpow hy_nn ((hprop k).2.1 t).2.le hp1
      rw [Real.norm_of_nonneg (mul_nonneg hb_nn (Real.rpow_nonneg hy_nn _))]
      exact mul_le_mul_of_nonneg_left hpow_le hb_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
      have hpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ (p - 1)) (ablLimit a b p r₀ t) :=
        Real.continuousAt_rpow_const _ _ (Or.inr hp1)
      exact tendsto_const_nhds.mul (hpow_cont.tendsto.comp (htend t))
  have hslope_tend : ∀ s ∈ Set.Ici r₀,
      Tendsto (fun k ↦ ablSlope a b p (ablIter a b p r₀ k) s) atTop
        (𝓝 (ablSlope a b p (ablLimit a b p r₀) s)) := fun s hs ↦ by
    have hq : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr (sub_nonneg.mpr hp.le)
    exact ((htail_tend s hs).div_const (a s)).rpow_const (Or.inr hq)
  refine ⟨hlim_bounds, hlim_meas, fun r ↦ ?_⟩
  by_cases hr : r ≤ r₀
  · have hconst : (fun k ↦ ablIter a b p r₀ k r) = fun _ ↦ 1 :=
      funext fun k ↦ (hprop k).2.2 r hr
    have heq1 : ablLimit a b p r₀ r = 1 :=
      tendsto_nhds_unique (htend r) (by simp [hconst])
    simp [ablStep, hr, heq1]
  · have hr_gt : r₀ < r := lt_of_not_ge hr
    have hsub_ioc : Set.Ioc r₀ r ⊆ Set.Ici r₀ :=
      Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self
    have hint_tend : Tendsto (fun k ↦ ∫ s in r₀..r, ablSlope a b p (ablIter a b p r₀ k) s)
        atTop (𝓝 (∫ s in r₀..r, ablSlope a b p (ablLimit a b p r₀) s)) := by
      simp only [intervalIntegral.integral_of_le hr_gt.le]
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ (2 / (2 : ℝ) ^ (1 / (p - 1))) * (ablPhi b s / a s) ^ (1 / (p - 1))) ?_ ?_ ?_ ?_
      · intro k
        have hS_cont := ablSlope_continuousOn hp ha_cont ha_pos hb_cont hb_pos hb_int
          ((hprop k).1.aestronglyMeasurable measurableSet_Ici)
          (fun t _ ↦ ⟨((hprop k).2.1 t).1, ((hprop k).2.1 t).2.le⟩)
        exact (hS_cont.aestronglyMeasurable measurableSet_Ici).mono_set hsub_ioc
      · exact IntegrableOn.mono_set (hcond_int.const_mul _) hsub_ioc
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs0 : s ∈ Set.Ici r₀ := hsub_ioc hs
        have hS_nn : 0 ≤ ablSlope a b p (ablIter a b p r₀ k) s := Real.rpow_nonneg
          (div_nonneg (ablTail_nonneg hb_pos (fun t _ ↦ zero_le_one.trans ((hprop k).2.1 t).1) hs0)
            (ha_pos s hs0).le) _
        rw [Real.norm_of_nonneg hS_nn]
        exact ablSlope_le hp ha_pos hb_cont hb_pos hb_int
          ((hprop k).1.aestronglyMeasurable measurableSet_Ici)
          (fun t _ ↦ ⟨((hprop k).2.1 t).1, ((hprop k).2.1 t).2.le⟩) hs0
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hslope_tend s (hsub_ioc hs)
    have hstep_tend : Tendsto (fun k ↦ ablIter a b p r₀ (k + 1) r) atTop
        (𝓝 (1 + ∫ s in r₀..r, ablSlope a b p (ablLimit a b p r₀) s)) := by
      have hrewrite : (fun k ↦ ablIter a b p r₀ (k + 1) r) =
          fun k ↦ 1 + ∫ s in r₀..r, ablSlope a b p (ablIter a b p r₀ k) s := by
        ext k
        simp [ablIter, ablStep, hr]
      rw [hrewrite]
      exact tendsto_const_nhds.add hint_tend
    have hlim_shift : Tendsto (fun k ↦ ablIter a b p r₀ (k + 1) r) atTop
        (𝓝 (ablLimit a b p r₀ r)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (htend r)
    have heq := tendsto_nhds_unique hlim_shift hstep_tend
    simpa [ablStep, hr] using heq

private lemma ablLimit_solves_ode {p r₀ : ℝ} (hp : 1 < p) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1))) :
    let y := ablLimit a b p r₀
    ContinuousOn y (Set.Ici r₀) ∧
    ContDiffOn ℝ 1 y (Set.Ici r₀) ∧
    (∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r < 2) ∧
    (∀ r ∈ Set.Ici r₀, 0 < y r ∧ 0 < derivWithin y (Set.Ici r₀) r) ∧
    DifferentiableOn ℝ (fun r ↦ a r * (derivWithin y (Set.Ici r₀) r) ^ (p - 1)) (Set.Ici r₀) ∧
    (∀ r ∈ Set.Ici r₀,
      derivWithin (fun s ↦ a s * (derivWithin y (Set.Ici r₀) s) ^ (p - 1)) (Set.Ici r₀) r +
        b r * (y r) ^ (p - 1) = 0) := by
  intro y
  obtain ⟨hbnd, hmeas, hfix⟩ :=
    ablLimit_fixedPoint hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le
  have hy_bound : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r ≤ 2 := fun r _ ↦ hbnd r
  have hy_lt_two : ∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r < 2 := fun r _ ↦ by
    change 1 ≤ ablLimit a b p r₀ r ∧ ablLimit a b p r₀ r < 2
    rw [hfix r]
    exact ablStep_bounds hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le
      hmeas hy_bound r
  have hy_cont : ContinuousOn y (Set.Ici r₀) := by
    have hstep_cont := ablStep_continuousOn hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int
      hmeas hy_bound
    exact hstep_cont.congr fun r _ ↦ hfix r
  have hS_cont : ContinuousOn (ablSlope a b p y) (Set.Ici r₀) :=
    ablSlope_continuousOn hp ha_cont ha_pos hb_cont hb_pos hb_int hmeas hy_bound
  have hS_int : IntegrableOn (ablSlope a b p y) (Set.Ici r₀) :=
    ablSlope_integrableOn hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hmeas hy_bound
  have hy_eq_int : ∀ r ∈ Set.Ici r₀, y r = 1 + ∫ s in r₀..r, ablSlope a b p y s := fun r hr ↦ by
    change ablLimit a b p r₀ r = _
    rw [hfix r]
    by_cases hle : r ≤ r₀
    · have hrr0 : r = r₀ := le_antisymm hle hr
      subst hrr0
      simp [ablStep]
    · simp [ablStep, hle, y]
  have hy_hasDeriv : ∀ r ∈ Set.Ici r₀,
      HasDerivWithinAt y (ablSlope a b p y r) (Set.Ici r₀) r := fun r hr ↦ by
    have hint_ivl : ∀ b', r₀ ≤ b' → IntervalIntegrable (ablSlope a b p y) volume r₀ b' :=
      fun b' hb' ↦ by
        have hsub : Set.uIcc r₀ b' ⊆ Set.Ici r₀ := by
          rw [Set.uIcc_of_le hb']
          exact Set.Icc_subset_Ici_self
        exact (hS_int.mono_set hsub).intervalIntegrable
    have hd := (hasDerivWithinAt_intervalIntegral_Ici hS_cont hint_ivl hr).const_add (1 : ℝ)
    exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hy_eq_int) (hy_eq_int r hr)
  have hy_derivWithin : ∀ r ∈ Set.Ici r₀, derivWithin y (Set.Ici r₀) r = ablSlope a b p y r :=
    fun r hr ↦ (hy_hasDeriv r hr).derivWithin (uniqueDiffOn_Ici r₀ r hr)
  have hy_c1 : ContDiffOn ℝ 1 y (Set.Ici r₀) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici r₀)]
    refine ⟨fun r hr ↦ (hy_hasDeriv r hr).differentiableWithinAt, ?_⟩
    exact hS_cont.congr fun r hr ↦ hy_derivWithin r hr
  have hS_pos : ∀ r ∈ Set.Ici r₀, 0 < ablSlope a b p y r := fun r hr ↦ by
    have hC_pos := ablTail_pos hp hb_cont hb_pos hb_int hmeas hy_bound hr
    exact Real.rpow_pos_of_pos (div_pos hC_pos (ha_pos r hr)) _
  have hy_pos_deriv : ∀ r ∈ Set.Ici r₀, 0 < y r ∧ 0 < derivWithin y (Set.Ici r₀) r :=
    fun r hr ↦ ⟨lt_of_lt_of_le zero_lt_one (hy_lt_two r hr).1, by
      rw [hy_derivWithin r hr]
      exact hS_pos r hr⟩
  have hflux_eq : ∀ r ∈ Set.Ici r₀,
      a r * (derivWithin y (Set.Ici r₀) r) ^ (p - 1) = ablTail b p y r := fun r hr ↦ by
    rw [hy_derivWithin r hr, ablSlope]
    have hC_nn : 0 ≤ ablTail b p y r / a r :=
      div_nonneg (ablTail_nonneg hb_pos (fun t ht ↦ zero_le_one.trans (hy_bound t ht).1) hr)
        (ha_pos r hr).le
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    rw [← Real.rpow_mul hC_nn, one_div_mul_cancel hp1, Real.rpow_one,
      mul_div_cancel₀ _ (ha_pos r hr).ne']
  have htail_integrand_cont : ContinuousOn (fun t ↦ b t * (y t) ^ (p - 1)) (Set.Ici r₀) := by
    refine hb_cont.mul ?_
    exact (Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).comp_continuousOn hy_cont
  have htail_integrand_int : IntegrableOn (fun t ↦ b t * (y t) ^ (p - 1)) (Set.Ici r₀) :=
    integrableOn_tailIntegrand hp hb_cont hb_pos hb_int hmeas hy_bound
  have hflux_hasDeriv : ∀ r ∈ Set.Ici r₀,
      HasDerivWithinAt (fun s ↦ a s * (derivWithin y (Set.Ici r₀) s) ^ (p - 1))
        (-(b r * (y r) ^ (p - 1))) (Set.Ici r₀) r := fun r hr ↦ by
    have hd := hasDerivWithinAt_setIntegral_Ici htail_integrand_cont htail_integrand_int hr
    exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hflux_eq) (hflux_eq r hr)
  refine ⟨hy_cont, hy_c1, hy_lt_two, hy_pos_deriv, ?_, ?_⟩
  · exact fun r hr ↦ (hflux_hasDeriv r hr).differentiableWithinAt
  · intro r hr
    rw [(hflux_hasDeriv r hr).derivWithin (uniqueDiffOn_Ici r₀ r hr)]
    ring

end PicardIteration

section MainTheorems

/-- Half-closed `[r₀, ∞)` version of the Agarwal–Bohner–Li positive-solution existence criterion
using `derivWithin ... (Set.Ici r₀)`. Under `1 < p`, continuity and strict positivity of `a` and `b`
on `[r₀, ∞)`, integrability of `b` on `[r₀, ∞)`, and the integral bound
`∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1))`, there exists a
`C¹` function `y` on `[r₀, ∞)` taking values in `[1, 2)` with positive right/within derivative that
solves `(a(r) * (derivWithin y (Set.Ici r₀) r) ^ (p - 1))' + b(r) * (y r) ^ (p - 1) = 0` on
`Set.Ici r₀`. -/
theorem exists_positive_halfLinear_sol_within_of_agarwalBohnerLi
    {p r₀ : ℝ} (hp : 1 < p) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1))) :
    ∃ y : ℝ → ℝ,
      ContinuousOn y (Set.Ici r₀) ∧
      ContDiffOn ℝ 1 y (Set.Ici r₀) ∧
      (∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r < 2) ∧
      (∀ r ∈ Set.Ici r₀, 0 < y r ∧ 0 < derivWithin y (Set.Ici r₀) r) ∧
      DifferentiableOn ℝ (fun r ↦ a r * (derivWithin y (Set.Ici r₀) r) ^ (p - 1)) (Set.Ici r₀) ∧
      ∀ r ∈ Set.Ici r₀,
        derivWithin (fun s ↦ a s * (derivWithin y (Set.Ici r₀) s) ^ (p - 1)) (Set.Ici r₀) r +
          b r * (y r) ^ (p - 1) = 0 :=
  ⟨ablLimit a b p r₀,
    ablLimit_solves_ode hp ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le⟩

/-- The Agarwal–Bohner–Li positive-solution existence criterion: for `p > 1`, continuous positive
functions `a, b` on `[r₀, ∞)` with `b` integrable on `[r₀, ∞)`, if
`(ablPhi b s / a s) ^ (1 / (p - 1))` is integrable on `[r₀, ∞)` with integral at most
`1 / (2 * (p - 1))`, then there exists `y : ℝ → ℝ` continuous on `[r₀, ∞)`, `C¹` on `(r₀, ∞)`,
satisfying `1 ≤ y r < 2` on `[r₀, ∞)`, `0 < y r` and `0 < deriv y r` on `(r₀, ∞)`, and solving
`deriv (fun s ↦ a s * (deriv y s) ^ (p - 1)) r + b r * (y r) ^ (p - 1) = 0` for all
`r ∈ Set.Ioi r₀`. -/
theorem exists_positive_halfLinear_sol_of_agarwalBohnerLi
    {p r₀ : ℝ} (hp : 1 < p) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀)) (ha_pos : ∀ r ∈ Set.Ici r₀, 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀)) (hb_pos : ∀ r ∈ Set.Ici r₀, 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀, (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1))) :
    ∃ y : ℝ → ℝ,
      ContinuousOn y (Set.Ici r₀) ∧
      ContDiffOn ℝ 1 y (Set.Ioi r₀) ∧
      (∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r < 2) ∧
      (∀ r ∈ Set.Ioi r₀, 0 < y r ∧ 0 < deriv y r) ∧
      DifferentiableOn ℝ (fun r ↦ a r * (deriv y r) ^ (p - 1)) (Set.Ioi r₀) ∧
      ∀ r ∈ Set.Ioi r₀,
        deriv (fun s ↦ a s * (deriv y s) ^ (p - 1)) r + b r * (y r) ^ (p - 1) = 0 := by
  obtain ⟨y, hy_cont, hy_c1_ici, hy_bnds, hy_pos_within, hflux_diff_within, hode_within⟩ :=
    exists_positive_halfLinear_sol_within_of_agarwalBohnerLi hp ha_cont ha_pos hb_cont hb_pos
      hb_int hcond_int hcond_le
  have hderiv_eq : Set.EqOn (deriv y) (derivWithin y (Set.Ici r₀)) (Set.Ioi r₀) := by
    intro r hr
    have hnhds : Set.Ici r₀ ∈ 𝓝 r := Ici_mem_nhds hr
    have hdiff : DifferentiableAt ℝ y r :=
      (hy_c1_ici.differentiableOn one_ne_zero r hr.le).differentiableAt hnhds
    exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici r₀ r hr.le)).symm
  have hflux_eq : Set.EqOn (fun s ↦ a s * (deriv y s) ^ (p - 1))
      (fun s ↦ a s * (derivWithin y (Set.Ici r₀) s) ^ (p - 1)) (Set.Ioi r₀) := fun s hs ↦ by
    dsimp only
    rw [hderiv_eq hs]
  refine ⟨y, hy_cont, hy_c1_ici.mono Set.Ioi_subset_Ici_self, hy_bnds, ?_, ?_, ?_⟩
  · intro r hr
    rw [hderiv_eq hr]
    exact hy_pos_within r hr.le
  · exact (hflux_diff_within.mono Set.Ioi_subset_Ici_self).congr hflux_eq
  · intro r hr
    have hnhds : Set.Ioi r₀ ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr
    have hd_within : HasDerivWithinAt
        (fun s ↦ a s * (derivWithin y (Set.Ici r₀) s) ^ (p - 1))
        (-(b r * (y r) ^ (p - 1))) (Set.Ici r₀) r := by
      have hdiff := (hflux_diff_within r hr.le).hasDerivWithinAt
      have heq := hode_within r hr.le
      have hval : derivWithin (fun s ↦ a s * (derivWithin y (Set.Ici r₀) s) ^ (p - 1))
          (Set.Ici r₀) r = -(b r * (y r) ^ (p - 1)) := by linarith
      rwa [hval] at hdiff
    have hd_at : HasDerivAt (fun s ↦ a s * (deriv y s) ^ (p - 1))
        (-(b r * (y r) ^ (p - 1))) r :=
      (hd_within.hasDerivAt (Ici_mem_nhds hr)).congr_of_eventuallyEq
        (Eventually.mono hnhds hflux_eq)
    rw [hd_at.deriv]
    ring

/-- Half-closed `[r₀, ∞)` two-sided `deriv` version of the Agarwal–Bohner–Li criterion when the
hypotheses hold on a strictly larger ray `Set.Ici r₀'` (`r₀' < r₀`). -/
theorem exists_positive_halfLinear_sol_Ici_of_lt
    {p r₀' r₀ : ℝ} (hp : 1 < p) (hr₀ : r₀' < r₀) {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici r₀')) (ha_pos : ∀ r ∈ Set.Ici r₀', 0 < a r)
    (hb_cont : ContinuousOn b (Set.Ici r₀')) (hb_pos : ∀ r ∈ Set.Ici r₀', 0 < b r)
    (hb_int : IntegrableOn b (Set.Ici r₀'))
    (hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / (p - 1))) (Set.Ici r₀'))
    (hcond_le : ∫ s in Set.Ici r₀', (ablPhi b s / a s) ^ (1 / (p - 1)) ≤ 1 / (2 * (p - 1))) :
    ∃ y : ℝ → ℝ,
      ContDiffOn ℝ 1 y (Set.Ici r₀) ∧
      (∀ r ∈ Set.Ici r₀, 1 ≤ y r ∧ y r < 2) ∧
      (∀ r ∈ Set.Ici r₀, 0 < y r ∧ 0 < deriv y r) ∧
      DifferentiableOn ℝ (fun r ↦ a r * (deriv y r) ^ (p - 1)) (Set.Ici r₀) ∧
      ∀ r ∈ Set.Ici r₀,
        deriv (fun s ↦ a s * (deriv y s) ^ (p - 1)) r + b r * (y r) ^ (p - 1) = 0 := by
  obtain ⟨y, _, hy_c1, hy_bnds, hy_pos, hflux_diff, hode⟩ :=
    exists_positive_halfLinear_sol_of_agarwalBohnerLi hp ha_cont ha_pos hb_cont hb_pos
      hb_int hcond_int hcond_le
  have hsub_Ioi : Set.Ici r₀ ⊆ Set.Ioi r₀' := fun _ hr ↦ lt_of_lt_of_le hr₀ hr
  have hsub_Ici : Set.Ici r₀ ⊆ Set.Ici r₀' := Set.Ici_subset_Ici.mpr hr₀.le
  exact ⟨y, hy_c1.mono hsub_Ioi, fun r hr ↦ hy_bnds r (hsub_Ici hr),
    fun r hr ↦ hy_pos r (hsub_Ioi hr), hflux_diff.mono hsub_Ioi,
    fun r hr ↦ hode r (hsub_Ioi hr)⟩

end MainTheorems

section Witness

/-- Exact formula for `ablPhi` on `b(r) = 1 / (8 * r ^ 2)` over `s > 0`. -/
lemma ablPhi_inv_sq {s : ℝ} (hs : 0 < s) :
    ablPhi (fun t : ℝ ↦ 1 / (8 * t ^ 2)) s = 1 / (4 * s) := by
  rw [ablPhi_apply, integral_Ici_eq_integral_Ioi]
  have heq : Set.EqOn (fun t : ℝ ↦ 1 / (8 * t ^ 2)) (fun t : ℝ ↦ (1 / 8 : ℝ) * t ^ (-2 : ℝ))
      (Set.Ioi s) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans hs ht
    dsimp only
    rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hs]
  have hs_ne : s ≠ 0 := hs.ne'
  rw [show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  field_simp
  ring

/-- Concrete non-vacuity witness for `exists_positive_halfLinear_sol_of_agarwalBohnerLi` with
`p = 2`, `r₀ = 1`, `a(r) = r ^ 2`, and `b(r) = 1 / (8 * r ^ 2)`. -/
theorem exists_positive_halfLinear_sol_inv_sq_witness :
    ∃ y : ℝ → ℝ,
      ContinuousOn y (Set.Ici (1 : ℝ)) ∧
      ContDiffOn ℝ 1 y (Set.Ioi (1 : ℝ)) ∧
      (∀ r ∈ Set.Ici (1 : ℝ), 1 ≤ y r ∧ y r < 2) ∧
      (∀ r ∈ Set.Ioi (1 : ℝ), 0 < y r ∧ 0 < deriv y r) ∧
      DifferentiableOn ℝ (fun r ↦ r ^ 2 * (deriv y r) ^ ((2 : ℝ) - 1)) (Set.Ioi (1 : ℝ)) ∧
      ∀ r ∈ Set.Ioi (1 : ℝ),
        deriv (fun s ↦ s ^ 2 * (deriv y s) ^ ((2 : ℝ) - 1)) r +
          (1 / (8 * r ^ 2)) * (y r) ^ ((2 : ℝ) - 1) = 0 := by
  let a : ℝ → ℝ := fun r ↦ r ^ 2
  let b : ℝ → ℝ := fun r ↦ 1 / (8 * r ^ 2)
  have ha_cont : ContinuousOn a (Set.Ici (1 : ℝ)) := by
    dsimp [a]
    fun_prop
  have ha_pos : ∀ r ∈ Set.Ici (1 : ℝ), 0 < a r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    dsimp [a]
    positivity
  have hb_cont : ContinuousOn b (Set.Ici (1 : ℝ)) := by
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    positivity
  have hb_pos : ∀ r ∈ Set.Ici (1 : ℝ), 0 < b r := fun r hr ↦ by
    dsimp [b]
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    positivity
  have hb_int : IntegrableOn b (Set.Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hrpow_int : IntegrableOn (fun s : ℝ ↦ (1 / 8 : ℝ) * s ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hrpow_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    dsimp [b]
    rw [Real.rpow_neg hs_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hcond_eq : Set.EqOn (fun s ↦ (ablPhi b s / a s) ^ (1 / ((2 : ℝ) - 1)))
      (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    have hp_one : (1 / ((2 : ℝ) - 1)) = 1 := by norm_num
    dsimp only
    rw [hp_one, Real.rpow_one, ablPhi_inv_sq hs_pos]
    dsimp [a]
    rw [Real.rpow_neg hs_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hcond_int : IntegrableOn (fun s ↦ (ablPhi b s / a s) ^ (1 / ((2 : ℝ) - 1)))
      (Set.Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hrpow3 : IntegrableOn (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    exact hrpow3.congr_fun (fun s hs ↦ (hcond_eq hs).symm) measurableSet_Ioi
  have hcond_le :
      ∫ s in Set.Ici (1 : ℝ), (ablPhi b s / a s) ^ (1 / ((2 : ℝ) - 1)) ≤
        1 / (2 * ((2 : ℝ) - 1)) := by
    rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi hcond_eq,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  exact exists_positive_halfLinear_sol_of_agarwalBohnerLi (by norm_num : (1 : ℝ) < 2)
    ha_cont ha_pos hb_cont hb_pos hb_int hcond_int hcond_le

end Witness

end Papers.arxiv_2101_07008
