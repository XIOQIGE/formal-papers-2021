module

/- Source paper attribution (adapted work):
   Adapted from Nestor Jara, "Smoothness of class C^2 of nonautonomous linearization without
   spectral conditions", Journal of Dynamics and Differential Equations (2022),
   DOI: 10.1007/s10884-022-10207-5, arXiv:2107.06745 (v1), https://arxiv.org/abs/2107.06745.
   Copyright (c) 2021 Nestor Jara, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5, Disclaimer of Warranties). This file is an AI-generated Lean 4
   formalization adapted from the source work; no endorsement by the original author is implied. -/

public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator

/-!
# Preliminaries: Linear Nonautonomous Systems, Dichotomies, and Standing Conditions

This module formalizes the preliminary setup, continuous Grönwall inequalities, linear transition
operator `X(t, s)`, standing hypotheses `(c1)`–`(c5)`, invariant complementary projectors, and
Green's operator `G(t, s)` for nonautonomous differential systems on `[0, ∞)` in Euclidean space
`ℝ^d`.

## Main declarations

- `Papers.«arxiv-2107.06745».le_mul_exp_of_le_add_integral_Icc_left`,
  `Papers.«arxiv-2107.06745».le_mul_exp_of_le_add_integral_Icc_right`: continuous forward and
  backward `L¹`-weight integral Grönwall inequalities on compact intervals `[a, b]`.
- `Papers.«arxiv-2107.06745».transitionOp`, `Papers.«arxiv-2107.06745».transitionOpEquiv`,
  `Papers.«arxiv-2107.06745».IsLinearSolOn`, `Papers.«arxiv-2107.06745».linearSol`:
  transition operator `X(t, s)` of `x' = A(t) x`, cocycle and differentiability laws, integral
  Grönwall norm bounds, and canonical initial-value solutions `x(t, τ, ξ)`.
- `Papers.«arxiv-2107.06745».IsUniformlyBoundedNonsingular`,
  `Papers.«arxiv-2107.06745».IsBoundedLipschitzPerturbation`,
  `Papers.«arxiv-2107.06745».AreInvariantComplementaryProjectors`,
  `Papers.«arxiv-2107.06745».HasNonuniformDichotomy`,
  `Papers.«arxiv-2107.06745».greenOp`,
  `Papers.«arxiv-2107.06745».HasBoundedGreenIntegral`,
  `Papers.«arxiv-2107.06745».HasContractiveGreenIntegral`,
  `Papers.«arxiv-2107.06745».integrableOn_Icc_of_hasBoundedGreenIntegral`,
  `Papers.«arxiv-2107.06745».HasSpatialSmoothness`,
  `Papers.«arxiv-2107.06745».HasIntegrableGrowthBound`:
  standing hypotheses `(c1)`–`(c5)`, invariant complementary projectors, Green's operator
  `G(t, s)`, and local integrability of nonnegative weights satisfying a bounded Green integral.

## Source correspondence

Corresponds to Section 2 ("Preliminaries", lines 85–154) of
`main.tex` (`arXiv:2107.06745v1`):
- `\label{89}` (linear system `x' = A(t) x` and transition matrix `X(t, s)`):
  `Papers.«arxiv-2107.06745».transitionOp`, `Papers.«arxiv-2107.06745».IsLinearSolOn`,
  `Papers.«arxiv-2107.06745».linearSol`.
- `\label{164}`, `\label{165}` (linear flow cocycle identity):
  `Papers.«arxiv-2107.06745».linearSol_comp`.
- Standing conditions `(c1)`–`(c5)`, invariant projector remark, Green's operator definition, and
  Green-integral reformulation (lines 95–154):
  `Papers.«arxiv-2107.06745».IsUniformlyBoundedNonsingular`,
  `Papers.«arxiv-2107.06745».IsBoundedLipschitzPerturbation`,
  `Papers.«arxiv-2107.06745».AreInvariantComplementaryProjectors`,
  `Papers.«arxiv-2107.06745».HasNonuniformDichotomy`,
  `Papers.«arxiv-2107.06745».greenOp`,
  `Papers.«arxiv-2107.06745».HasBoundedGreenIntegral`,
  `Papers.«arxiv-2107.06745».HasContractiveGreenIntegral`,
  `Papers.«arxiv-2107.06745».HasSpatialSmoothness`,
  `Papers.«arxiv-2107.06745».HasIntegrableGrowthBound`.

## Formalization Notes

- In `(c2)`, `(c3)`, and `(c5)` (`main.tex` lines 114–124, 144–153), Lebesgue integrals on `[0, t]`,
  `(t, ∞)`, `[0, ∞)`, and `[τ, ∞)` are paired with explicit `IntegrableOn` hypotheses so that
  inequalities cannot hold vacuously via Mathlib's `0` default for non-integrable functions.
- In `IsBoundedLipschitzPerturbation` (`main.tex` lines 100–102), joint continuity of `f` on
  `[0, ∞) × ℝ^d` is included explicitly alongside the pointwise boundedness and Lipschitz bounds
  used in Carathéodory/Picard existence and dominated convergence arguments.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

/-! ### 1. Continuous `L¹` Grönwall Inequalities and Half-Line Constant Criterion -/

section GronwallHelpers

private lemma eq_of_hasDerivWithinAt_zero_Ici {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (hg : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) r)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) : g t = g τ := by
  have hzero : ∀ b : ℝ, 0 ≤ b → g b = g 0 := fun b hb ↦ by
    have hcont : ContinuousOn g (Icc 0 b) := fun r hr ↦
      (hg r hr.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hderiv : ∀ r ∈ Ico 0 b, HasDerivWithinAt g 0 (Ici r) r := fun r hr ↦ by
      rcases hr.1.eq_or_lt with rfl | hpos
      · exact hg 0 le_rfl
      · exact ((hg r hr.1).hasDerivAt (Ici_mem_nhds hpos)).hasDerivWithinAt
    have hle := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv
      (fun _ _ ↦ norm_zero.le) b ⟨hb, le_rfl⟩
    rw [zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  exact (hzero t ht).trans (hzero τ hτ).symm

private lemma continuousOn_le_of_ae_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a b), f t ≤ g t) :
    ∀ t ∈ Icc a b, f t ≤ g t := by
  intro t ht
  by_contra! hlt
  have hpos : 0 < f t - g t := sub_pos.mpr hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
    ((hf.sub hg) t ht) (f t - g t) hpos
  set l := max a (t - δ / 2)
  set r := min b (t + δ / 2)
  have hlr : l < r := by
    simp only [l, r, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have hsub : Ioo l r ⊆ Ioo a b := fun s hs ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hgt_on : ∀ s ∈ Ioo l r, g s < f s := fun s hs ↦ by
    have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self (hsub hs)
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right a (t - δ / 2), hs.1],
        by linarith [min_le_right b (t + δ / 2), hs.2]⟩
    have hd := hball hs_Icc hdist
    rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply] at hd
    linarith [(abs_lt.mp hd).1]
  have hvol_pos : 0 < volume (Ioo l r) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)
  have hnull : volume (Ioo l r) = 0 := by
    have hae' : ∀ᵐ s ∂volume, s ∈ Ioo a b → f s ≤ g s :=
      (ae_restrict_iff' measurableSet_Ioo).mp hae
    exact measure_mono_null (fun s hs ↦ fun h ↦ not_lt_of_ge (h (hsub hs)) (hgt_on s hs))
      (mem_ae_iff.mp hae')
  exact hvol_pos.ne' hnull

/-- Forward continuous `L¹`-weight integral Grönwall inequality on `[a, b]`: if `y` is continuous
and nonnegative on `[a, b]`, `w` is nonnegative and integrable on `[a, b]`, `0 ≤ C`, and
`y t ≤ C + ∫ s in a..t, w s * y s` for all `t ∈ [a, b]`, then
`y t ≤ C * exp (∫ s in a..t, w s)` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_of_le_add_integral_Icc_left {y w : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C) (hy_cont : ContinuousOn y (Icc a b))
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw_int : IntegrableOn w (Icc a b))
    (hineq : ∀ t ∈ Icc a b, y t ≤ C + ∫ s in a..t, w s * y s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y t ≤ C * Real.exp (∫ s in a..t, w s) := by
  have hab : a ≤ b := ht.1.trans ht.2
  rcases hab.eq_or_lt with rfl | hlt
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    have h0 := hineq t ⟨le_rfl, le_rfl⟩
    simpa only [intervalIntegral.integral_same, add_zero, Real.exp_zero, mul_one] using h0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hae : ∀ᵐ r ∂volume.restrict (Ioo a b),
      y r ≤ C * Real.exp (∫ s in Ioo a r, max (w s) 0) := by
    refine MeasureTheory.ae_le_mul_exp_of_ae_le_add_setIntegral hC ?_ ⟨M, ?_⟩
      (hw_int.mono_set Ioo_subset_Icc_self) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hy_nn r (Ioo_subset_Icc_self hr)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM r (Ioo_subset_Icc_self hr))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr' := hineq r (Ioo_subset_Icc_self hr)
      rwa [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo] at hr'
  have hprim : ContinuousOn (fun r ↦ ∫ s in a..r, w s) (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval
      (by rwa [uIcc_of_le hab] : IntegrableOn w (uIcc a b))
    rwa [uIcc_of_le hab] at hp
  have hrhs_cont : ContinuousOn (fun r ↦ C * Real.exp (∫ s in a..r, w s)) (Icc a b) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hprim)
  refine continuousOn_le_of_ae_Ioo hlt hy_cont hrhs_cont ?_ t ht
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with r hr hle
  have hmax : ∫ s in Ioo a r, max (w s) 0 = ∫ s in a..r, w s := by
    rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      max_eq_left (hw_nn s ⟨hs.1.le, hs.2.le.trans hr.2.le⟩)
  rwa [hmax] at hle

/-- Backward continuous `L¹`-weight integral Grönwall inequality on `[a, b]`: if `y` is continuous
and nonnegative on `[a, b]`, `w` is nonnegative and integrable on `[a, b]`, `0 ≤ C`, and
`y t ≤ C + ∫ s in t..b, w s * y s` for all `t ∈ [a, b]`, then
`y t ≤ C * exp (∫ s in t..b, w s)` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_of_le_add_integral_Icc_right {y w : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C) (hy_cont : ContinuousOn y (Icc a b))
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw_int : IntegrableOn w (Icc a b))
    (hineq : ∀ t ∈ Icc a b, y t ≤ C + ∫ s in t..b, w s * y s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y t ≤ C * Real.exp (∫ s in t..b, w s) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hmap : MapsTo (fun u ↦ a + b - u) (Icc a b) (Icc a b) := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hw_rev : IntegrableOn (fun u ↦ w (a + b - u)) (Icc a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hw_int ⊢
    have hc := hw_int.comp_sub_left (a + b)
    simpa [sub_eq_add_neg, add_assoc] using hc.symm
  have hstep := le_mul_exp_of_le_add_integral_Icc_left (y := fun u ↦ y (a + b - u))
    (w := fun u ↦ w (a + b - u)) hC
    (hy_cont.comp (continuousOn_const.sub continuousOn_id) hmap)
    (fun u hu ↦ hy_nn _ (hmap hu)) (fun u hu ↦ hw_nn _ (hmap hu)) hw_rev
    (fun u hu ↦ by
      have hchg : ∫ s in a..u, w (a + b - s) * y (a + b - s) =
          ∫ r in (a + b - u)..b, w r * y r := by
        simpa [add_sub_cancel_left] using
          intervalIntegral.integral_comp_sub_left (fun r ↦ w r * y r) (a + b) (a := a) (b := u)
      rw [hchg]
      exact hineq _ (hmap hu))
    (t := a + b - t) (hmap ht)
  have hchg_w : ∫ s in a..(a + b - t), w (a + b - s) = ∫ r in t..b, w r := by
    rw [intervalIntegral.integral_comp_sub_left w (a + b) (a := a) (b := a + b - t),
      sub_sub_cancel, add_sub_cancel_left]
  rw [show a + b - (a + b - t) = t by ring, hchg_w] at hstep
  exact hstep

end GronwallHelpers

/-! ### 2. Transition Operator `X(t, s)` and Linear Nonautonomous System `x' = A(t) x` -/

section LinearTransition

/-- Transition operator `X(t, s)` of the linear nonautonomous differential system `x' = A(t) x`
on `ℝ^d`, extended via `r ↦ A(max(r, 0))` and normalized so that `X(t, t) = I` for all `t ∈ ℝ`. -/
noncomputable def transitionOp {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  TauCeti.dysonSeriesLeft (fun u ↦ A (max (s + u) 0)) (t - s)

lemma transitionOp_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    transitionOp A t s = TauCeti.dysonSeriesLeft (fun u ↦ A (max (s + u) 0)) (t - s) := rfl

@[simp, grind =]
lemma transitionOp_self {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    transitionOp A t t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [transitionOp_def, sub_self, TauCeti.dysonSeriesLeft_zero, ContinuousLinearMap.one_def]

private lemma continuous_extGen {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) :
    Continuous (fun r ↦ A (max r 0)) :=
  hA.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

private lemma isLinearODEEvol_transitionOp {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) :
    Dynamics.IsLinearODEEvol (fun r ↦ A (max r 0)) (transitionOp A) := by
  refine ⟨fun t ↦ transitionOp_self A t, fun t s ↦ ?_⟩
  have hp : Continuous (fun u ↦ A (max (s + u) 0)) :=
    (continuous_extGen hA).comp (continuous_const.add continuous_id)
  have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hp (t - s)).scomp t
    ((hasDerivAt_id t).sub_const s)
  refine hd.congr_deriv ?_
  rw [one_smul, add_sub_cancel, ContinuousLinearMap.mul_def, transitionOp_def]

/-- First-variable derivative `∂_t X(t, s) = A(t) ∘ X(t, s)` for `t ≥ 0`. -/
theorem hasDerivAt_transitionOp_fst {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (fun τ ↦ transitionOp A τ s) ((A t).comp (transitionOp A t s)) t := by
  simpa only [max_eq_left ht] using (isLinearODEEvol_transitionOp hA).hasDerivAt_fst t s

/-- Within-half-line first-variable derivative of `X(t, s)` at `t ≥ 0`. -/
theorem hasDerivWithinAt_transitionOp_fst {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    HasDerivWithinAt (fun τ ↦ transitionOp A τ s) ((A t).comp (transitionOp A t s)) (Ici 0) t :=
  (hasDerivAt_transitionOp_fst hA ht s).hasDerivWithinAt

/-- Second-variable derivative `∂_s X(t, s) = -(X(t, s) ∘ A(s))` for `s ≥ 0`. -/
theorem hasDerivAt_transitionOp_snd {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun τ ↦ transitionOp A t τ) (-((transitionOp A t s).comp (A s))) s := by
  simpa only [max_eq_left hs] using
    (isLinearODEEvol_transitionOp hA).hasDerivAt_snd (continuous_extGen hA) t s

/-- Within-half-line second-variable derivative of `X(t, s)` at `s ≥ 0`. -/
theorem hasDerivWithinAt_transitionOp_snd {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ transitionOp A t τ) (-((transitionOp A t s).comp (A s))) (Ici 0) s :=
  (hasDerivAt_transitionOp_snd hA t hs).hasDerivWithinAt

/-- Cocycle identity `X(t, s) ∘ X(s, r) = X(t, r)`. -/
theorem transitionOp_comp {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s r : ℝ) :
    (transitionOp A t s).comp (transitionOp A s r) = transitionOp A t r :=
  (isLinearODEEvol_transitionOp hA).comp (continuous_extGen hA) t s r

@[simp, grind =]
lemma transitionOp_comp_apply {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    transitionOp A t s (transitionOp A s r x) = transitionOp A t r x :=
  DFunLike.congr_fun (transitionOp_comp hA t s r) x

/-- Inverse identity `X(t, s) ∘ X(s, t) = I`. -/
theorem transitionOp_comp_symm {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s : ℝ) :
    (transitionOp A t s).comp (transitionOp A s t) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  (isLinearODEEvol_transitionOp hA).comp_symm (continuous_extGen hA) t s

@[grind =]
lemma transitionOp_comp_symm_apply {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    transitionOp A t s (transitionOp A s t x) = x :=
  DFunLike.congr_fun (transitionOp_comp_symm hA t s) x

/-- Continuous linear equivalence on `ℝ^d` induced by `X(t, s)` with inverse `X(s, t)`. -/
noncomputable def transitionOpEquiv {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse (transitionOp A t s) (transitionOp A s t)
    (transitionOp_comp_symm_apply hA s t) (transitionOp_comp_symm_apply hA t s)

@[simp, grind =]
lemma transitionOpEquiv_apply {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    transitionOpEquiv hA t s x = transitionOp A t s x := rfl

@[simp, grind =]
lemma transitionOpEquiv_symm_apply {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (transitionOpEquiv hA t s).symm x = transitionOp A s t x := rfl

/-- Joint continuity of `(t, s) ↦ X(t, s)` when `A` is continuous on `[0, ∞)`. -/
theorem continuous_transitionOp_uncurry {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) :
    Continuous (fun p : ℝ × ℝ ↦ transitionOp A p.1 p.2) := by
  have hp : Continuous (Function.uncurry fun (s : ℝ) (u : ℝ) ↦ A (max (s + u) 0)) :=
    (continuous_extGen hA).comp (continuous_fst.add continuous_snd)
  exact (TauCeti.continuous_parametric_dysonSeriesLeft hp).comp
    (continuous_snd.prodMk (continuous_fst.sub continuous_snd))

/-- Continuity of `t ↦ X(t, s)` for fixed `s ∈ ℝ`. -/
theorem continuous_transitionOp_fst {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (s : ℝ) :
    Continuous (fun t ↦ transitionOp A t s) :=
  (continuous_transitionOp_uncurry hA).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `s ↦ X(t, s)` for fixed `t ∈ ℝ`. -/
theorem continuous_transitionOp_snd {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t : ℝ) :
    Continuous (fun s ↦ transitionOp A t s) :=
  (continuous_transitionOp_uncurry hA).comp (continuous_const.prodMk continuous_id)

/-- Uniform exponential norm bound `‖X(t, s)‖ ≤ exp (M * |t - s|)` when `‖A(r)‖ ≤ M` on `[0, ∞)`. -/
theorem norm_transitionOp_le_exp_mul {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {M : ℝ} (hM : ∀ r ≥ 0, ‖A r‖ ≤ M) (t s : ℝ) :
    ‖transitionOp A t s‖ ≤ Real.exp (M * |t - s|) :=
  (isLinearODEEvol_transitionOp hA).norm_le_exp (fun r ↦ hM (max r 0) (le_max_right _ _)) t s

/-- Forward integral Grönwall norm bound `‖X(t, s)‖ ≤ exp (∫ r in s..t, ‖A r‖)` for `0 ≤ s ≤ t`. -/
theorem norm_transitionOp_le_exp_integral_of_le {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖transitionOp A t s‖ ≤ Real.exp (∫ r in s..t, ‖A r‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  rw [mul_comm]
  set u : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ transitionOp A τ s x
  have hu_deriv : ∀ τ ≥ 0, HasDerivAt u (A τ (u τ)) τ := fun τ hτ ↦ by
    simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hasDerivAt_transitionOp_fst hA hτ s).clm_apply (hasDerivAt_const τ x)
  have hu_cont : Continuous u := (continuous_transitionOp_fst hA s).clm_apply continuous_const
  have hA_sub : ContinuousOn A (Icc s t) := hA.mono (fun _ hr ↦ hs.trans hr.1)
  have hAu_cont : ContinuousOn (fun r ↦ A r (u r)) (Icc s t) :=
    hA_sub.clm_apply hu_cont.continuousOn
  refine le_mul_exp_of_le_add_integral_Icc_left (norm_nonneg x)
    hu_cont.norm.continuousOn (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    hA_sub.norm.integrableOn_Icc (fun τ hτ ↦ ?_) ⟨hst, le_rfl⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := u) (f' := fun r ↦ A r (u r))
    (fun r hr ↦ hu_deriv r (hs.trans (uIcc_of_le hτ.1 ▸ hr).1))
    (hAu_cont.mono (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
  have hu_eq : u τ = x + ∫ r in s..τ, A r (u r) := by
    have h0 : u s = x := by simp [u]
    rw [hftc, h0, add_sub_cancel]
  rw [hu_eq]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  exact intervalIntegral.norm_integral_le_of_norm_le hτ.1
    (Eventually.of_forall fun r _ ↦ (A r).le_opNorm (u r))
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1]
        exact (hA_sub.norm.mul hu_cont.norm.continuousOn).integrableOn_Icc.mono_set
          (Icc_subset_Icc_right hτ.2))

/-- Backward integral Grönwall norm bound `‖X(s, t)‖ ≤ exp (∫ r in s..t, ‖A r‖)` for `0 ≤ s ≤ t`. -/
theorem norm_transitionOp_ge_le_exp_integral_of_le {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖transitionOp A s t‖ ≤ Real.exp (∫ r in s..t, ‖A r‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  rw [mul_comm]
  set u : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ transitionOp A τ t x
  have hu_deriv : ∀ τ ≥ 0, HasDerivAt u (A τ (u τ)) τ := fun τ hτ ↦ by
    simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hasDerivAt_transitionOp_fst hA hτ t).clm_apply (hasDerivAt_const τ x)
  have hu_cont : Continuous u := (continuous_transitionOp_fst hA t).clm_apply continuous_const
  have hA_sub : ContinuousOn A (Icc s t) := hA.mono (fun _ hr ↦ hs.trans hr.1)
  have hAu_cont : ContinuousOn (fun r ↦ A r (u r)) (Icc s t) :=
    hA_sub.clm_apply hu_cont.continuousOn
  refine le_mul_exp_of_le_add_integral_Icc_right (norm_nonneg x)
    hu_cont.norm.continuousOn (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    hA_sub.norm.integrableOn_Icc (fun τ hτ ↦ ?_) ⟨le_rfl, hst⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := u) (f' := fun r ↦ A r (u r))
    (fun r hr ↦ hu_deriv r (hs.trans (hτ.1.trans (uIcc_of_le hτ.2 ▸ hr).1)))
    (hAu_cont.mono (by rw [uIcc_of_le hτ.2]; exact Icc_subset_Icc_left hτ.1)).intervalIntegrable
  have hu_eq : u τ = x - ∫ r in τ..t, A r (u r) := by
    have h0 : u t = x := by simp [u]
    rw [hftc, h0, sub_sub_cancel]
  rw [hu_eq]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  exact intervalIntegral.norm_integral_le_of_norm_le hτ.2
    (Eventually.of_forall fun r _ ↦ (A r).le_opNorm (u r))
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2]
        exact (hA_sub.norm.mul hu_cont.norm.continuousOn).integrableOn_Icc.mono_set
          (Icc_subset_Icc_left hτ.1))

/-- Two-sided integral Grönwall norm bound `‖X(t, s)‖ ≤ exp (∫ r in min t s..max t s, ‖A r‖)` for
`t, s ≥ 0`. -/
theorem norm_transitionOp_le_exp_integral {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖transitionOp A t s‖ ≤ Real.exp (∫ r in min t s..max t s, ‖A r‖) := by
  rcases le_total s t with hst | hts
  · rw [min_eq_right hst, max_eq_left hst]
    exact norm_transitionOp_le_exp_integral_of_le hA hs hst
  · rw [min_eq_left hts, max_eq_right hts]
    exact norm_transitionOp_ge_le_exp_integral_of_le hA ht hts

/-- Solution predicate on a domain `J ⊆ ℝ` for the linear system `x'(t) = A(t) x(t)`. -/
def IsLinearSolOn {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (J : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt x (A t (x t)) J t

lemma isLinearSolOn_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (J : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLinearSolOn A J x = ∀ t ∈ J, HasDerivWithinAt x (A t (x t)) J t := rfl

@[simp, grind =]
lemma isLinearSolOn_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {J : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsLinearSolOn A J x ↔ ∀ t ∈ J, HasDerivWithinAt x (A t (x t)) J t := Iff.rfl

/-- Canonical trajectory `t ↦ x(t, τ, ξ) = X(t, τ) ξ` of `x' = A(t) x` passing through `ξ` at
time `τ`. -/
noncomputable def linearSol {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  transitionOp A t τ ξ

lemma linearSol_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    linearSol A τ ξ t = transitionOp A t τ ξ := rfl

@[simp, grind =]
lemma linearSol_init {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    linearSol A τ ξ τ = ξ := by
  simp [linearSol_def]

/-- Flow cocycle identity `x(t, s, x(s, τ, ξ)) = x(t, τ, ξ)`. -/
theorem linearSol_comp {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (t s τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    linearSol A s (linearSol A τ ξ s) t = linearSol A τ ξ t := by
  simp [linearSol_def, hA]

/-- Time derivative of `linearSol A τ ξ` at `t ≥ 0`. -/
theorem hasDerivAt_linearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (linearSol A τ ξ) (A t (linearSol A τ ξ t)) t := by
  have hd := (hasDerivAt_transitionOp_fst hA ht τ).clm_apply (hasDerivAt_const t ξ)
  change HasDerivAt (fun y ↦ transitionOp A y τ ξ) ((A t) (transitionOp A t τ ξ)) t
  simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using hd

/-- Every `linearSol A τ ξ` solves `x' = A(t) x` on `[0, ∞)`. -/
theorem isLinearSolOn_linearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsLinearSolOn A (Ici 0) (linearSol A τ ξ) := fun _ ht ↦
  (hasDerivAt_linearSol hA τ ξ ht).hasDerivWithinAt

/-- Uniqueness of solutions of `x' = A(t) x` on `[0, ∞)`: any solution `x` satisfies
`x t = x(t, τ, x τ)` for all `τ, t ≥ 0`. -/
theorem eq_linearSol_of_isLinearSolOn {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsLinearSolOn A (Ici 0) x) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    x t = linearSol A τ (x τ) t := by
  have hconst : transitionOp A τ t (x t) = transitionOp A τ τ (x τ) :=
    eq_of_hasDerivWithinAt_zero_Ici (g := fun r ↦ transitionOp A τ r (x r))
      (fun r hr ↦ by
        refine ((hasDerivWithinAt_transitionOp_snd hA τ hr).clm_apply (hx r hr)).congr_deriv ?_
        simp) ht hτ
  rw [transitionOp_self, ContinuousLinearMap.id_apply] at hconst
  calc x t = transitionOp A t τ (transitionOp A τ t (x t)) :=
          (transitionOp_comp_symm_apply hA t τ (x t)).symm
    _ = linearSol A τ (x τ) t := by rw [hconst, linearSol_def]

end LinearTransition

/-! ### 3. Standing Hypotheses `(c1)`–`(c5)` and Green's Operator `G(t, s)` -/

section StandingConditions

/-- Standing regularity, invertibility, and uniform norm condition on `A : ℝ → ℝ^d →L[ℝ] ℝ^d` over
`[0, ∞)`: `M > 1`, `A` is continuous and pointwise invertible on `[0, ∞)`, both `‖A(s)‖` and
`‖A(s)⁻¹‖` are bounded above on `[0, ∞)`, and the maximum of their suprema equals `M`. -/
def IsUniformlyBoundedNonsingular {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (M : ℝ) : Prop :=
  1 < M ∧ ContinuousOn A (Ici 0) ∧ (∀ s ≥ 0, IsUnit (A s)) ∧
    BddAbove ((fun s ↦ ‖A s‖) '' Ici 0) ∧
    BddAbove ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici 0) ∧
    max (sSup ((fun s ↦ ‖A s‖) '' Ici 0))
      (sSup ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici 0)) = M

lemma isUniformlyBoundedNonsingular_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    IsUniformlyBoundedNonsingular A M =
      (1 < M ∧ ContinuousOn A (Ici 0) ∧ (∀ s ≥ 0, IsUnit (A s)) ∧
        BddAbove ((fun s ↦ ‖A s‖) '' Ici 0) ∧
        BddAbove ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici 0) ∧
        max (sSup ((fun s ↦ ‖A s‖) '' Ici 0))
          (sSup ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici 0)) = M) := rfl

@[simp, grind =]
lemma isUniformlyBoundedNonsingular_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ} :
    IsUniformlyBoundedNonsingular A M ↔
      1 < M ∧ ContinuousOn A (Ici 0) ∧ (∀ s ≥ 0, IsUnit (A s)) ∧
        BddAbove ((fun s ↦ ‖A s‖) '' Ici 0) ∧
        BddAbove ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici 0) ∧
        max (sSup ((fun s ↦ ‖A s‖) '' Ici 0))
          (sSup ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici 0)) = M := Iff.rfl

lemma IsUniformlyBoundedNonsingular.one_lt {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (h : IsUniformlyBoundedNonsingular A M) : 1 < M := h.1

lemma IsUniformlyBoundedNonsingular.pos {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (h : IsUniformlyBoundedNonsingular A M) : 0 < M := zero_lt_one.trans h.1

lemma IsUniformlyBoundedNonsingular.continuousOn {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (h : IsUniformlyBoundedNonsingular A M) : ContinuousOn A (Ici 0) := h.2.1

lemma IsUniformlyBoundedNonsingular.isUnit {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (h : IsUniformlyBoundedNonsingular A M) {s : ℝ} (hs : 0 ≤ s) : IsUnit (A s) := h.2.2.1 s hs

/-- Uniform operator-norm bound `‖A s‖ ≤ M` for all `s ≥ 0`. -/
theorem IsUniformlyBoundedNonsingular.norm_le {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (h : IsUniformlyBoundedNonsingular A M) {s : ℝ} (hs : 0 ≤ s) : ‖A s‖ ≤ M :=
  ((le_csSup h.2.2.2.1 ⟨s, hs, rfl⟩).trans (le_max_left _ _)).trans_eq h.2.2.2.2.2

/-- Uniform inverse operator-norm bound `‖Ring.inverse (A s)‖ ≤ M` for all `s ≥ 0`. -/
theorem IsUniformlyBoundedNonsingular.norm_inverse_le {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (h : IsUniformlyBoundedNonsingular A M) {s : ℝ} (hs : 0 ≤ s) :
    ‖Ring.inverse (A s)‖ ≤ M :=
  ((le_csSup h.2.2.2.2.1 ⟨s, hs, rfl⟩).trans (le_max_right _ _)).trans_eq h.2.2.2.2.2

/-- Positive ambient dimension `0 < d` forced by `1 < M` and the supremum normalization of `M`. -/
theorem IsUniformlyBoundedNonsingular.pos_dim {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (h : IsUniformlyBoundedNonsingular A M) : 0 < d := by
  by_contra! hd0
  obtain rfl : d = 0 := Nat.le_zero.mp hd0
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) :=
    inferInstance
  have himg1 : ((fun s ↦ ‖A s‖) '' Ici (0 : ℝ)) = {0} := by
    convert (nonempty_Ici (a := (0 : ℝ))).image_const (0 : ℝ) with s
    rw [Subsingleton.elim (A s) 0, norm_zero]
  have himg2 : ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici (0 : ℝ)) = {0} := by
    convert (nonempty_Ici (a := (0 : ℝ))).image_const (0 : ℝ) with s
    rw [Subsingleton.elim (Ring.inverse (A s)) 0, norm_zero]
  have hM0 := h.2.2.2.2.2
  rw [himg1, himg2, csSup_singleton, max_self] at hM0
  linarith [h.one_lt]

/-- Standing perturbation condition on `f : ℝ → ℝ^d → ℝ^d` with nonnegative bound `u` and
Lipschitz factor `v` on `[0, ∞)`. -/
def IsBoundedLipschitzPerturbation {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u v : ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧
    (∀ s ≥ 0, 0 ≤ u s) ∧ (∀ s ≥ 0, 0 ≤ v s) ∧
    (∀ s ≥ 0, ∀ y₁ y₂, ‖f s y₁ - f s y₂‖ ≤ v s * ‖y₁ - y₂‖) ∧
    (∀ s ≥ 0, ∀ y, ‖f s y‖ ≤ u s)

lemma isBoundedLipschitzPerturbation_def {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u v : ℝ → ℝ) :
    IsBoundedLipschitzPerturbation f u v =
      (ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧
        (∀ s ≥ 0, 0 ≤ u s) ∧ (∀ s ≥ 0, 0 ≤ v s) ∧
        (∀ s ≥ 0, ∀ y₁ y₂, ‖f s y₁ - f s y₂‖ ≤ v s * ‖y₁ - y₂‖) ∧
        (∀ s ≥ 0, ∀ y, ‖f s y‖ ≤ u s)) := rfl

@[simp, grind =]
lemma isBoundedLipschitzPerturbation_iff {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ} :
    IsBoundedLipschitzPerturbation f u v ↔
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧
        (∀ s ≥ 0, 0 ≤ u s) ∧ (∀ s ≥ 0, 0 ≤ v s) ∧
        (∀ s ≥ 0, ∀ y₁ y₂, ‖f s y₁ - f s y₂‖ ≤ v s * ‖y₁ - y₂‖) ∧
        (∀ s ≥ 0, ∀ y, ‖f s y‖ ≤ u s) := Iff.rfl

lemma IsBoundedLipschitzPerturbation.continuousOn {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ}
    (hf : IsBoundedLipschitzPerturbation f u v) :
    ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) := hf.1

lemma IsBoundedLipschitzPerturbation.nonneg_u {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ}
    (hf : IsBoundedLipschitzPerturbation f u v) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ u s := hf.2.1 s hs

lemma IsBoundedLipschitzPerturbation.nonneg_v {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ}
    (hf : IsBoundedLipschitzPerturbation f u v) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ v s := hf.2.2.1 s hs

lemma IsBoundedLipschitzPerturbation.norm_sub_le {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ}
    (hf : IsBoundedLipschitzPerturbation f u v) {s : ℝ} (hs : 0 ≤ s)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) : ‖f s y₁ - f s y₂‖ ≤ v s * ‖y₁ - y₂‖ :=
  hf.2.2.2.1 s hs y₁ y₂

lemma IsBoundedLipschitzPerturbation.norm_le {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ}
    (hf : IsBoundedLipschitzPerturbation f u v) {s : ℝ} (hs : 0 ≤ s)
    (y : EuclideanSpace ℝ (Fin d)) : ‖f s y‖ ≤ u s := hf.2.2.2.2 s hs y

/-- Spatial Fréchet derivative bound `‖fderiv ℝ (f s) y‖ ≤ v s` deduced from the spatial Lipschitz
bound of `f s` for `s ≥ 0`. -/
theorem IsBoundedLipschitzPerturbation.norm_fderiv_le {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ}
    (hf : IsBoundedLipschitzPerturbation f u v) {s : ℝ} (hs : 0 ≤ s)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (f s) y‖ ≤ v s := by
  have hlip : LipschitzWith (Real.toNNReal (v s)) (f s) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ (hf.nonneg_v hs)] using
        hf.norm_sub_le hs y₁ y₂
  simpa only [Real.coe_toNNReal _ (hf.nonneg_v hs)] using
    norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := y) hlip

/-- `AreInvariantComplementaryProjectors A P Q` states that `P(t)` and `Q(t)` are complementary
idempotent linear operators on `ℝ^d` (`P(t) + Q(t) = I`) that intertwine the transition operator
`X(t, s)` of `x' = A(t) x` for all `t, s ≥ 0`. -/
def AreInvariantComplementaryProjectors {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ≥ 0, (P t).comp (P t) = P t) ∧
    (∀ t ≥ 0, (Q t).comp (Q t) = Q t) ∧
    (∀ t ≥ 0, P t + Q t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, (P t).comp (transitionOp A t s) = (transitionOp A t s).comp (P s)) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, (Q t).comp (transitionOp A t s) = (transitionOp A t s).comp (Q s))

lemma areInvariantComplementaryProjectors_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    AreInvariantComplementaryProjectors A P Q =
      ((∀ t ≥ 0, (P t).comp (P t) = P t) ∧
        (∀ t ≥ 0, (Q t).comp (Q t) = Q t) ∧
        (∀ t ≥ 0, P t + Q t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, (P t).comp (transitionOp A t s) = (transitionOp A t s).comp (P s)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0,
          (Q t).comp (transitionOp A t s) = (transitionOp A t s).comp (Q s))) := rfl

@[simp, grind =]
lemma areInvariantComplementaryProjectors_iff {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} :
    AreInvariantComplementaryProjectors A P Q ↔
      (∀ t ≥ 0, (P t).comp (P t) = P t) ∧
        (∀ t ≥ 0, (Q t).comp (Q t) = Q t) ∧
        (∀ t ≥ 0, P t + Q t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, (P t).comp (transitionOp A t s) = (transitionOp A t s).comp (P s)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0,
          (Q t).comp (transitionOp A t s) = (transitionOp A t s).comp (Q s)) := Iff.rfl

lemma AreInvariantComplementaryProjectors.idem_P {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) {t : ℝ} (ht : 0 ≤ t) :
    (P t).comp (P t) = P t := h.1 t ht

lemma AreInvariantComplementaryProjectors.idem_Q {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) {t : ℝ} (ht : 0 ≤ t) :
    (Q t).comp (Q t) = Q t := h.2.1 t ht

lemma AreInvariantComplementaryProjectors.add_eq_id {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) {t : ℝ} (ht : 0 ≤ t) :
    P t + Q t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := h.2.2.1 t ht

lemma AreInvariantComplementaryProjectors.comm_P {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (P t).comp (transitionOp A t s) = (transitionOp A t s).comp (P s) := h.2.2.2.1 t ht s hs

lemma AreInvariantComplementaryProjectors.comm_Q {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (Q t).comp (transitionOp A t s) = (transitionOp A t s).comp (Q s) := h.2.2.2.2 t ht s hs

/-- Mutual annihilation `P(t) ∘ Q(t) = 0` for complementary projectors at `t ≥ 0`. -/
theorem AreInvariantComplementaryProjectors.comp_PQ_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) {t : ℝ} (ht : 0 ≤ t) :
    (P t).comp (Q t) = 0 := by
  have hQ : Q t = ContinuousLinearMap.id ℝ _ - P t := eq_sub_of_add_eq' (h.add_eq_id ht)
  rw [hQ, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, h.idem_P ht, sub_self]

/-- Mutual annihilation `Q(t) ∘ P(t) = 0` for complementary projectors at `t ≥ 0`. -/
theorem AreInvariantComplementaryProjectors.comp_QP_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) {t : ℝ} (ht : 0 ≤ t) :
    (Q t).comp (P t) = 0 := by
  have hP : P t = ContinuousLinearMap.id ℝ _ - Q t := eq_sub_of_add_eq (h.add_eq_id ht)
  rw [hP, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, h.idem_Q ht, sub_self]

/-- Conjugation formula `P(t) = X(t, 0) ∘ P(0) ∘ X(0, t)` for `t ≥ 0`. -/
theorem AreInvariantComplementaryProjectors.eq_conj_zero_P {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) (hA : ContinuousOn A (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    P t = (transitionOp A t 0).comp ((P 0).comp (transitionOp A 0 t)) := by
  calc P t = (P t).comp ((transitionOp A t 0).comp (transitionOp A 0 t)) := by
          rw [transitionOp_comp_symm hA t 0, ContinuousLinearMap.comp_id]
    _ = ((P t).comp (transitionOp A t 0)).comp (transitionOp A 0 t) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = ((transitionOp A t 0).comp (P 0)).comp (transitionOp A 0 t) := by
          rw [h.comm_P ht le_rfl]
    _ = (transitionOp A t 0).comp ((P 0).comp (transitionOp A 0 t)) :=
          ContinuousLinearMap.comp_assoc _ _ _

/-- Conjugation formula `Q(t) = X(t, 0) ∘ Q(0) ∘ X(0, t)` for `t ≥ 0`. -/
theorem AreInvariantComplementaryProjectors.eq_conj_zero_Q {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) (hA : ContinuousOn A (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Q t = (transitionOp A t 0).comp ((Q 0).comp (transitionOp A 0 t)) := by
  calc Q t = (Q t).comp ((transitionOp A t 0).comp (transitionOp A 0 t)) := by
          rw [transitionOp_comp_symm hA t 0, ContinuousLinearMap.comp_id]
    _ = ((Q t).comp (transitionOp A t 0)).comp (transitionOp A 0 t) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = ((transitionOp A t 0).comp (Q 0)).comp (transitionOp A 0 t) := by
          rw [h.comm_Q ht le_rfl]
    _ = (transitionOp A t 0).comp ((Q 0).comp (transitionOp A 0 t)) :=
          ContinuousLinearMap.comp_assoc _ _ _

/-- Continuity of `P` on `[0, ∞)` deduced from invariance and continuity of `A`. -/
theorem AreInvariantComplementaryProjectors.continuousOn_P {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) (hA : ContinuousOn A (Ici 0)) :
    ContinuousOn P (Ici 0) :=
  (((continuous_transitionOp_fst hA 0).clm_comp
    (continuous_const.clm_comp (continuous_transitionOp_snd hA 0))).continuousOn).congr
    fun _ ht ↦ h.eq_conj_zero_P hA ht

/-- Continuity of `Q` on `[0, ∞)` deduced from invariance and continuity of `A`. -/
theorem AreInvariantComplementaryProjectors.continuousOn_Q {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : AreInvariantComplementaryProjectors A P Q) (hA : ContinuousOn A (Ici 0)) :
    ContinuousOn Q (Ici 0) :=
  (((continuous_transitionOp_fst hA 0).clm_comp
    (continuous_const.clm_comp (continuous_transitionOp_snd hA 0))).continuousOn).congr
    fun _ ht ↦ h.eq_conj_zero_Q hA ht

/-- Nonuniform dichotomy condition `(c1)` on `[0, ∞)` for `x' = A(t) x` with invariant
complementary projectors `P, Q`, continuous nonnegative factor `K`, and nonincreasing `C^1` decay
rate `h : [0, ∞) → (0, 1]` satisfying `h(0) = 1` and `lim_{t → ∞} h(t) = 0`. -/
def HasNonuniformDichotomy {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (K h : ℝ → ℝ) : Prop :=
  AreInvariantComplementaryProjectors A P Q ∧
    ContinuousOn K (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ K s) ∧
    ContDiffOn ℝ 1 h (Ici 0) ∧ AntitoneOn h (Ici 0) ∧
    (∀ t ≥ 0, h t ∈ Ioc 0 1) ∧ h 0 = 1 ∧ Tendsto h atTop (𝓝 0) ∧
    (∀ t s, 0 ≤ s → s ≤ t → ‖(transitionOp A t s).comp (P s)‖ ≤ K s * (h t / h s)) ∧
    (∀ t s, 0 ≤ t → t ≤ s → ‖(transitionOp A t s).comp (Q s)‖ ≤ K s * (h s / h t))

lemma hasNonuniformDichotomy_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (K h : ℝ → ℝ) :
    HasNonuniformDichotomy A P Q K h =
      (AreInvariantComplementaryProjectors A P Q ∧
        ContinuousOn K (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ K s) ∧
        ContDiffOn ℝ 1 h (Ici 0) ∧ AntitoneOn h (Ici 0) ∧
        (∀ t ≥ 0, h t ∈ Ioc 0 1) ∧ h 0 = 1 ∧ Tendsto h atTop (𝓝 0) ∧
        (∀ t s, 0 ≤ s → s ≤ t → ‖(transitionOp A t s).comp (P s)‖ ≤ K s * (h t / h s)) ∧
        (∀ t s, 0 ≤ t → t ≤ s →
          ‖(transitionOp A t s).comp (Q s)‖ ≤ K s * (h s / h t))) := rfl

@[simp, grind =]
lemma hasNonuniformDichotomy_iff {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} :
    HasNonuniformDichotomy A P Q K h ↔
      AreInvariantComplementaryProjectors A P Q ∧
        ContinuousOn K (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ K s) ∧
        ContDiffOn ℝ 1 h (Ici 0) ∧ AntitoneOn h (Ici 0) ∧
        (∀ t ≥ 0, h t ∈ Ioc 0 1) ∧ h 0 = 1 ∧ Tendsto h atTop (𝓝 0) ∧
        (∀ t s, 0 ≤ s → s ≤ t → ‖(transitionOp A t s).comp (P s)‖ ≤ K s * (h t / h s)) ∧
        (∀ t s, 0 ≤ t → t ≤ s →
          ‖(transitionOp A t s).comp (Q s)‖ ≤ K s * (h s / h t)) := Iff.rfl

lemma HasNonuniformDichotomy.projectors {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) :
    AreInvariantComplementaryProjectors A P Q := hd.1

lemma HasNonuniformDichotomy.continuousOn_K {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) :
    ContinuousOn K (Ici 0) := hd.2.1

lemma HasNonuniformDichotomy.nonneg_K {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ K s := hd.2.2.1 s hs

lemma HasNonuniformDichotomy.contDiffOn_h {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) :
    ContDiffOn ℝ 1 h (Ici 0) := hd.2.2.2.1

lemma HasNonuniformDichotomy.continuousOn_h {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) :
    ContinuousOn h (Ici 0) := hd.contDiffOn_h.continuousOn

lemma HasNonuniformDichotomy.antitoneOn_h {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) :
    AntitoneOn h (Ici 0) := hd.2.2.2.2.1

lemma HasNonuniformDichotomy.mem_Ioc_h {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) {t : ℝ} (ht : 0 ≤ t) :
    h t ∈ Ioc 0 1 := hd.2.2.2.2.2.1 t ht

lemma HasNonuniformDichotomy.pos_h {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) {t : ℝ} (ht : 0 ≤ t) :
    0 < h t := (hd.mem_Ioc_h ht).1

lemma HasNonuniformDichotomy.le_one_h {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) {t : ℝ} (ht : 0 ≤ t) :
    h t ≤ 1 := (hd.mem_Ioc_h ht).2

lemma HasNonuniformDichotomy.h_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) : h 0 = 1 := hd.2.2.2.2.2.2.1

lemma HasNonuniformDichotomy.tendsto_h {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) :
    Tendsto h atTop (𝓝 0) := hd.2.2.2.2.2.2.2.1

lemma HasNonuniformDichotomy.norm_comp_P_le {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(transitionOp A t s).comp (P s)‖ ≤ K s * (h t / h s) :=
  hd.2.2.2.2.2.2.2.2.1 t s hs hst

lemma HasNonuniformDichotomy.norm_comp_Q_le {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    ‖(transitionOp A t s).comp (Q s)‖ ≤ K s * (h s / h t) :=
  hd.2.2.2.2.2.2.2.2.2 t s ht hts

/-- Green's operator `G(t, s)` associated to `x' = A(t) x` and complementary projectors `P, Q`:
`X(t, s) ∘ P(s)` when `s ≤ t` and `-X(t, s) ∘ Q(s)` when `t < s`. -/
noncomputable def greenOp {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if s ≤ t then (transitionOp A t s).comp (P s) else -((transitionOp A t s).comp (Q s))

lemma greenOp_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    greenOp A P Q t s =
      if s ≤ t then (transitionOp A t s).comp (P s) else -((transitionOp A t s).comp (Q s)) := rfl

@[simp, grind =]
lemma greenOp_of_le {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {t s : ℝ} (h : s ≤ t) :
    greenOp A P Q t s = (transitionOp A t s).comp (P s) := by
  rw [greenOp_def]
  split_ifs
  rfl

@[simp, grind =]
lemma greenOp_of_lt {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {t s : ℝ} (h : t < s) :
    greenOp A P Q t s = -((transitionOp A t s).comp (Q s)) := by
  rw [greenOp_def]
  split_ifs with hle
  · exact absurd h (not_lt.mpr hle)
  · rfl

/-- Norm bound `‖G(0, s)‖ ≤ K(s) h(s)` at `t = 0` for all `s ≥ 0`. -/
theorem norm_greenOp_zero_le {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) {s : ℝ} (hs : 0 ≤ s) :
    ‖greenOp A P Q 0 s‖ ≤ K s * h s := by
  rcases hs.eq_or_lt with rfl | hpos
  · rw [greenOp_of_le A P Q le_rfl]
    simpa [hd.h_zero] using hd.norm_comp_P_le le_rfl le_rfl
  · rw [greenOp_of_lt A P Q hpos, norm_neg]
    simpa [hd.h_zero] using hd.norm_comp_Q_le le_rfl hpos.le

/-- Norm bound `‖G(0, s)‖ ≤ K(s) h(s)` at `t = 0` for `s > 0`. -/
theorem norm_greenOp_zero_right {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h : ℝ → ℝ} (hd : HasNonuniformDichotomy A P Q K h) {s : ℝ} (hs : 0 < s) :
    ‖greenOp A P Q 0 s‖ ≤ K s * h s :=
  norm_greenOp_zero_le hd hs.le

/-- Off-diagonal first-variable derivative `∂_t G(t, s) = A(t) ∘ G(t, s)` for `t ≥ 0` with
`t ≠ s`. -/
theorem hasDerivAt_greenOp_fst {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) {t s : ℝ} (ht : 0 ≤ t) (hne : t ≠ s) :
    HasDerivAt (fun τ ↦ greenOp A P Q τ s) ((A t).comp (greenOp A P Q t s)) t := by
  let compRight (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip R
  rcases hne.lt_or_gt with hlt | hgt
  · have hd := ((compRight (Q s)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_transitionOp_fst hA ht s)).neg
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hlt] with τ hτ
      exact greenOp_of_lt A P Q hτ
    · rw [greenOp_of_lt A P Q hlt, ContinuousLinearMap.comp_neg]
      rfl
  · have hd := (compRight (P s)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_transitionOp_fst hA ht s)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hgt] with τ hτ
      exact greenOp_of_le A P Q hτ.le
    · rw [greenOp_of_le A P Q hgt.le]
      rfl

/-- Strong measurability of `s ↦ G(t, s)` on `[0, ∞)` when `A` is continuous on `[0, ∞)` and
`P, Q` are invariant complementary projectors. -/
theorem aestronglyMeasurable_greenOp_snd {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (hPQ : AreInvariantComplementaryProjectors A P Q) (t : ℝ) :
    AEStronglyMeasurable (fun s ↦ greenOp A P Q t s) (volume.restrict (Ici 0)) := by
  classical
  have h1 : ContinuousOn (fun s ↦ (transitionOp A t s).comp (P s)) (Ici 0) :=
    (continuous_transitionOp_snd hA t).continuousOn.clm_comp (hPQ.continuousOn_P hA)
  have h2 : ContinuousOn (fun s ↦ -((transitionOp A t s).comp (Q s))) (Ici 0) :=
    ((continuous_transitionOp_snd hA t).continuousOn.clm_comp (hPQ.continuousOn_Q hA)).neg
  have heq : (fun s ↦ greenOp A P Q t s) =
      (Iic t).piecewise (fun s ↦ (transitionOp A t s).comp (P s))
        (fun s ↦ -((transitionOp A t s).comp (Q s))) := by
    ext s; simp [greenOp_def, piecewise]
  rw [heq]
  exact AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet
    ((h1.aestronglyMeasurable measurableSet_Ici).mono_measure Measure.restrict_le_self)
    ((h2.aestronglyMeasurable measurableSet_Ici).mono_measure Measure.restrict_le_self)

/-- Bounded Green-integral condition `(c2)`: for every `t ≥ 0`, `‖X(t, s) P(s)‖ u(s)` is
integrable on `[0, t]`, `‖X(t, s) Q(s)‖ u(s)` is integrable on `(t, ∞)`, and the sum of their
integrals is bounded by `p`. -/
def HasBoundedGreenIntegral {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ t ≥ 0,
    IntegrableOn (fun s ↦ ‖(transitionOp A t s).comp (P s)‖ * u s) (Icc 0 t) ∧
      IntegrableOn (fun s ↦ ‖(transitionOp A t s).comp (Q s)‖ * u s) (Ioi t) ∧
      (∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * u s) +
        (∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s)‖ * u s) ≤ p

lemma hasBoundedGreenIntegral_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ → ℝ) (p : ℝ) :
    HasBoundedGreenIntegral A P Q u p =
      (∀ t ≥ 0,
        IntegrableOn (fun s ↦ ‖(transitionOp A t s).comp (P s)‖ * u s) (Icc 0 t) ∧
          IntegrableOn (fun s ↦ ‖(transitionOp A t s).comp (Q s)‖ * u s) (Ioi t) ∧
          (∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * u s) +
            (∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s)‖ * u s) ≤ p) := rfl

@[simp, grind =]
lemma hasBoundedGreenIntegral_iff {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ} :
    HasBoundedGreenIntegral A P Q u p ↔
      ∀ t ≥ 0,
        IntegrableOn (fun s ↦ ‖(transitionOp A t s).comp (P s)‖ * u s) (Icc 0 t) ∧
          IntegrableOn (fun s ↦ ‖(transitionOp A t s).comp (Q s)‖ * u s) (Ioi t) ∧
          (∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * u s) +
            (∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s)‖ * u s) ≤ p := Iff.rfl

/-- Contractive Green-integral condition `(c3)`: `q < 1` and `HasBoundedGreenIntegral A P Q v q`. -/
def HasContractiveGreenIntegral {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : ℝ → ℝ) (q : ℝ) : Prop :=
  q < 1 ∧ HasBoundedGreenIntegral A P Q v q

lemma hasContractiveGreenIntegral_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : ℝ → ℝ) (q : ℝ) :
    HasContractiveGreenIntegral A P Q v q = (q < 1 ∧ HasBoundedGreenIntegral A P Q v q) := rfl

@[simp, grind =]
lemma hasContractiveGreenIntegral_iff {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : ℝ → ℝ} {q : ℝ} :
    HasContractiveGreenIntegral A P Q v q ↔ q < 1 ∧ HasBoundedGreenIntegral A P Q v q := Iff.rfl

lemma HasContractiveGreenIntegral.lt_one {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : ℝ → ℝ} {q : ℝ} (h : HasContractiveGreenIntegral A P Q v q) : q < 1 := h.1

lemma HasContractiveGreenIntegral.hasBoundedGreenIntegral {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : ℝ → ℝ} {q : ℝ} (h : HasContractiveGreenIntegral A P Q v q) :
    HasBoundedGreenIntegral A P Q v q := h.2

/-- Reformulation of `HasBoundedGreenIntegral` in terms of Green's operator `G(t, s)` integrated
over `[0, ∞)`. -/
theorem hasBoundedGreenIntegral_iff_greenOp {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ} :
    HasBoundedGreenIntegral A P Q u p ↔
      ∀ t ≥ 0, IntegrableOn (fun s ↦ ‖greenOp A P Q t s‖ * u s) (Ici 0) ∧
        (∫ s in Ici 0, ‖greenOp A P Q t s‖ * u s) ≤ p := by
  refine forall₂_congr fun t ht ↦ ?_
  have hunion : Icc 0 t ∪ Ioi t = Ici 0 := Icc_union_Ioi_eq_Ici ht
  have hdisj : Disjoint (Icc 0 t) (Ioi t) :=
    disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2
  have heq1 : EqOn (fun s ↦ ‖greenOp A P Q t s‖ * u s)
      (fun s ↦ ‖(transitionOp A t s).comp (P s)‖ * u s) (Icc 0 t) := fun s hs ↦ by
    dsimp only; rw [greenOp_of_le A P Q hs.2]
  have heq2 : EqOn (fun s ↦ ‖greenOp A P Q t s‖ * u s)
      (fun s ↦ ‖(transitionOp A t s).comp (Q s)‖ * u s) (Ioi t) := fun s hs ↦ by
    dsimp only; rw [greenOp_of_lt A P Q hs, norm_neg]
  constructor
  · rintro ⟨hi1, hi2, hle⟩
    have hi1' := hi1.congr_fun heq1.symm measurableSet_Icc
    have hi2' := hi2.congr_fun heq2.symm measurableSet_Ioi
    refine ⟨hunion ▸ hi1'.union hi2', ?_⟩
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hi1' hi2',
      setIntegral_congr_fun measurableSet_Icc heq1, setIntegral_congr_fun measurableSet_Ioi heq2]
    exact hle
  · rintro ⟨hi, hle⟩
    rw [← hunion, integrableOn_union] at hi
    have hi1 := hi.1.congr_fun heq1 measurableSet_Icc
    have hi2 := hi.2.congr_fun heq2 measurableSet_Ioi
    refine ⟨hi1, hi2, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Icc heq1,
      ← setIntegral_congr_fun measurableSet_Ioi heq2,
      ← setIntegral_union hdisj measurableSet_Ioi hi.1 hi.2, hunion]
    exact hle

/-- Reformulation of `HasContractiveGreenIntegral` in terms of Green's operator `G(t, s)` integrated
over `[0, ∞)`. -/
theorem hasContractiveGreenIntegral_iff_greenOp {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : ℝ → ℝ} {q : ℝ} :
    HasContractiveGreenIntegral A P Q v q ↔
      q < 1 ∧ ∀ t ≥ 0, IntegrableOn (fun s ↦ ‖greenOp A P Q t s‖ * v s) (Ici 0) ∧
        (∫ s in Ici 0, ‖greenOp A P Q t s‖ * v s) ≤ q :=
  and_congr_right' hasBoundedGreenIntegral_iff_greenOp

/-- Any nonnegative weight `w` satisfying `HasBoundedGreenIntegral A P Q w C` for a uniformly
bounded nonsingular generator `A` and invariant complementary projectors `P, Q` is locally
integrable on every compact interval `[0, b]`. -/
theorem integrableOn_Icc_of_hasBoundedGreenIntegral {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M C : ℝ} {w : ℝ → ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hw : ∀ s ≥ 0, 0 ≤ w s)
    (hG : HasBoundedGreenIntegral A P Q w C)
    {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn w (Icc 0 b) := by
  let i₀ : Fin d := ⟨0, hA.pos_dim⟩
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hx_norm : ‖x‖ = 1 := by simp [x]
  let g : ℝ → ℝ := fun s ↦
    ‖(transitionOp A b s).comp (P s)‖ + ‖(transitionOp A 0 s).comp (Q s)‖
  have hg_cont : ContinuousOn g (Icc 0 b) := by
    have hc1 : ContinuousOn (fun s ↦ ‖(transitionOp A b s).comp (P s)‖) (Ici 0) :=
      ((continuous_transitionOp_snd hA.continuousOn b).continuousOn.clm_comp
        (hPQ.continuousOn_P hA.continuousOn)).norm
    have hc2 : ContinuousOn (fun s ↦ ‖(transitionOp A 0 s).comp (Q s)‖) (Ici 0) :=
      ((continuous_transitionOp_snd hA.continuousOn 0).continuousOn.clm_comp
        (hPQ.continuousOn_Q hA.continuousOn)).norm
    exact (hc1.add hc2).mono Icc_subset_Ici_self
  have hM_nn : 0 ≤ M := hA.pos.le
  have hg_low : ∀ s ∈ Icc 0 b, Real.exp (-(2 * M * b)) ≤ g s := fun s hs ↦ by
    have hnorm_s0 : ‖transitionOp A s 0‖ ≤ Real.exp (M * b) := by
      refine (norm_transitionOp_le_exp_mul hA.continuousOn (fun r hr ↦ hA.norm_le hr) s 0).trans ?_
      rw [sub_zero, abs_of_nonneg hs.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hM_nn)
    have hnorm_0b : ‖transitionOp A 0 b‖ ≤ Real.exp (M * b) := by
      refine (norm_transitionOp_le_exp_mul hA.continuousOn (fun r hr ↦ hA.norm_le hr) 0 b).trans ?_
      rw [zero_sub, abs_neg, abs_of_nonneg hb]
    have hlow_0s : 1 ≤ Real.exp (M * b) * ‖transitionOp A 0 s‖ := by
      calc (1 : ℝ) = ‖x‖ := hx_norm.symm
        _ = ‖transitionOp A s 0 (transitionOp A 0 s x)‖ := by
              rw [transitionOp_comp_symm_apply hA.continuousOn s 0 x]
        _ ≤ ‖transitionOp A s 0‖ * ‖transitionOp A 0 s x‖ := (transitionOp A s 0).le_opNorm _
        _ ≤ Real.exp (M * b) * (‖transitionOp A 0 s‖ * ‖x‖) :=
              mul_le_mul hnorm_s0 ((transitionOp A 0 s).le_opNorm x) (norm_nonneg _)
                (Real.exp_nonneg _)
        _ = Real.exp (M * b) * ‖transitionOp A 0 s‖ := by rw [hx_norm, mul_one]
    have hdecomp : transitionOp A 0 s =
        (transitionOp A 0 b).comp ((transitionOp A b s).comp (P s)) +
          (transitionOp A 0 s).comp (Q s) := by
      calc transitionOp A 0 s
          = (transitionOp A 0 s).comp (P s + Q s) := by
              rw [hPQ.add_eq_id hs.1, ContinuousLinearMap.comp_id]
        _ = (transitionOp A 0 s).comp (P s) + (transitionOp A 0 s).comp (Q s) :=
              ContinuousLinearMap.comp_add _ _ _
        _ = ((transitionOp A 0 b).comp (transitionOp A b s)).comp (P s) +
              (transitionOp A 0 s).comp (Q s) := by
              rw [transitionOp_comp hA.continuousOn 0 b s]
        _ = _ := by rw [ContinuousLinearMap.comp_assoc]
    have h1_le_exp : 1 ≤ Real.exp (M * b) := Real.one_le_exp (mul_nonneg hM_nn hb)
    have hup_0s : ‖transitionOp A 0 s‖ ≤ Real.exp (M * b) * g s := by
      rw [hdecomp]
      calc ‖(transitionOp A 0 b).comp ((transitionOp A b s).comp (P s)) +
              (transitionOp A 0 s).comp (Q s)‖
          ≤ ‖transitionOp A 0 b‖ * ‖(transitionOp A b s).comp (P s)‖ +
              1 * ‖(transitionOp A 0 s).comp (Q s)‖ := by
              rw [one_mul]
              exact (norm_add_le _ _).trans
                (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl)
        _ ≤ Real.exp (M * b) * ‖(transitionOp A b s).comp (P s)‖ +
              Real.exp (M * b) * ‖(transitionOp A 0 s).comp (Q s)‖ := by gcongr
        _ = Real.exp (M * b) * g s := (mul_add _ _ _).symm
    have hprod : 1 ≤ Real.exp (2 * M * b) * g s := by
      calc (1 : ℝ) ≤ Real.exp (M * b) * (Real.exp (M * b) * g s) :=
              hlow_0s.trans (mul_le_mul_of_nonneg_left hup_0s (Real.exp_nonneg _))
        _ = Real.exp (2 * M * b) * g s := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (-(2 * M * b)))
    rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  have hgw_int : IntegrableOn (fun s ↦ g s * w s) (Icc 0 b) := by
    have hiP := (hG b hb).1
    have hiQ : IntegrableOn (fun s ↦ ‖(transitionOp A 0 s).comp (Q s)‖ * w s) (Icc 0 b) :=
      ((hG 0 le_rfl).2.1.mono_set Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm
    exact (hiP.add hiQ).congr_fun (fun s _ ↦ (add_mul _ _ _).symm) measurableSet_Icc
  have hginv_cont : ContinuousOn (fun s ↦ (g s)⁻¹) (Icc 0 b) :=
    hg_cont.inv₀ fun s hs ↦ ((Real.exp_pos _).trans_le (hg_low s hs)).ne'
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 b)) := by
    refine ((hginv_cont.aestronglyMeasurable measurableSet_Icc).mul
      hgw_int.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact inv_mul_cancel_left₀ ((Real.exp_pos _).trans_le (hg_low s hs)).ne' (w s)
  refine (hgw_int.const_mul (Real.exp (2 * M * b))).mono' hw_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hws : 0 ≤ w s := hw s hs.1
  rw [Real.norm_of_nonneg hws]
  calc w s = Real.exp (2 * M * b) * (Real.exp (-(2 * M * b)) * w s) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * M * b) * (g s * w s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg_low s hs) hws)
            (Real.exp_nonneg _)

/-- Spatial smoothness condition `(c4)` of order `r ≥ 1`: each `u ↦ f(t, u)` is `C^r` on `ℝ^d` for
`t ≥ 0`, all iterated spatial derivatives up to order `r` are jointly continuous on
`[0, ∞) × ℝ^d`, and `u ↦ ‖∂_u f(t, u)‖` is bounded on `ℝ^d` for every fixed `t ≥ 0`. -/
def HasSpatialSmoothness {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℕ) : Prop :=
  1 ≤ r ∧ (∀ t ≥ 0, ContDiff ℝ r (f t)) ∧
    (∀ k ≤ r, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (f p.1) p.2)
      (Ici 0 ×ˢ univ)) ∧
    (∀ t ≥ 0, BddAbove ((fun u ↦ ‖fderiv ℝ (f t) u‖) '' univ))

lemma hasSpatialSmoothness_def {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    HasSpatialSmoothness f r =
      (1 ≤ r ∧ (∀ t ≥ 0, ContDiff ℝ r (f t)) ∧
        (∀ k ≤ r, ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (f p.1) p.2)
          (Ici 0 ×ˢ univ)) ∧
        (∀ t ≥ 0, BddAbove ((fun u ↦ ‖fderiv ℝ (f t) u‖) '' univ))) := rfl

@[simp, grind =]
lemma hasSpatialSmoothness_iff {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r : ℕ} :
    HasSpatialSmoothness f r ↔
      1 ≤ r ∧ (∀ t ≥ 0, ContDiff ℝ r (f t)) ∧
        (∀ k ≤ r, ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (f p.1) p.2)
          (Ici 0 ×ˢ univ)) ∧
        (∀ t ≥ 0, BddAbove ((fun u ↦ ‖fderiv ℝ (f t) u‖) '' univ)) := Iff.rfl

lemma HasSpatialSmoothness.one_le {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r : ℕ}
    (h : HasSpatialSmoothness f r) : 1 ≤ r := h.1

lemma HasSpatialSmoothness.contDiff {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r : ℕ}
    (h : HasSpatialSmoothness f r) {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ r (f t) := h.2.1 t ht

lemma HasSpatialSmoothness.continuousOn_iteratedFDeriv {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r : ℕ}
    (h : HasSpatialSmoothness f r) {k : ℕ} (hk : k ≤ r) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (f p.1) p.2)
      (Ici 0 ×ˢ univ) := h.2.2.1 k hk

lemma HasSpatialSmoothness.bddAbove_norm_fderiv {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r : ℕ}
    (h : HasSpatialSmoothness f r) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove ((fun u ↦ ‖fderiv ℝ (f t) u‖) '' univ) := h.2.2.2 t ht

/-- Joint continuity of `(t, u) ↦ fderiv ℝ (f t) u` on `[0, ∞) × ℝ^d`
under `HasSpatialSmoothness`. -/
theorem HasSpatialSmoothness.continuousOn_fderiv {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r : ℕ}
    (h : HasSpatialSmoothness f r) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (f p.1) p.2) (Ici 0 ×ˢ univ) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (f p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))) ∘
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 1 (f p.1) p.2) := by
    ext p w; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn
    (h.continuousOn_iteratedFDeriv h.one_le)

/-- Monotonicity of `HasSpatialSmoothness` in the regularity order `1 ≤ r₁ ≤ r₂`. -/
theorem HasSpatialSmoothness.of_le {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) (h : HasSpatialSmoothness f r₂) :
    HasSpatialSmoothness f r₁ :=
  ⟨hr₁, fun t ht ↦ (h.contDiff ht).of_le (by exact_mod_cast hle),
    fun k hk ↦ h.continuousOn_iteratedFDeriv (hk.trans hle),
    fun t ht ↦ h.bddAbove_norm_fderiv ht⟩

/-- Asymptotic growth integrability condition `(c5)`: for every `τ ≥ 0`,
`s ↦ K(s) h(s) v(s) exp (∫ r in τ..s, (‖A r‖ + v r))` is integrable on `[τ, ∞)`. -/
def HasIntegrableGrowthBound {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (K h v : ℝ → ℝ) : Prop :=
  ∀ τ ≥ 0, IntegrableOn
    (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))) (Ici τ)

lemma hasIntegrableGrowthBound_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (K h v : ℝ → ℝ) :
    HasIntegrableGrowthBound A K h v =
      (∀ τ ≥ 0, IntegrableOn
        (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))) (Ici τ)) := rfl

@[simp, grind =]
lemma hasIntegrableGrowthBound_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h v : ℝ → ℝ} :
    HasIntegrableGrowthBound A K h v ↔
      ∀ τ ≥ 0, IntegrableOn
        (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))) (Ici τ) := Iff.rfl

end StandingConditions

/-! ### 4. Quasilinear Nonautonomous System `y' = A(t) y + f(t, y)` and Smooth Flows -/

end Papers.arxiv_2107_06745
