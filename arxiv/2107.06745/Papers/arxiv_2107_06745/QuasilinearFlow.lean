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

public import Papers.arxiv_2107_06745.Preliminaries

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Quasilinear Nonautonomous Flows, Grönwall Estimates, Smooth Dependence, and Variational Equations

This module develops the global existence, uniqueness, cocycle, Grönwall stability, spatial
`C^r` smoothness, and first- and second-order variational differential equations for the quasilinear
system `y'(t) = A(t) y(t) + f(t, y(t))` on `[0, ∞)` in `ℝ^d`.

## Main declarations

- `Papers.«arxiv-2107.06745».IsQuasilinearSolOn`, `Papers.«arxiv-2107.06745».quasilinearSol`,
  `Papers.«arxiv-2107.06745».quasilinearSol_init`,
  `Papers.«arxiv-2107.06745».quasilinearSol_comp`,
  `Papers.«arxiv-2107.06745».hasDerivWithinAt_quasilinearSol`,
  `Papers.«arxiv-2107.06745».hasDerivAt_quasilinearSol`,
  `Papers.«arxiv-2107.06745».isQuasilinearSolOn_quasilinearSol`,
  `Papers.«arxiv-2107.06745».eq_quasilinearSol_of_isQuasilinearSolOn`:
  canonical global solution flow `y(t, τ, η)` on `[0, ∞)`, cocycle law, and Grönwall uniqueness.
- `Papers.«arxiv-2107.06745».norm_quasilinearSol_sub_le`,
  `Papers.«arxiv-2107.06745».contDiff_quasilinearSol_state`,
  `Papers.«arxiv-2107.06745».norm_fderiv_quasilinearSol_le`:
  exponential `L¹` Grönwall Lipschitz estimate, `C^r` dependence on initial value `η`, and
  first-derivative norm bound.

## Source correspondence

Corresponds to Section 2 (`\label{90}`, `\label{164}`–`\label{165}`) and supporting ODE estimates
from Sections 3–5 (`main.tex` lines 409–455) of `main.tex`
(`arXiv:2107.06745v1`).

## Formalization Notes

- In `norm_quasilinearSol_sub_le` and `norm_fderiv_quasilinearSol_le`, local integrability of the
  weight `v` on `[0, b]` is explicitly assumed when `(c3)` is not assumed separately.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

section QuasilinearFlow

/-- Solution predicate on a domain `J ⊆ ℝ` for the quasilinear system
`y'(t) = A(t) y(t) + f(t, y(t))`. -/
def IsQuasilinearSolOn {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J : Set ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt y (A t (y t) + f t (y t)) J t

lemma isQuasilinearSolOn_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J : Set ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsQuasilinearSolOn A f J y = ∀ t ∈ J, HasDerivWithinAt y (A t (y t) + f t (y t)) J t := rfl

@[simp, grind =]
lemma isQuasilinearSolOn_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : Set ℝ} {y : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsQuasilinearSolOn A f J y ↔ ∀ t ∈ J, HasDerivWithinAt y (A t (y t) + f t (y t)) J t := Iff.rfl

private noncomputable def quasilinearField {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  A (max t 0) y + f (max t 0) y

private lemma continuous_quasilinearField {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v) :
    Continuous (uncurry (quasilinearField A f)) := by
  have hA_ext : Continuous fun t : ℝ ↦ A (max t 0) :=
    hA.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hcA : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A (max p.1 0) p.2 :=
    (hA_ext.comp continuous_fst).clm_apply continuous_snd
  have hcf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f (max p.1 0) p.2 :=
    hf.continuousOn.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
  exact hcA.add hcf

/-- Canonical global solution trajectory `t ↦ y(t, τ, η)` of the quasilinear system
`y'(t) = A(t) y(t) + f(t, y(t))` passing through `η` at time `τ`: selects a solution curve on
`[0, max t τ + 1]` satisfying the ODE with `y(τ) = η` when one exists (unique by `L¹` Grönwall
whenever `v` is locally integrable), and defaults to `η` otherwise. -/
noncomputable def quasilinearSol {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      IsQuasilinearSolOn A f (Icc 0 (max t τ + 1)) γ ∧ γ τ = η)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ η)

lemma quasilinearSol_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    quasilinearSol A f τ η t =
      @dite _ (∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
          IsQuasilinearSolOn A f (Icc 0 (max t τ + 1)) γ ∧ γ τ = η)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ η) := rfl

@[simp, grind =]
lemma quasilinearSol_init {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) :
    quasilinearSol A f τ η τ = η := by
  rw [quasilinearSol_def]
  by_cases h : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      IsQuasilinearSolOn A f (Icc 0 (max τ τ + 1)) γ ∧ γ τ = η
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (Classical.choose_spec h).2
  · rw [dite_eq_right_of_eq_false (eq_false h)]

private lemma isQuasilinearSolOn_iff_integral {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) {γ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsQuasilinearSolOn A f (Icc 0 b) γ ↔
      ContinuousOn γ (Icc 0 b) ∧
        ∀ t ∈ Icc 0 b, γ t = γ τ + ∫ s in τ..t, (A s (γ s) + f s (γ s)) := by
  have hF_cont : ContinuousOn (uncurry (quasilinearField A f)) (Icc 0 b ×ˢ univ) :=
    (continuous_quasilinearField hA hf).continuousOn
  constructor
  · intro hγ
    have hcont : ContinuousOn γ (Icc 0 b) := fun t ht ↦ (hγ t ht).continuousWithinAt
    refine ⟨hcont, fun t ht ↦ ?_⟩
    have hsub : uIcc τ t ⊆ Icc 0 b := uIcc_subset_Icc hτ ht
    have hint : IntervalIntegrable (fun s ↦ A s (γ s) + f s (γ s)) volume τ t := by
      have hc : ContinuousOn (fun s ↦ quasilinearField A f s (γ s)) (Icc 0 b) :=
        hF_cont.comp (continuousOn_id.prodMk hcont) fun s hs ↦ ⟨hs, mem_univ _⟩
      exact ((hc.mono hsub).congr fun s hs ↦ by
        simp [quasilinearField, max_eq_left (hsub hs).1]).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hcont.mono hsub) (fun s hs ↦
        (hγ s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt (le_min hτ.1 ht.1) hs.1)
            (lt_of_lt_of_le hs.2 (max_le hτ.2 ht.2))) |>.hasDerivWithinAt)
      hint
    rw [hftc, add_sub_cancel]
  · rintro ⟨hcont, hint⟩ t ht
    have hcomp : ContinuousOn (fun s ↦ A s (γ s) + f s (γ s)) (Icc 0 b) :=
      (hF_cont.comp (continuousOn_id.prodMk hcont) fun s hs ↦ ⟨hs, mem_univ _⟩).congr
        fun s hs ↦ by simp [quasilinearField, max_eq_left hs.1]
    have hab : (0 : ℝ) ≤ b := hτ.1.trans hτ.2
    let g : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ A (projIcc 0 b hab s) (γ (projIcc 0 b hab s)) +
        f (projIcc 0 b hab s) (γ (projIcc 0 b hab s))
    have hg_cont : Continuous g :=
      hcomp.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
        fun s ↦ (projIcc 0 b hab s).2
    have hprim := (hg_cont.integral_hasStrictDerivAt τ t).hasDerivAt.const_add (γ τ)
    simp only [g, projIcc_of_mem hab ht] at hprim
    refine hprim.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by
      have hcongr : ∫ r in τ..t, g r = ∫ r in τ..t, (A r (γ r) + f r (γ r)) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          simp [g, projIcc_of_mem hab (uIcc_subset_Icc hτ ht hr)]
      rw [hcongr, ← hint t ht])
    have hcongr : ∫ r in τ..s, g r = ∫ r in τ..s, (A r (γ r) + f r (γ r)) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        simp [g, projIcc_of_mem hab (uIcc_subset_Icc hτ hs hr)]
    rw [hcongr, ← hint s hs]

/-- Compact-interval Grönwall uniqueness for solutions of `y' = A(t) y + f(t, y)` on `[0, b]`. -/
theorem eqOn_of_isQuasilinearSolOn_Icc {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) (hv_int : IntegrableOn v (Icc 0 b))
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy₁ : IsQuasilinearSolOn A f (Icc 0 b) y₁)
    (hy₂ : IsQuasilinearSolOn A f (Icc 0 b) y₂)
    (hinit : y₁ τ = y₂ τ) :
    EqOn y₁ y₂ (Icc 0 b) := by
  have hy₁_int := (isQuasilinearSolOn_iff_integral hA hf hτ).mp hy₁
  have hy₂_int := (isQuasilinearSolOn_iff_integral hA hf hτ).mp hy₂
  have hw_cont : ContinuousOn A (Icc 0 b) := hA.mono fun s hs ↦ hs.1
  let w : ℝ → ℝ := fun s ↦ ‖A s‖ + v s
  have hw_nn : ∀ s ∈ Icc 0 b, 0 ≤ w s := fun s hs ↦
    add_nonneg (norm_nonneg _) (hf.nonneg_v hs.1)
  have hw_int : IntegrableOn w (Icc 0 b) := hw_cont.norm.integrableOn_Icc.add hv_int
  have hdiff_cont : ContinuousOn (fun s ↦ ‖y₁ s - y₂ s‖) (Icc 0 b) :=
    (hy₁_int.1.sub hy₂_int.1).norm
  have hdiff_int (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Icc 0 b) (hs₂ : s₂ ∈ Icc 0 b) (hle : s₁ ≤ s₂) :
      ‖y₁ s₂ - y₂ s₂‖ ≤ ‖y₁ s₁ - y₂ s₁‖ + ∫ r in s₁..s₂, w r * ‖y₁ r - y₂ r‖ := by
    have hs₁' := (isQuasilinearSolOn_iff_integral hA hf hs₁).mp hy₁
    have hs₂' := (isQuasilinearSolOn_iff_integral hA hf hs₁).mp hy₂
    have hi1 : IntervalIntegrable (fun r ↦ A r (y₁ r) + f r (y₁ r)) volume s₁ s₂ := by
      have hc : ContinuousOn (fun r ↦ quasilinearField A f r (y₁ r)) (Icc 0 b) :=
        ((continuous_quasilinearField hA hf).continuousOn).comp
          (continuousOn_id.prodMk hy₁_int.1) (mapsTo_univ _ _)
      exact ((hc.mono (uIcc_subset_Icc hs₁ hs₂)).congr fun r hr ↦ by
        simp [quasilinearField, max_eq_left (uIcc_subset_Icc hs₁ hs₂ hr).1]).intervalIntegrable
    have hi2 : IntervalIntegrable (fun r ↦ A r (y₂ r) + f r (y₂ r)) volume s₁ s₂ := by
      have hc : ContinuousOn (fun r ↦ quasilinearField A f r (y₂ r)) (Icc 0 b) :=
        ((continuous_quasilinearField hA hf).continuousOn).comp
          (continuousOn_id.prodMk hy₂_int.1) (mapsTo_univ _ _)
      exact ((hc.mono (uIcc_subset_Icc hs₁ hs₂)).congr fun r hr ↦ by
        simp [quasilinearField, max_eq_left (uIcc_subset_Icc hs₁ hs₂ hr).1]).intervalIntegrable
    have hsub_eq : y₁ s₂ - y₂ s₂ = (y₁ s₁ - y₂ s₁) +
        ∫ r in s₁..s₂, ((A r (y₁ r) + f r (y₁ r)) - (A r (y₂ r) + f r (y₂ r))) := by
      rw [hs₁'.2 s₂ hs₂, hs₂'.2 s₂ hs₂, intervalIntegral.integral_sub hi1 hi2]
      abel
    have hnorm_int : ‖∫ r in s₁..s₂, ((A r (y₁ r) + f r (y₁ r)) - (A r (y₂ r) + f r (y₂ r)))‖ ≤
        ∫ r in s₁..s₂, w r * ‖y₁ r - y₂ r‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hle
        (Eventually.of_forall fun r hr ↦ ?_) ?_
      · have hr0 : 0 ≤ r := hs₁.1.trans hr.1.le
        calc ‖(A r (y₁ r) + f r (y₁ r)) - (A r (y₂ r) + f r (y₂ r))‖
            = ‖A r (y₁ r - y₂ r) + (f r (y₁ r) - f r (y₂ r))‖ := by rw [map_sub]; abel_nf
          _ ≤ ‖A r (y₁ r - y₂ r)‖ + ‖f r (y₁ r) - f r (y₂ r)‖ := norm_add_le _ _
          _ ≤ ‖A r‖ * ‖y₁ r - y₂ r‖ + v r * ‖y₁ r - y₂ r‖ :=
                add_le_add ((A r).le_opNorm _) (hf.norm_sub_le hr0 _ _)
          _ = w r * ‖y₁ r - y₂ r‖ := (add_mul _ _ _).symm
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
        exact (hw_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2)).mul_continuousOn
          (hdiff_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2)) isCompact_Icc
    rw [hsub_eq]
    exact (norm_add_le _ _).trans (by linarith [hnorm_int])
  intro t ht
  rcases le_total τ t with hτt | htτ
  · have hstep := le_mul_exp_of_le_add_integral_Icc_left (y := fun s ↦ ‖y₁ s - y₂ s‖) (w := w)
      (a := τ) (b := t) (C := 0) le_rfl (hdiff_cont.mono (Icc_subset_Icc hτ.1 ht.2))
      (fun _ _ ↦ norm_nonneg _) (fun s hs ↦ hw_nn s ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩)
      (hw_int.mono_set (Icc_subset_Icc hτ.1 ht.2))
      (fun s hs ↦ by
        have h0 := hdiff_int τ s hτ ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩ hs.1
        simpa [hinit] using h0) ⟨hτt, le_rfl⟩
    rw [zero_mul] at hstep
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hstep)
  · have hstep := le_mul_exp_of_le_add_integral_Icc_right (y := fun s ↦ ‖y₁ s - y₂ s‖) (w := w)
      (a := t) (b := τ) (C := 0) le_rfl (hdiff_cont.mono (Icc_subset_Icc ht.1 hτ.2))
      (fun _ _ ↦ norm_nonneg _) (fun s hs ↦ hw_nn s ⟨ht.1.trans hs.1, hs.2.trans hτ.2⟩)
      (hw_int.mono_set (Icc_subset_Icc ht.1 hτ.2))
      (fun s hs ↦ by
        have hs' : s ∈ Icc 0 b := ⟨ht.1.trans hs.1, hs.2.trans hτ.2⟩
        have hi1 : IntervalIntegrable (fun r ↦ A r (y₁ r) + f r (y₁ r)) volume s τ := by
          have hc : ContinuousOn (fun r ↦ quasilinearField A f r (y₁ r)) (Icc 0 b) :=
            ((continuous_quasilinearField hA hf).continuousOn).comp
              (continuousOn_id.prodMk hy₁_int.1) (mapsTo_univ _ _)
          exact ((hc.mono (uIcc_subset_Icc hs' hτ)).congr fun r hr ↦ by
            simp [quasilinearField, max_eq_left (uIcc_subset_Icc hs' hτ hr).1]).intervalIntegrable
        have hi2 : IntervalIntegrable (fun r ↦ A r (y₂ r) + f r (y₂ r)) volume s τ := by
          have hc : ContinuousOn (fun r ↦ quasilinearField A f r (y₂ r)) (Icc 0 b) :=
            ((continuous_quasilinearField hA hf).continuousOn).comp
              (continuousOn_id.prodMk hy₂_int.1) (mapsTo_univ _ _)
          exact ((hc.mono (uIcc_subset_Icc hs' hτ)).congr fun r hr ↦ by
            simp [quasilinearField, max_eq_left (uIcc_subset_Icc hs' hτ hr).1]).intervalIntegrable
        have hsub : y₁ s - y₂ s = (y₁ τ - y₂ τ) -
            ∫ r in s..τ, ((A r (y₁ r) + f r (y₁ r)) - (A r (y₂ r) + f r (y₂ r))) := by
          have h1 := hy₁_int.2 s hs'
          have h2 := hy₂_int.2 s hs'
          rw [intervalIntegral.integral_symm s τ] at h1 h2
          rw [h1, h2, intervalIntegral.integral_sub hi1 hi2]
          abel
        have hnorm_int : ‖∫ r in s..τ, ((A r (y₁ r) + f r (y₁ r)) - (A r (y₂ r) + f r (y₂ r)))‖ ≤
            ∫ r in s..τ, w r * ‖y₁ r - y₂ r‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.2
            (Eventually.of_forall fun r hr ↦ ?_) ?_
          · have hr0 : 0 ≤ r := hs'.1.trans hr.1.le
            calc ‖(A r (y₁ r) + f r (y₁ r)) - (A r (y₂ r) + f r (y₂ r))‖
                = ‖A r (y₁ r - y₂ r) + (f r (y₁ r) - f r (y₂ r))‖ := by rw [map_sub]; abel_nf
              _ ≤ ‖A r (y₁ r - y₂ r)‖ + ‖f r (y₁ r) - f r (y₂ r)‖ := norm_add_le _ _
              _ ≤ ‖A r‖ * ‖y₁ r - y₂ r‖ + v r * ‖y₁ r - y₂ r‖ :=
                    add_le_add ((A r).le_opNorm _) (hf.norm_sub_le hr0 _ _)
              _ = w r * ‖y₁ r - y₂ r‖ := (add_mul _ _ _).symm
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.2]
            exact (hw_int.mono_set (Icc_subset_Icc hs'.1 hτ.2)).mul_continuousOn
              (hdiff_cont.mono (Icc_subset_Icc hs'.1 hτ.2)) isCompact_Icc
        rw [hsub, hinit, sub_self, zero_sub, norm_neg, zero_add]
        exact hnorm_int) ⟨le_rfl, htτ⟩
    rw [zero_mul] at hstep
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hstep)

private lemma continuousOn_iteratedFDeriv_clm_of_continuousOn {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (k : ℕ) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (fun y ↦ A p.1 y) p.2)
      (Ici 0 ×ˢ univ) := by
  cases k with
  | zero =>
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ 0 (fun y ↦ A p.1 y) p.2) =
        (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).symm ∘
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2) := by
      ext p; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      ((hA.comp continuousOn_fst (fun p (hp : p ∈ Ici 0 ×ˢ univ) ↦ hp.1)).clm_apply
        continuousOn_snd)
  | succ k =>
    cases k with
    | zero =>
      have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ 1 (fun y ↦ A p.1 y) p.2) =
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).symm ∘
            (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1) := by
        ext p m; simp [(A p.1).fderiv]
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
        (hA.comp continuousOn_fst (fun p (hp : p ∈ Ici 0 ×ˢ univ) ↦ hp.1))
    | succ k =>
      have hzero : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ (k + 2) (fun y ↦ A p.1 y) p.2) = fun _ ↦ 0 := by
        ext p m
        have hderiv1 : (fun y ↦ fderiv ℝ (fun z ↦ A p.1 z) y) = fun _ ↦ A p.1 := by
          ext y w; simp [(A p.1).fderiv]
        rw [iteratedFDeriv_succ_apply_right, hderiv1,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
        simp
      rw [hzero]
      exact continuousOn_const

private lemma continuousOn_iteratedFDeriv_bilinear {E H F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : H →L[ℝ] F →L[ℝ] G)
    {φ : E → H} {g : ℝ → E → F} {s : Set ℝ} {r : ℕ}
    (hφ : ContDiff ℝ r φ)
    (hg_smooth : ∀ t ∈ s, ContDiff ℝ r (g t))
    (hg_iter : ∀ k ≤ r, ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2) (s ×ˢ univ)) :
    ∀ k ≤ r, ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun y ↦ B (φ y) (g p.1 y)) p.2) (s ×ˢ univ) := by
  intro k hk
  induction k generalizing H F G r with
  | zero =>
    have h0 : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (fun y ↦ B (φ y) (g p.1 y)) p.2) =
        (continuousMultilinearCurryFin0 ℝ E G).symm ∘
          (fun p : ℝ × E ↦ B (φ p.2) (g p.1 p.2)) := by
      ext p; simp
    have hg0 : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (s ×ˢ univ) := by
      have hf0 : (fun p : ℝ × E ↦ g p.1 p.2) =
          (continuousMultilinearCurryFin0 ℝ E F) ∘
            (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2) := by
        ext p; simp [continuousMultilinearCurryFin0_apply]
      rw [hf0]
      exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
        (hg_iter 0 (Nat.zero_le r))
    rw [h0]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp_continuousOn
      ((B.continuous.comp (hφ.continuous.comp continuous_snd)).continuousOn.clm_apply hg0)
  | succ k ih =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hr_ne : ((r' + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
    have hk_le : k ≤ r' := Nat.le_of_succ_le_succ hk
    have hk_le' : (k : ℕ∞ω) ≤ r' := by exact_mod_cast hk_le
    have hsucc : ∀ p ∈ s ×ˢ univ,
        iteratedFDeriv ℝ (k + 1) (fun y ↦ B (φ y) (g p.1 y)) p.2 =
          (continuousMultilinearCurryRightEquiv' ℝ k E G).symm
            (iteratedFDeriv ℝ k (fun y ↦ B.precompL E (fderiv ℝ φ y) (g p.1 y)) p.2 +
              iteratedFDeriv ℝ k (fun y ↦ B.precompR E (φ y) (fderiv ℝ (g p.1) y)) p.2) := by
      intro p hp
      have hd1 : ∀ y, DifferentiableAt ℝ φ y := hφ.differentiable hr_ne
      have hd2 : ∀ y, DifferentiableAt ℝ (g p.1) y :=
        (hg_smooth p.1 hp.1).differentiable hr_ne
      have hfd : (fun y ↦ fderiv ℝ (fun z ↦ B (φ z) (g p.1 z)) y) =
          (fun y ↦ B.precompL E (fderiv ℝ φ y) (g p.1 y)) +
            (fun y ↦ B.precompR E (φ y) (fderiv ℝ (g p.1) y)) := by
        ext y w
        have hfb := (B.hasFDerivAt_of_bilinear (hd1 y).hasFDerivAt (hd2 y).hasFDerivAt).fderiv
        simpa [Pi.add_apply, add_comm] using congrFun (congrArg DFunLike.coe hfb) w
      have hcd1 : ContDiff ℝ k (fun y ↦ B.precompL E (fderiv ℝ φ y) (g p.1 y)) :=
        (B.precompL E).isBoundedBilinearMap.contDiff.comp₂
          ((hφ.fderiv_right (m := (r' : ℕ∞ω)) (by simp)).of_le hk_le')
          ((hg_smooth p.1 hp.1).of_le (by exact_mod_cast hk_le.trans (Nat.le_succ r')))
      have hcd2 : ContDiff ℝ k (fun y ↦ B.precompR E (φ y) (fderiv ℝ (g p.1) y)) :=
        (B.precompR E).isBoundedBilinearMap.contDiff.comp₂
          (hφ.of_le (by exact_mod_cast hk_le.trans (Nat.le_succ r')))
          (((hg_smooth p.1 hp.1).fderiv_right (m := (r' : ℕ∞ω)) (by simp)).of_le hk_le')
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd,
        iteratedFDeriv_add hcd1 hcd2, Pi.add_apply]
    have hg_le : ∀ j ≤ k, ContinuousOn
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (g p.1) p.2) (s ×ˢ univ) :=
      fun j hj ↦ hg_iter j (hj.trans (Nat.le_of_succ_le hk))
    have hg'_iter : ∀ j ≤ k, ContinuousOn
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (g p.1) y) p.2) (s ×ˢ univ) := by
      intro j hj
      have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (g p.1) y) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ j E F) ∘
            (fun p : ℝ × E ↦ iteratedFDeriv ℝ (j + 1) (g p.1) p.2) := by
        ext p m; simp [iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp_continuousOn
        (hg_iter (j + 1) (Nat.succ_le_succ (hj.trans hk_le)))
    have hterm1 : ContinuousOn
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun y ↦ B.precompL E (fderiv ℝ φ y) (g p.1 y)) p.2)
        (s ×ˢ univ) :=
      ih (H := E →L[ℝ] H) (F := F) (G := E →L[ℝ] G) (r := k)
        (B.precompL E) ((hφ.fderiv_right (m := (r' : ℕ∞ω)) (by simp)).of_le hk_le')
        (fun t ht ↦ (hg_smooth t ht).of_le (by exact_mod_cast hk_le.trans (Nat.le_succ r')))
        (fun j hj ↦ hg_le j hj) le_rfl
    have hterm2 : ContinuousOn
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun y ↦ B.precompR E (φ y) (fderiv ℝ (g p.1) y)) p.2)
        (s ×ˢ univ) :=
      ih (H := H) (F := E →L[ℝ] F) (G := E →L[ℝ] G) (r := k)
        (B.precompR E) (hφ.of_le (by exact_mod_cast hk_le.trans (Nat.le_succ r')))
        (fun t ht ↦ ((hg_smooth t ht).fderiv_right (m := (r' : ℕ∞ω)) (by simp)).of_le hk_le')
        (fun j hj ↦ hg'_iter j hj) le_rfl
    refine ((continuousMultilinearCurryRightEquiv' ℝ k E G).symm.continuous.comp_continuousOn
      (hterm1.add hterm2)).congr fun p hp ↦ hsucc p hp

/-- Smooth spatial cutoff vector field on `[0, b] × ℝ^d` coinciding with `A(t) y + f(t, y)` on
`[0, b] × closedBall 0 R`, and vanishing outside `ball 0 (R + 1)`. -/
private noncomputable def truncatedQuasilinearField {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨R, R + 1, hR, by linarith⟩
  χ y • quasilinearField A f t y

private lemma truncatedQuasilinearField_eq_of_mem_closedBall {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) {y : EuclideanSpace ℝ (Fin d)}
    (hy : ‖y‖ ≤ R) :
    truncatedQuasilinearField A f R hR t y = A t y + f t y := by
  dsimp only [truncatedQuasilinearField]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) χ.rIn := by
    simpa [χ, Metric.mem_closedBall, dist_zero_right] using hy
  rw [χ.one_of_mem_closedBall hmem, one_smul]
  simp [quasilinearField, max_eq_left ht]

private lemma truncatedQuasilinearField_eq_zero_of_le_norm {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (t : ℝ) {y : EuclideanSpace ℝ (Fin d)} (hy : R + 1 ≤ ‖y‖) :
    truncatedQuasilinearField A f R hR t y = 0 := by
  dsimp only [truncatedQuasilinearField]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  have hdist : χ.rOut ≤ dist y 0 := by simpa [χ, dist_zero_right] using hy
  rw [χ.zero_of_le_dist hdist, zero_smul]

private lemma contDiff_truncatedQuasilinearField {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : ℕ} (hf_smooth : HasSpatialSmoothness f r)
    (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ r (truncatedQuasilinearField A f R hR t) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  have hχ : ContDiff ℝ r (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (χ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hcd : ContDiff ℝ r (fun y ↦ χ y • (A t y + f t y)) :=
    hχ.smul ((A t).contDiff.add (hf_smooth.contDiff ht))
  have heq : truncatedQuasilinearField A f R hR t = fun y ↦ χ y • (A t y + f t y) := by
    ext y
    dsimp only [truncatedQuasilinearField, quasilinearField]
    rw [max_eq_left ht]
  rwa [heq]

private lemma continuousOn_iteratedFDeriv_truncatedQuasilinearField {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : ℕ} (hA : ContinuousOn A (Ici 0)) (hf_smooth : HasSpatialSmoothness f r)
    (R : ℝ) (hR : 0 < R) {k : ℕ} (hk : k ≤ r) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (truncatedQuasilinearField A f R hR p.1) p.2)
      (Ici 0 ×ˢ univ) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  have hχ : ContDiff ℝ r (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (χ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hq_smooth : ∀ t ∈ Ici (0 : ℝ), ContDiff ℝ r (fun y ↦ A t y + f t y) := fun t ht ↦
    (A t).contDiff.add (hf_smooth.contDiff ht)
  have hq_iter : ∀ j ≤ r, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ j (fun y ↦ A p.1 y + f p.1 y) p.2) (Ici 0 ×ˢ univ) := by
    intro j hj
    have hsum : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ j (fun y ↦ A p.1 y) p.2 +
            iteratedFDeriv ℝ j (f p.1) p.2) (Ici 0 ×ˢ univ) :=
      (continuousOn_iteratedFDeriv_clm_of_continuousOn hA j).add
        (hf_smooth.continuousOn_iteratedFDeriv hj)
    refine hsum.congr fun p hp ↦ ?_
    have h1 := iteratedFDeriv_add (i := j) ((A p.1).contDiff.of_le (by exact_mod_cast le_top))
      ((hf_smooth.contDiff hp.1).of_le (by exact_mod_cast hj))
    exact congrFun h1 p.2
  have hbil := continuousOn_iteratedFDeriv_bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    hχ hq_smooth hq_iter k hk
  refine hbil.congr fun p hp ↦ ?_
  have heq_y : truncatedQuasilinearField A f R hR p.1 =
      fun y ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (χ y) (A p.1 y + f p.1 y) := by
    ext y
    simp only [truncatedQuasilinearField, quasilinearField, max_eq_left hp.1,
      ContinuousLinearMap.lsmul_apply]
    rfl
  dsimp only
  rw [heq_y]

private lemma lip_truncatedQuasilinearField_Icc {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (hf_smooth : HasSpatialSmoothness f 1)
    {b : ℝ} (_hb : 0 ≤ b) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 b, ∀ y₁ y₂,
      ‖truncatedQuasilinearField A f R hR t y₁ - truncatedQuasilinearField A f R hR t y₂‖ ≤
        K * ‖y₁ - y₂‖ := by
  have h1 := continuousOn_iteratedFDeriv_truncatedQuasilinearField hA hf_smooth R hR le_rfl
  have hfd : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (truncatedQuasilinearField A f R hR p.1) p.2)
      (Icc 0 b ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2)) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (truncatedQuasilinearField A f R hR p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))) ∘
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            iteratedFDeriv ℝ 1 (truncatedQuasilinearField A f R hR p.1) p.2) := by
      ext p w; simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact ((continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn h1).mono
      (prod_mono Icc_subset_Ici_self (subset_univ _))
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall 0 (R + 2))).exists_bound_of_continuousOn hfd
  refine ⟨max M 0, fun t ht y₁ y₂ ↦ ?_⟩
  have hdiff : Differentiable ℝ (truncatedQuasilinearField A f R hR t) :=
    (contDiff_truncatedQuasilinearField hf_smooth R hR ht.1).differentiable one_ne_zero
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ ?_) (mem_univ y₂) (mem_univ y₁)
  by_cases hz : ‖z‖ ≤ R + 2
  · have hmem : (t, z) ∈ Icc 0 b ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2) :=
      ⟨ht, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
    exact (hM (t, z) hmem).trans (le_max_left _ _)
  · have hz_lt : R + 2 < ‖z‖ := lt_of_not_ge hz
    have hev : truncatedQuasilinearField A f R hR t =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [Metric.ball_mem_nhds z (by linarith : (0 : ℝ) < 1)] with w hw
      have hw_norm : R + 1 ≤ ‖w‖ := by
        have hd : ‖z - w‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hw
        linarith [norm_sub_norm_le z w]
      exact truncatedQuasilinearField_eq_zero_of_le_norm A f hR t hw_norm
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp

private lemma truncatedQuasilinearField_nonautFlow_norm_lt {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) (hu_int : IntegrableOn u (Icc 0 b))
    {KA : ℝ} (hKA : ∀ s ∈ Icc 0 b, ‖A s‖ ≤ KA)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {η : EuclideanSpace ℝ (Fin d)} (hη : ‖η‖ ≤ R₀)
    {R : ℝ} (hR : 0 < R)
    (hR_large : (R₀ + (∫ s in Icc 0 b, u s) + 1) * Real.exp (max KA 0 * b) + 1 ≤ R)
    {KL : ℝ}
    (hKL : ∀ t ∈ Icc 0 b, ∀ y₁ y₂,
      ‖truncatedQuasilinearField A f R hR t y₁ - truncatedQuasilinearField A f R hR t y₂‖ ≤
        KL * ‖y₁ - y₂‖) :
    ∀ t ∈ Icc 0 b, ‖ODE.nonautFlow (truncatedQuasilinearField A f R hR) 0 b τ η t‖ < R := by
  intro t ht
  set MA := max KA 0
  set U := ∫ s in Icc 0 b, u s
  have hU_nn : 0 ≤ U := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hf.nonneg_u hs.1
  have hcont_trunc : ContinuousOn (uncurry (truncatedQuasilinearField A f R hR))
      (Icc 0 b ×ˢ univ) := by
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
    exact (χ.continuous.comp continuous_snd).continuousOn.smul
      (continuous_quasilinearField hA hf).continuousOn
  let γ := ODE.nonautFlow (truncatedQuasilinearField A f R hR) 0 b τ η
  have hγ_cont : ContinuousOn γ (Icc 0 b) := ODE.continuousOn_nonautFlow hτ hcont_trunc hKL η
  have hγ_int : ∀ s ∈ Icc 0 b,
      γ s = η + ∫ r in τ..s, truncatedQuasilinearField A f R hR r (γ r) :=
    fun s hs ↦ ODE.nonautFlow_eq_integral hτ hcont_trunc hKL η hs
  have hle_pt : ∀ s₁ s₂, s₁ ∈ Icc 0 b → s₂ ∈ Icc 0 b → s₁ ≤ s₂ →
      ∀ r ∈ Ioc s₁ s₂, ‖truncatedQuasilinearField A f R hR r (γ r)‖ ≤ MA * ‖γ r‖ + u r :=
    fun s₁ s₂ hs₁ hs₂ _ r hr ↦ by
      have hr0 : 0 ≤ r := hs₁.1.trans hr.1.le
      have hr_mem : r ∈ Icc 0 b := ⟨hr0, hr.2.trans hs₂.2⟩
      let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
      have hχ1 : ‖χ (γ r)‖ ≤ 1 := by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
      calc ‖truncatedQuasilinearField A f R hR r (γ r)‖
          = ‖χ (γ r)‖ * ‖quasilinearField A f r (γ r)‖ := norm_smul _ _
        _ ≤ 1 * ‖A r (γ r) + f r (γ r)‖ := by gcongr; simp [quasilinearField, max_eq_left hr0]
        _ ≤ ‖A r (γ r)‖ + ‖f r (γ r)‖ := by rw [one_mul]; exact norm_add_le _ _
        _ ≤ ‖A r‖ * ‖γ r‖ + u r := add_le_add ((A r).le_opNorm _) (hf.norm_le hr0 _)
        _ ≤ MA * ‖γ r‖ + u r := by gcongr; exact (hKA r hr_mem).trans (le_max_left _ _)
  rcases le_total τ t with hτt | htτ
  · have hstep := le_mul_exp_of_le_add_integral_Icc_left (y := fun s ↦ ‖γ s‖)
      (w := fun _ ↦ MA) (a := τ) (b := t) (C := R₀ + U) (by positivity)
      (hγ_cont.norm.mono (Icc_subset_Icc hτ.1 ht.2)) (fun _ _ ↦ norm_nonneg _)
      (fun _ _ ↦ le_max_right _ _) (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (fun s hs ↦ by
        have hs' : s ∈ Icc 0 b := ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
        have h_int_MA : IntervalIntegrable (fun r ↦ MA * ‖γ r‖) volume τ s :=
          (continuousOn_const.mul (hγ_cont.norm.mono (uIcc_subset_Icc hτ hs'))).intervalIntegrable
        have h_int_u : IntervalIntegrable u volume τ s := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
          exact hu_int.mono_set (Icc_subset_Icc hτ.1 hs'.2)
        have h_norm_int := intervalIntegral.norm_integral_le_of_norm_le hs.1
          (Eventually.of_forall (hle_pt τ s hτ hs' hs.1)) (h_int_MA.add h_int_u)
        rw [intervalIntegral.integral_add h_int_MA h_int_u] at h_norm_int
        have h_u_le : ∫ r in τ..s, u r ≤ U := by
          rw [intervalIntegral.integral_of_le hs.1]
          exact setIntegral_mono_set hu_int (ae_restrict_of_forall_mem measurableSet_Icc
            fun r hr ↦ hf.nonneg_u hr.1)
            (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc hτ.1 hs'.2 (Ioc_subset_Icc_self hr))
        rw [hγ_int s hs']
        calc ‖η + ∫ r in τ..s, truncatedQuasilinearField A f R hR r (γ r)‖
            ≤ ‖η‖ + ‖∫ r in τ..s, truncatedQuasilinearField A f R hR r (γ r)‖ := norm_add_le _ _
          _ ≤ R₀ + ((∫ r in τ..s, MA * ‖γ r‖) + ∫ r in τ..s, u r) :=
                add_le_add hη h_norm_int
          _ ≤ (R₀ + U) + ∫ r in τ..s, MA * ‖γ r‖ := by linarith) ⟨hτt, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
    have hMA_nn : 0 ≤ MA := le_max_right _ _
    have h_exp : (t - τ) * MA ≤ MA * b := by
      rw [mul_comm MA b]
      exact mul_le_mul_of_nonneg_right (by linarith [hτ.1, ht.2]) hMA_nn
    calc ‖γ t‖ ≤ (R₀ + U) * Real.exp ((t - τ) * MA) := hstep
      _ ≤ (R₀ + U) * Real.exp (MA * b) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp) (by positivity)
      _ ≤ (R₀ + U + 1) * Real.exp (MA * b) := by
            nlinarith [Real.exp_pos (MA * b)]
      _ < R := by
            have h1 : (R₀ + U + 1) * Real.exp (MA * b) + 1 ≤ R := hR_large
            linarith
  · have hstep := le_mul_exp_of_le_add_integral_Icc_right (y := fun s ↦ ‖γ s‖)
      (w := fun _ ↦ MA) (a := t) (b := τ) (C := R₀ + U) (by positivity)
      (hγ_cont.norm.mono (Icc_subset_Icc ht.1 hτ.2)) (fun _ _ ↦ norm_nonneg _)
      (fun _ _ ↦ le_max_right _ _) (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (fun s hs ↦ by
        have hs' : s ∈ Icc 0 b := ⟨ht.1.trans hs.1, hs.2.trans hτ.2⟩
        have h_int_MA : IntervalIntegrable (fun r ↦ MA * ‖γ r‖) volume s τ :=
          (continuousOn_const.mul (hγ_cont.norm.mono (uIcc_subset_Icc hs' hτ))).intervalIntegrable
        have h_int_u : IntervalIntegrable u volume s τ := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.2]
          exact hu_int.mono_set (Icc_subset_Icc hs'.1 hτ.2)
        have h_norm_int := intervalIntegral.norm_integral_le_of_norm_le hs.2
          (Eventually.of_forall (hle_pt s τ hs' hτ hs.2)) (h_int_MA.add h_int_u)
        rw [intervalIntegral.integral_add h_int_MA h_int_u] at h_norm_int
        have h_u_le : ∫ r in s..τ, u r ≤ U := by
          rw [intervalIntegral.integral_of_le hs.2]
          exact setIntegral_mono_set hu_int (ae_restrict_of_forall_mem measurableSet_Icc
            fun r hr ↦ hf.nonneg_u hr.1)
            (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc hs'.1 hτ.2 (Ioc_subset_Icc_self hr))
        have hsub : γ s = η - ∫ r in s..τ, truncatedQuasilinearField A f R hR r (γ r) := by
          rw [hγ_int s hs', intervalIntegral.integral_symm s τ]; abel
        rw [hsub]
        calc ‖η - ∫ r in s..τ, truncatedQuasilinearField A f R hR r (γ r)‖
            ≤ ‖η‖ + ‖∫ r in s..τ, truncatedQuasilinearField A f R hR r (γ r)‖ := norm_sub_le _ _
          _ ≤ R₀ + ((∫ r in s..τ, MA * ‖γ r‖) + ∫ r in s..τ, u r) :=
                add_le_add hη h_norm_int
          _ ≤ (R₀ + U) + ∫ r in s..τ, MA * ‖γ r‖ := by linarith) ⟨le_rfl, htτ⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
    have hMA_nn : 0 ≤ MA := le_max_right _ _
    have h_exp : (τ - t) * MA ≤ MA * b := by
      rw [mul_comm MA b]
      exact mul_le_mul_of_nonneg_right (by linarith [ht.1, hτ.2]) hMA_nn
    calc ‖γ t‖ ≤ (R₀ + U) * Real.exp ((τ - t) * MA) := hstep
      _ ≤ (R₀ + U) * Real.exp (MA * b) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp) (by positivity)
      _ ≤ (R₀ + U + 1) * Real.exp (MA * b) := by
            nlinarith [Real.exp_pos (MA * b)]
      _ < R := by
            have h1 : (R₀ + U + 1) * Real.exp (MA * b) + 1 ≤ R := hR_large
            linarith

private lemma exists_isQuasilinearSolOn_of_smooth_Icc {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) (hu_int : IntegrableOn u (Icc 0 b))
    (η : EuclideanSpace ℝ (Fin d)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      IsQuasilinearSolOn A f (Icc 0 b) γ ∧ γ τ = η := by
  have hab : (0 : ℝ) ≤ b := hτ.1.trans hτ.2
  obtain ⟨KA, hKA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono Icc_subset_Ici_self)
  set MA := max KA 0
  set U := ∫ s in Icc 0 b, u s
  have hU_nn : 0 ≤ U := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hf.nonneg_u hs.1
  set R := (‖η‖ + U + 1) * Real.exp (MA * b) + 1
  have hR : 0 < R := by positivity
  obtain ⟨KL, hKL⟩ := lip_truncatedQuasilinearField_Icc hA hf_smooth hab R hR
  have hcont_trunc : ContinuousOn (uncurry (truncatedQuasilinearField A f R hR))
      (Icc 0 b ×ˢ univ) := by
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
    exact (χ.continuous.comp continuous_snd).continuousOn.smul
      (continuous_quasilinearField hA hf).continuousOn
  let γ := ODE.nonautFlow (truncatedQuasilinearField A f R hR) 0 b τ η
  have hR_le : (‖η‖ + (∫ s in Icc 0 b, u s) + 1) * Real.exp (max KA 0 * b) + 1 ≤ R :=
    le_rfl
  have hγ_bound := truncatedQuasilinearField_nonautFlow_norm_lt hA hf hτ hu_int hKA
    (norm_nonneg η) le_rfl hR hR_le hKL
  refine ⟨γ, fun s hs ↦ ?_, ODE.nonautFlow_init _ hτ η⟩
  have hderiv := ODE.hasDerivWithinAt_nonautFlow hτ hcont_trunc hKL η hs
  rwa [truncatedQuasilinearField_eq_of_mem_closedBall A f hR hs.1 (hγ_bound s hs).le] at hderiv

private lemma isQuasilinearSolOn_quasilinearSol_Icc {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) (η : EuclideanSpace ℝ (Fin d)) :
    IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η) := by
  have hab : (0 : ℝ) ≤ b := hτ.1.trans hτ.2
  obtain ⟨γ₀, hγ₀_sol, hγ₀_init⟩ :=
    exists_isQuasilinearSolOn_of_smooth_Icc hA hf hf_smooth hτ (hu_loc b hab) η
  have heq : EqOn (quasilinearSol A f τ η) γ₀ (Icc 0 b) := fun t ht ↦ by
    have hex : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        IsQuasilinearSolOn A f (Icc 0 (max t τ + 1)) γ ∧ γ τ = η :=
      exists_isQuasilinearSolOn_of_smooth_Icc hA hf hf_smooth
        ⟨hτ.1, (le_max_right t τ).trans (by linarith)⟩
        (hu_loc _ (le_trans hτ.1 ((le_max_right t τ).trans (by linarith)))) η
    rw [quasilinearSol_def]
    simp only [dite_eq_left, hex]
    set γt := Classical.choose hex
    have hγt_sol : IsQuasilinearSolOn A f (Icc 0 (max t τ + 1)) γt := (Classical.choose_spec hex).1
    have hγt_init : γt τ = η := (Classical.choose_spec hex).2
    have hsub1 : Icc 0 (min b (max t τ + 1)) ⊆ Icc 0 (max t τ + 1) :=
      Icc_subset_Icc_right (min_le_right _ _)
    have hsub2 : Icc 0 (min b (max t τ + 1)) ⊆ Icc 0 b :=
      Icc_subset_Icc_right (min_le_left _ _)
    have hτ_min : τ ∈ Icc 0 (min b (max t τ + 1)) :=
      ⟨hτ.1, le_min hτ.2 ((le_max_right t τ).trans (by linarith))⟩
    have ht_min : t ∈ Icc 0 (min b (max t τ + 1)) :=
      ⟨ht.1, le_min ht.2 ((le_max_left t τ).trans (by linarith))⟩
    have hu_eq := eqOn_of_isQuasilinearSolOn_Icc hA hf hτ_min
      ((hv_loc b hab).mono_set hsub2)
      (fun s hs ↦ (hγt_sol s (hsub1 hs)).mono hsub1)
      (fun s hs ↦ (hγ₀_sol s (hsub2 hs)).mono hsub2)
      (hγt_init.trans hγ₀_init.symm)
    exact hu_eq ht_min
  intro t ht
  have hd := (hγ₀_sol t ht).congr heq (heq ht)
  simpa only [heq ht] using hd

/-- If `u` and `v` are locally integrable on `[0, b]` for all `b ≥ 0` and `f` satisfies
`HasSpatialSmoothness f 1`, then `quasilinearSol A f τ η` is a global solution of
`y' = A(t) y + f(t, y)` on `[0, ∞)`. -/
theorem isQuasilinearSolOn_quasilinearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    IsQuasilinearSolOn A f (Ici 0) (quasilinearSol A f τ η) := by
  intro t ht
  have hb : τ ∈ Icc 0 (max t τ + 1) := ⟨hτ, (le_max_right t τ).trans (by linarith)⟩
  have hsol := isQuasilinearSolOn_quasilinearSol_Icc hA hf hf_smooth hu_loc hv_loc hb η
  rcases ht.eq_or_lt with rfl | hpos
  · have hsub : Icc 0 (max 0 τ + 1) ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      Icc_mem_nhdsGE (by linarith [le_max_right (0 : ℝ) τ])
    exact (hsol 0 ⟨le_rfl, by linarith [le_max_right (0 : ℝ) τ]⟩).mono_of_mem_nhdsWithin hsub
  · have hmem : Icc 0 (max t τ + 1) ∈ 𝓝 t :=
      Icc_mem_nhds hpos (lt_of_le_of_lt (le_max_left t τ) (by linarith))
    exact ((hsol t ⟨ht, (le_max_left t τ).trans (by linarith)⟩).hasDerivAt hmem).hasDerivWithinAt

/-- Within-half-line derivative `HasDerivWithinAt` of `quasilinearSol A f τ η` at `t ≥ 0`. -/
theorem hasDerivWithinAt_quasilinearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (quasilinearSol A f τ η)
      (A t (quasilinearSol A f τ η t) + f t (quasilinearSol A f τ η t)) (Ici 0) t :=
  isQuasilinearSolOn_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτ η t ht

/-- Interior derivative `HasDerivAt (quasilinearSol A f τ η) (A t y + f t y) t` for `t > 0`. -/
theorem hasDerivAt_quasilinearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (quasilinearSol A f τ η)
      (A t (quasilinearSol A f τ η t) + f t (quasilinearSol A f τ η t)) t :=
  (hasDerivWithinAt_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτ ht.le η).hasDerivAt
    (Ici_mem_nhds ht)

/-- Global uniqueness on `[0, ∞)` for `quasilinearSol`: any solution `y` of `y' = A(t) y + f(t, y)`
on `[0, ∞)` satisfies `y t = y(t, τ, y τ)` for all `τ, t ≥ 0`. -/
theorem eq_quasilinearSol_of_isQuasilinearSolOn {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {y : ℝ → EuclideanSpace ℝ (Fin d)} (hy : IsQuasilinearSolOn A f (Ici 0) y)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    y t = quasilinearSol A f τ (y τ) t := by
  set b := max t τ
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_right t τ⟩
  have htb : t ∈ Icc 0 b := ⟨ht, le_max_left t τ⟩
  have hsol_y : IsQuasilinearSolOn A f (Icc 0 b) y := fun s hs ↦
    (hy s hs.1).mono Icc_subset_Ici_self
  have hsol_q : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ (y τ)) := fun s hs ↦
    (isQuasilinearSolOn_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτ (y τ) s hs.1).mono
      Icc_subset_Ici_self
  exact eqOn_of_isQuasilinearSolOn_Icc hA hf hτb (hv_loc b (hτ.trans (le_max_right t τ)))
    hsol_y hsol_q (by simp) htb

/-- Flow cocycle identity `y(t, s, y(s, τ, η)) = y(t, τ, η)` for `t, s, τ ≥ 0`. -/
theorem quasilinearSol_comp {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t s τ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    quasilinearSol A f s (quasilinearSol A f τ η s) t = quasilinearSol A f τ η t :=
  (eq_quasilinearSol_of_isQuasilinearSolOn hA hf hf_smooth hu_loc hv_loc
    (isQuasilinearSolOn_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτ η) hs ht).symm

/-- Grönwall Lipschitz estimate for two trajectories of `y' = A(t) y + f(t, y)` on `[0, ∞)`:
`‖y(t, τ, η₁) - y(t, τ, η₂)‖ ≤ ‖η₁ - η₂‖ * exp (∫ r in min t τ..max t τ, (‖A r‖ + v r))`. -/
theorem norm_quasilinearSol_sub_le {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (η₁ η₂ : EuclideanSpace ℝ (Fin d)) :
    ‖quasilinearSol A f τ η₁ t - quasilinearSol A f τ η₂ t‖ ≤
      ‖η₁ - η₂‖ * Real.exp (∫ r in min t τ..max t τ, (‖A r‖ + v r)) := by
  set b := max t τ
  have hb0 : 0 ≤ b := ht.trans (le_max_left t τ)
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_right t τ⟩
  have htb : t ∈ Icc 0 b := ⟨ht, le_max_left t τ⟩
  have hy₁ : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η₁) := fun s hs ↦
    (isQuasilinearSolOn_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτ η₁ s hs.1).mono
      Icc_subset_Ici_self
  have hy₂ : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η₂) := fun s hs ↦
    (isQuasilinearSolOn_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτ η₂ s hs.1).mono
      Icc_subset_Ici_self
  have hy₁_int := (isQuasilinearSolOn_iff_integral hA hf hτb).mp hy₁
  have hy₂_int := (isQuasilinearSolOn_iff_integral hA hf hτb).mp hy₂
  let w : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
  have hw_nn : ∀ r ∈ Icc 0 b, 0 ≤ w r := fun r hr ↦ add_nonneg (norm_nonneg _) (hf.nonneg_v hr.1)
  have hw_int : IntegrableOn w (Icc 0 b) :=
    (hA.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc b hb0)
  have hdiff_cont : ContinuousOn (fun s ↦ ‖quasilinearSol A f τ η₁ s - quasilinearSol A f τ η₂ s‖)
      (Icc 0 b) := (hy₁_int.1.sub hy₂_int.1).norm
  rcases le_total τ t with hτt | htτ
  · have hmin : min t τ = τ := min_eq_right hτt
    have hmax : max t τ = t := max_eq_left hτt
    have hexp_eq : (∫ r in min t τ..max t τ, (‖A r‖ + v r)) = ∫ r in τ..t, (‖A r‖ + v r) := by
      rw [hmin, hmax]
    rw [hexp_eq]
    refine le_mul_exp_of_le_add_integral_Icc_left (norm_nonneg _)
      (hdiff_cont.mono (Icc_subset_Icc hτ (le_max_left t τ)))
      (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ hw_nn r ⟨hτ.trans hr.1, hr.2.trans htb.2⟩)
      (hw_int.mono_set (Icc_subset_Icc hτ htb.2)) (fun s hs ↦ ?_) ⟨hτt, le_rfl⟩
    have hs' : s ∈ Icc 0 b := ⟨hτ.trans hs.1, hs.2.trans htb.2⟩
    have hi1 : IntervalIntegrable (fun r ↦ A r (quasilinearSol A f τ η₁ r) +
        f r (quasilinearSol A f τ η₁ r)) volume τ s := by
      have hc : ContinuousOn (fun r ↦ quasilinearField A f r (quasilinearSol A f τ η₁ r))
          (Icc 0 b) :=
        ((continuous_quasilinearField hA hf).continuousOn).comp
          (continuousOn_id.prodMk hy₁_int.1) (mapsTo_univ _ _)
      exact ((hc.mono (uIcc_subset_Icc hτb hs')).congr fun r hr ↦ by
        simp [quasilinearField, max_eq_left (uIcc_subset_Icc hτb hs' hr).1]).intervalIntegrable
    have hi2 : IntervalIntegrable (fun r ↦ A r (quasilinearSol A f τ η₂ r) +
        f r (quasilinearSol A f τ η₂ r)) volume τ s := by
      have hc : ContinuousOn (fun r ↦ quasilinearField A f r (quasilinearSol A f τ η₂ r))
          (Icc 0 b) :=
        ((continuous_quasilinearField hA hf).continuousOn).comp
          (continuousOn_id.prodMk hy₂_int.1) (mapsTo_univ _ _)
      exact ((hc.mono (uIcc_subset_Icc hτb hs')).congr fun r hr ↦ by
        simp [quasilinearField, max_eq_left (uIcc_subset_Icc hτb hs' hr).1]).intervalIntegrable
    have hsub : quasilinearSol A f τ η₁ s - quasilinearSol A f τ η₂ s = (η₁ - η₂) +
        ∫ r in τ..s, ((A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
          (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r))) := by
      rw [hy₁_int.2 s hs', hy₂_int.2 s hs', quasilinearSol_init, quasilinearSol_init,
        intervalIntegral.integral_sub hi1 hi2]
      abel
    have hnorm_int : ‖∫ r in τ..s, ((A r (quasilinearSol A f τ η₁ r) +
        f r (quasilinearSol A f τ η₁ r)) -
        (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r)))‖ ≤
        ∫ r in τ..s, w r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1
        (Eventually.of_forall fun r hr ↦ ?_) ?_
      · have hr0 : 0 ≤ r := hτ.trans hr.1.le
        calc ‖(A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
              (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r))‖
            = ‖A r (quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r) +
                (f r (quasilinearSol A f τ η₁ r) - f r (quasilinearSol A f τ η₂ r))‖ := by
                rw [map_sub]; abel_nf
          _ ≤ ‖A r (quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r)‖ +
                ‖f r (quasilinearSol A f τ η₁ r) - f r (quasilinearSol A f τ η₂ r)‖ :=
                norm_add_le _ _
          _ ≤ ‖A r‖ * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ +
                v r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ :=
                add_le_add ((A r).le_opNorm _) (hf.norm_sub_le hr0 _ _)
          _ = w r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ := (add_mul _ _ _).symm
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
        exact (hw_int.mono_set (Icc_subset_Icc hτ hs'.2)).mul_continuousOn
          (hdiff_cont.mono (Icc_subset_Icc hτ hs'.2)) isCompact_Icc
    rw [hsub]
    exact (norm_add_le _ _).trans (by linarith [hnorm_int])
  · have hmin : min t τ = t := min_eq_left htτ
    have hmax : max t τ = τ := max_eq_right htτ
    have hexp_eq : (∫ r in min t τ..max t τ, (‖A r‖ + v r)) = ∫ r in t..τ, (‖A r‖ + v r) := by
      rw [hmin, hmax]
    rw [hexp_eq]
    refine le_mul_exp_of_le_add_integral_Icc_right (norm_nonneg _)
      (hdiff_cont.mono (Icc_subset_Icc ht hτb.2))
      (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ hw_nn r ⟨ht.trans hr.1, hr.2.trans hτb.2⟩)
      (hw_int.mono_set (Icc_subset_Icc ht hτb.2)) (fun s hs ↦ ?_) ⟨le_rfl, htτ⟩
    have hs' : s ∈ Icc 0 b := ⟨ht.trans hs.1, hs.2.trans hτb.2⟩
    have hi1 : IntervalIntegrable (fun r ↦ A r (quasilinearSol A f τ η₁ r) +
        f r (quasilinearSol A f τ η₁ r)) volume s τ := by
      have hc : ContinuousOn (fun r ↦ quasilinearField A f r (quasilinearSol A f τ η₁ r))
          (Icc 0 b) :=
        ((continuous_quasilinearField hA hf).continuousOn).comp
          (continuousOn_id.prodMk hy₁_int.1) (mapsTo_univ _ _)
      exact ((hc.mono (uIcc_subset_Icc hs' hτb)).congr fun r hr ↦ by
        simp [quasilinearField, max_eq_left (uIcc_subset_Icc hs' hτb hr).1]).intervalIntegrable
    have hi2 : IntervalIntegrable (fun r ↦ A r (quasilinearSol A f τ η₂ r) +
        f r (quasilinearSol A f τ η₂ r)) volume s τ := by
      have hc : ContinuousOn (fun r ↦ quasilinearField A f r (quasilinearSol A f τ η₂ r))
          (Icc 0 b) :=
        ((continuous_quasilinearField hA hf).continuousOn).comp
          (continuousOn_id.prodMk hy₂_int.1) (mapsTo_univ _ _)
      exact ((hc.mono (uIcc_subset_Icc hs' hτb)).congr fun r hr ↦ by
        simp [quasilinearField, max_eq_left (uIcc_subset_Icc hs' hτb hr).1]).intervalIntegrable
    have hsub : quasilinearSol A f τ η₁ s - quasilinearSol A f τ η₂ s = (η₁ - η₂) -
        ∫ r in s..τ, ((A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
          (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r))) := by
      have h1 := hy₁_int.2 s hs'
      have h2 := hy₂_int.2 s hs'
      rw [quasilinearSol_init, intervalIntegral.integral_symm s τ] at h1 h2
      rw [h1, h2, intervalIntegral.integral_sub hi1 hi2]
      abel
    have hnorm_int : ‖∫ r in s..τ, ((A r (quasilinearSol A f τ η₁ r) +
        f r (quasilinearSol A f τ η₁ r)) -
        (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r)))‖ ≤
        ∫ r in s..τ, w r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs.2
        (Eventually.of_forall fun r hr ↦ ?_) ?_
      · have hr0 : 0 ≤ r := hs'.1.trans hr.1.le
        calc ‖(A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
              (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r))‖
            = ‖A r (quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r) +
                (f r (quasilinearSol A f τ η₁ r) - f r (quasilinearSol A f τ η₂ r))‖ := by
                rw [map_sub]; abel_nf
          _ ≤ ‖A r (quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r)‖ +
                ‖f r (quasilinearSol A f τ η₁ r) - f r (quasilinearSol A f τ η₂ r)‖ :=
                norm_add_le _ _
          _ ≤ ‖A r‖ * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ +
                v r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ :=
                add_le_add ((A r).le_opNorm _) (hf.norm_sub_le hr0 _ _)
          _ = w r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ := (add_mul _ _ _).symm
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.2]
        exact (hw_int.mono_set (Icc_subset_Icc hs'.1 hτb.2)).mul_continuousOn
          (hdiff_cont.mono (Icc_subset_Icc hs'.1 hτb.2)) isCompact_Icc
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith [hnorm_int])

private lemma truncatedQuasilinearField_nonautFlow_eq_quasilinearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) (η₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (R : ℝ) (hR : 0 < R) (KL : ℝ),
      (∀ t ∈ Icc 0 b, ∀ y₁ y₂,
        ‖truncatedQuasilinearField A f R hR t y₁ - truncatedQuasilinearField A f R hR t y₂‖ ≤
          KL * ‖y₁ - y₂‖) ∧
      (∀ η ∈ Metric.ball η₀ 1, ∀ t ∈ Icc 0 b,
        ‖ODE.nonautFlow (truncatedQuasilinearField A f R hR) 0 b τ η t‖ < R ∧
        ODE.nonautFlow (truncatedQuasilinearField A f R hR) 0 b τ η t =
          quasilinearSol A f τ η t) := by
  have hab : (0 : ℝ) ≤ b := hτ.1.trans hτ.2
  obtain ⟨KA, hKA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono Icc_subset_Ici_self)
  set MA := max KA 0
  set U := ∫ s in Icc 0 b, u s
  have hU_nn : 0 ≤ U := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hf.nonneg_u hs.1
  set R₀ := ‖η₀‖ + 1
  set R := (R₀ + U + 1) * Real.exp (MA * b) + 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨KL, hKL⟩ := lip_truncatedQuasilinearField_Icc hA hf_smooth hab R hR_pos
  have hcont_trunc : ContinuousOn (uncurry (truncatedQuasilinearField A f R hR_pos))
      (Icc 0 b ×ˢ univ) := by
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR_pos, by linarith⟩
    exact (χ.continuous.comp continuous_snd).continuousOn.smul
      (continuous_quasilinearField hA hf).continuousOn
  refine ⟨R, hR_pos, KL, hKL, fun η hη t ht ↦ ?_⟩
  have hη_norm : ‖η‖ ≤ R₀ := by
    have hd : ‖η - η₀‖ < 1 := by simpa [dist_eq_norm] using hη
    linarith [norm_sub_norm_le η η₀]
  have hR_le : (R₀ + (∫ s in Icc 0 b, u s) + 1) * Real.exp (max KA 0 * b) + 1 ≤ R :=
    by linarith [show R = (R₀ + U + 1) * Real.exp (MA * b) + 2 by rfl]
  have hγ_lt := truncatedQuasilinearField_nonautFlow_norm_lt hA hf hτ (hu_loc b hab) hKA
    (by positivity) hη_norm hR_pos hR_le hKL
  have hsol_trunc : IsQuasilinearSolOn A f (Icc 0 b)
      (ODE.nonautFlow (truncatedQuasilinearField A f R hR_pos) 0 b τ η) := fun s hs ↦ by
    have hd := ODE.hasDerivWithinAt_nonautFlow hτ hcont_trunc hKL η hs
    rwa [truncatedQuasilinearField_eq_of_mem_closedBall A f hR_pos hs.1 (hγ_lt s hs).le] at hd
  have hsol_full : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η) :=
    isQuasilinearSolOn_quasilinearSol_Icc hA hf hf_smooth hu_loc hv_loc hτ η
  have hinit_eq : ODE.nonautFlow (truncatedQuasilinearField A f R hR_pos) 0 b τ η τ =
      quasilinearSol A f τ η τ := by
    rw [ODE.nonautFlow_init _ hτ η, quasilinearSol_init]
  exact ⟨hγ_lt t ht, eqOn_of_isQuasilinearSolOn_Icc hA hf hτ (hv_loc b hab) hsol_trunc
    hsol_full hinit_eq ht⟩

/-- Smooth `C^r` dependence of `η ↦ y(t, τ, η)` on initial condition `η ∈ ℝ^d` under `(c4)`. -/
theorem contDiff_quasilinearSol_state {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {r : ℕ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f r)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    ContDiff ℝ r (fun η ↦ quasilinearSol A f τ η t) := by
  rw [contDiff_iff_contDiffAt]
  intro η₀
  set b := max t τ
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_right t τ⟩
  have htb : t ∈ Icc 0 b := ⟨ht, le_max_left t τ⟩
  have hf1 : HasSpatialSmoothness f 1 := hf_smooth.of_le le_rfl hf_smooth.one_le
  obtain ⟨R, hR, KL, hKL, heq_flow⟩ :=
    truncatedQuasilinearField_nonautFlow_eq_quasilinearSol hA hf hf1 hu_loc hv_loc hτb η₀
  have hF_smooth : ∀ s ∈ Icc 0 b,
      ContDiff ℝ r (truncatedQuasilinearField A f R hR s) :=
    fun s hs ↦ contDiff_truncatedQuasilinearField hf_smooth R hR hs.1
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ r →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (truncatedQuasilinearField A f R hR p.1) p.2) (Icc 0 b ×ˢ univ) :=
    fun k hk ↦ (continuousOn_iteratedFDeriv_truncatedQuasilinearField hA hf_smooth R hR
      (by exact_mod_cast hk)).mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  have hr_pos : 1 ≤ r := hf_smooth.one_le
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr_pos).symm⟩
  have hflow_cd : ContDiff ℝ r
      (fun η ↦ ODE.nonautFlow (truncatedQuasilinearField A f R hR) 0 b τ η t) := by
    rw [hr', Nat.cast_add, Nat.cast_one]
    exact ODE.contDiff_nonautFlow (n := (r' : ℕ∞)) hτb htb
      (by simpa [hr'] using hF_smooth) (by simpa [hr'] using hF_iter) hKL
  refine hflow_cd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds η₀ zero_lt_one] with η hη
  exact (heq_flow η hη t htb).2.symm

/-- Grönwall bound on the spatial Fréchet derivative of `quasilinearSol`:
`‖fderiv ℝ (fun ζ ↦ y(t, τ, ζ)) η‖ ≤ exp (∫ r in min t τ..max t τ, (‖A r‖ + v r))`. -/
theorem norm_fderiv_quasilinearSol_le {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (η : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η‖ ≤
      Real.exp (∫ r in min t τ..max t τ, (‖A r‖ + v r)) := by
  set C := Real.exp (∫ r in min t τ..max t τ, (‖A r‖ + v r))
  have hlip : LipschitzWith C.toNNReal (fun ζ ↦ quasilinearSol A f τ ζ t) :=
    LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ ↦ by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm, dist_eq_norm, dist_eq_norm]
      exact norm_quasilinearSol_sub_le hA hf hf_smooth hu_loc hv_loc hτ ht ζ₁ ζ₂
  have hnd := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := η) hlip
  rwa [Real.coe_toNNReal _ (Real.exp_pos _).le] at hnd

end QuasilinearFlow

end Papers.arxiv_2107_06745
