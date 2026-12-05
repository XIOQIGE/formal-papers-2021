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

public import Papers.arxiv_2107_06745.QuasilinearFlow

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# First- and Second-Order Variational Equations for Quasilinear Nonautonomous Flows

This module derives the first- and second-order variational differential equations satisfied by the
spatial derivatives `∂_η y(t, τ, η)` and `∂²_η y(t, τ, η)` of the quasilinear solution flow
`quasilinearSol A f τ η` under standing condition `(c4)` of order `r = 2`.

## Main declarations

- `Papers.«arxiv-2107.06745».hasDerivAt_fderiv_quasilinearSol`:
  first-order variational equation
  `d/dt [∂_η y(t, τ, η)] = (A(t) + ∂_y f(t, y(t, τ, η))) ∘ ∂_η y(t, τ, η)` for `t > 0`.
- `Papers.«arxiv-2107.06745».hasDerivAt_iteratedFDeriv_two_quasilinearSol`:
  second-order variational equation
  `d/dt [∂²_η y(t, τ, η)] = (A(t) + ∂_y f(t, y(t, τ, η))) ∘ ∂²_η y(t, τ, η) +`
  `∂²_y f(t, y(t, τ, η))(∂_η y(t, τ, η), ∂_η y(t, τ, η))` for `t > 0`.

## Source correspondence

Corresponds to the variational ODEs used in Sections 4–5 of
`main.tex` (`arXiv:2107.06745v1`, lines 682–752).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

section QuasilinearVariational

private lemma continuousOn_iteratedFDeriv_clm_var {d : ℕ}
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

private lemma continuousOn_iteratedFDeriv_bilinear_var {E H F G : Type}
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

private noncomputable def truncFieldVar {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  χ y • (A (max t 0) y + f (max t 0) y)

private lemma truncFieldVar_eq_of_mem {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ R) :
    truncFieldVar A f R hR t y = A t y + f t y := by
  dsimp only [truncFieldVar]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) χ.rIn := by
    simpa [χ, Metric.mem_closedBall, dist_zero_right] using hy
  rw [χ.one_of_mem_closedBall hmem, one_smul, max_eq_left ht]

private lemma truncFieldVar_eq_zero {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (t : ℝ) {y : EuclideanSpace ℝ (Fin d)} (hy : R + 1 ≤ ‖y‖) :
    truncFieldVar A f R hR t y = 0 := by
  dsimp only [truncFieldVar]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  have hdist : χ.rOut ≤ dist y 0 := by simpa [χ, dist_zero_right] using hy
  rw [χ.zero_of_le_dist hdist, zero_smul]

private lemma contDiff_truncFieldVar {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : ℕ} (hf_smooth : HasSpatialSmoothness f r)
    (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ r (truncFieldVar A f R hR t) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR, by linarith⟩
  have hχ : ContDiff ℝ r (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (χ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hcd : ContDiff ℝ r (fun y ↦ χ y • (A t y + f t y)) :=
    hχ.smul ((A t).contDiff.add (hf_smooth.contDiff ht))
  have heq : truncFieldVar A f R hR t = fun y ↦ χ y • (A t y + f t y) := by
    ext y
    dsimp only [truncFieldVar]
    rw [max_eq_left ht]
  rwa [heq]

private lemma continuousOn_iteratedFDeriv_truncFieldVar {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : ℕ} (hA : ContinuousOn A (Ici 0)) (hf_smooth : HasSpatialSmoothness f r)
    (R : ℝ) (hR : 0 < R) {k : ℕ} (hk : k ≤ r) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (truncFieldVar A f R hR p.1) p.2)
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
      (continuousOn_iteratedFDeriv_clm_var hA j).add
        (hf_smooth.continuousOn_iteratedFDeriv hj)
    refine hsum.congr fun p hp ↦ ?_
    have h1 := iteratedFDeriv_add (i := j) ((A p.1).contDiff.of_le (by exact_mod_cast le_top))
      ((hf_smooth.contDiff hp.1).of_le (by exact_mod_cast hj))
    exact congrFun h1 p.2
  have hbil := continuousOn_iteratedFDeriv_bilinear_var
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    hχ hq_smooth hq_iter k hk
  refine hbil.congr fun p hp ↦ ?_
  have heq_y : truncFieldVar A f R hR p.1 =
      fun y ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (χ y) (A p.1 y + f p.1 y) := by
    ext y
    simp only [truncFieldVar, max_eq_left hp.1, ContinuousLinearMap.lsmul_apply]
    rfl
  dsimp only
  rw [heq_y]

private lemma lip_truncFieldVar_Icc {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0)) (hf_smooth : HasSpatialSmoothness f 1)
    {b : ℝ} (_hb : 0 ≤ b) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 b, ∀ y₁ y₂,
      ‖truncFieldVar A f R hR t y₁ - truncFieldVar A f R hR t y₂‖ ≤ K * ‖y₁ - y₂‖ := by
  have h1 := continuousOn_iteratedFDeriv_truncFieldVar hA hf_smooth R hR le_rfl
  have hfd : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (truncFieldVar A f R hR p.1) p.2)
      (Icc 0 b ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2)) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (truncFieldVar A f R hR p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))) ∘
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            iteratedFDeriv ℝ 1 (truncFieldVar A f R hR p.1) p.2) := by
      ext p w; simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact ((continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn h1).mono
      (prod_mono Icc_subset_Ici_self (subset_univ _))
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall 0 (R + 2))).exists_bound_of_continuousOn hfd
  refine ⟨max M 0, fun t ht y₁ y₂ ↦ ?_⟩
  have hdiff : Differentiable ℝ (truncFieldVar A f R hR t) :=
    (contDiff_truncFieldVar hf_smooth R hR ht.1).differentiable one_ne_zero
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ ?_) (mem_univ y₂) (mem_univ y₁)
  by_cases hz : ‖z‖ ≤ R + 2
  · have hmem : (t, z) ∈ Icc 0 b ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2) :=
      ⟨ht, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
    exact (hM (t, z) hmem).trans (le_max_left _ _)
  · have hz_lt : R + 2 < ‖z‖ := lt_of_not_ge hz
    have hev : truncFieldVar A f R hR t =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [Metric.ball_mem_nhds z (by linarith : (0 : ℝ) < 1)] with w hw
      have hw_norm : R + 1 ≤ ‖w‖ := by
        have hd : ‖z - w‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hw
        linarith [norm_sub_norm_le z w]
      exact truncFieldVar_eq_zero A f hR t hw_norm
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp

private lemma truncFieldVar_nonautFlow_eq_quasilinearSol {d : ℕ}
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
        ‖truncFieldVar A f R hR t y₁ - truncFieldVar A f R hR t y₂‖ ≤ KL * ‖y₁ - y₂‖) ∧
      (∀ η ∈ Metric.ball η₀ 1, ∀ t ∈ Icc 0 b,
        ‖ODE.nonautFlow (truncFieldVar A f R hR) 0 b τ η t‖ < R ∧
        ODE.nonautFlow (truncFieldVar A f R hR) 0 b τ η t = quasilinearSol A f τ η t) := by
  have hab : (0 : ℝ) ≤ b := hτ.1.trans hτ.2
  obtain ⟨KA, hKA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono Icc_subset_Ici_self)
  set MA := max KA 0
  set U := ∫ s in Icc 0 b, u s
  have hU_nn : 0 ≤ U := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hf.nonneg_u hs.1
  set R₀ := ‖η₀‖ + 1
  set R := (R₀ + U + 1) * Real.exp (MA * b) + 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨KL, hKL⟩ := lip_truncFieldVar_Icc hA hf_smooth hab R hR_pos
  have hcont_trunc : ContinuousOn (uncurry (truncFieldVar A f R hR_pos)) (Icc 0 b ×ˢ univ) := by
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR_pos, by linarith⟩
    have hA_ext : Continuous fun t : ℝ ↦ A (max t 0) :=
      hA.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
    have hf_ext : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f (max p.1 0) p.2 :=
      hf.continuousOn.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
        fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
    exact (χ.continuous.comp continuous_snd).continuousOn.smul
      (((hA_ext.comp continuous_fst).clm_apply continuous_snd).add hf_ext).continuousOn
  refine ⟨R, hR_pos, KL, hKL, fun η hη t ht ↦ ?_⟩
  have hη_norm : ‖η‖ ≤ R₀ := by
    have hd : ‖η - η₀‖ < 1 := by simpa [dist_eq_norm] using hη
    linarith [norm_sub_norm_le η η₀]
  let γ := ODE.nonautFlow (truncFieldVar A f R hR_pos) 0 b τ η
  have hγ_cont : ContinuousOn γ (Icc 0 b) := ODE.continuousOn_nonautFlow hτ hcont_trunc hKL η
  have hγ_int : ∀ s ∈ Icc 0 b, γ s = η + ∫ r in τ..s, truncFieldVar A f R hR_pos r (γ r) :=
    fun s hs ↦ ODE.nonautFlow_eq_integral hτ hcont_trunc hKL η hs
  have hle_pt : ∀ s₁ s₂, s₁ ∈ Icc 0 b → s₂ ∈ Icc 0 b → s₁ ≤ s₂ →
      ∀ r ∈ Ioc s₁ s₂, ‖truncFieldVar A f R hR_pos r (γ r)‖ ≤ MA * ‖γ r‖ + u r :=
    fun s₁ s₂ hs₁ hs₂ _ r hr ↦ by
      have hr0 : 0 ≤ r := hs₁.1.trans hr.1.le
      have hr_mem : r ∈ Icc 0 b := ⟨hr0, hr.2.trans hs₂.2⟩
      let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR_pos, by linarith⟩
      have hχ1 : ‖χ (γ r)‖ ≤ 1 := by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
      calc ‖truncFieldVar A f R hR_pos r (γ r)‖
          = ‖χ (γ r)‖ * ‖A (max r 0) (γ r) + f (max r 0) (γ r)‖ := norm_smul _ _
        _ ≤ 1 * ‖A r (γ r) + f r (γ r)‖ := by gcongr; rw [max_eq_left hr0]
        _ ≤ ‖A r (γ r)‖ + ‖f r (γ r)‖ := by rw [one_mul]; exact norm_add_le _ _
        _ ≤ ‖A r‖ * ‖γ r‖ + u r := add_le_add ((A r).le_opNorm _) (hf.norm_le hr0 _)
        _ ≤ MA * ‖γ r‖ + u r := by gcongr; exact (hKA r hr_mem).trans (le_max_left _ _)
  have hγ_lt : ∀ s ∈ Icc 0 b, ‖γ s‖ < R := fun s hs ↦ by
    rcases le_total τ s with hτs | hsτ
    · have hstep := le_mul_exp_of_le_add_integral_Icc_left (y := fun r ↦ ‖γ r‖)
        (w := fun _ ↦ MA) (a := τ) (b := s) (C := R₀ + U) (by positivity)
        (hγ_cont.norm.mono (Icc_subset_Icc hτ.1 hs.2)) (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ le_max_right _ _) (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (fun q hq ↦ by
          have hq' : q ∈ Icc 0 b := ⟨hτ.1.trans hq.1, hq.2.trans hs.2⟩
          have h_int_MA : IntervalIntegrable (fun r ↦ MA * ‖γ r‖) volume τ q :=
            (continuousOn_const.mul (hγ_cont.norm.mono (uIcc_subset_Icc hτ hq'))).intervalIntegrable
          have h_int_u : IntervalIntegrable u volume τ q := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hq.1]
            exact (hu_loc b hab).mono_set (Icc_subset_Icc hτ.1 hq'.2)
          have h_norm_int := intervalIntegral.norm_integral_le_of_norm_le hq.1
            (Eventually.of_forall (hle_pt τ q hτ hq' hq.1)) (h_int_MA.add h_int_u)
          rw [intervalIntegral.integral_add h_int_MA h_int_u] at h_norm_int
          have h_u_le : ∫ r in τ..q, u r ≤ U := by
            rw [intervalIntegral.integral_of_le hq.1]
            exact setIntegral_mono_set (hu_loc b hab)
              (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ hf.nonneg_u hr.1)
              (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc hτ.1 hq'.2 (Ioc_subset_Icc_self hr))
          rw [hγ_int q hq']
          calc ‖η + ∫ r in τ..q, truncFieldVar A f R hR_pos r (γ r)‖
              ≤ ‖η‖ + ‖∫ r in τ..q, truncFieldVar A f R hR_pos r (γ r)‖ := norm_add_le _ _
            _ ≤ R₀ + ((∫ r in τ..q, MA * ‖γ r‖) + ∫ r in τ..q, u r) := add_le_add hη_norm h_norm_int
            _ ≤ (R₀ + U) + ∫ r in τ..q, MA * ‖γ r‖ := by linarith) ⟨hτs, le_rfl⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
      have hMA_nn : 0 ≤ MA := le_max_right _ _
      have h_exp : (s - τ) * MA ≤ MA * b := by
        rw [mul_comm MA b]
        exact mul_le_mul_of_nonneg_right (by linarith [hτ.1, hs.2]) hMA_nn
      calc ‖γ s‖ ≤ (R₀ + U) * Real.exp ((s - τ) * MA) := hstep
        _ ≤ (R₀ + U) * Real.exp (MA * b) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp) (by positivity)
        _ ≤ (R₀ + U + 1) * Real.exp (MA * b) := by nlinarith [Real.exp_pos (MA * b)]
        _ < R := by linarith [show R = (R₀ + U + 1) * Real.exp (MA * b) + 2 by rfl]
    · have hstep := le_mul_exp_of_le_add_integral_Icc_right (y := fun r ↦ ‖γ r‖)
        (w := fun _ ↦ MA) (a := s) (b := τ) (C := R₀ + U) (by positivity)
        (hγ_cont.norm.mono (Icc_subset_Icc hs.1 hτ.2)) (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ le_max_right _ _) (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (fun q hq ↦ by
          have hq' : q ∈ Icc 0 b := ⟨hs.1.trans hq.1, hq.2.trans hτ.2⟩
          have h_int_MA : IntervalIntegrable (fun r ↦ MA * ‖γ r‖) volume q τ :=
            (continuousOn_const.mul (hγ_cont.norm.mono (uIcc_subset_Icc hq' hτ))).intervalIntegrable
          have h_int_u : IntervalIntegrable u volume q τ := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hq.2]
            exact (hu_loc b hab).mono_set (Icc_subset_Icc hq'.1 hτ.2)
          have h_norm_int := intervalIntegral.norm_integral_le_of_norm_le hq.2
            (Eventually.of_forall (hle_pt q τ hq' hτ hq.2)) (h_int_MA.add h_int_u)
          rw [intervalIntegral.integral_add h_int_MA h_int_u] at h_norm_int
          have h_u_le : ∫ r in q..τ, u r ≤ U := by
            rw [intervalIntegral.integral_of_le hq.2]
            exact setIntegral_mono_set (hu_loc b hab)
              (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ hf.nonneg_u hr.1)
              (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc hq'.1 hτ.2 (Ioc_subset_Icc_self hr))
          have hsub : γ q = η - ∫ r in q..τ, truncFieldVar A f R hR_pos r (γ r) := by
            rw [hγ_int q hq', intervalIntegral.integral_symm q τ]; abel
          rw [hsub]
          calc ‖η - ∫ r in q..τ, truncFieldVar A f R hR_pos r (γ r)‖
              ≤ ‖η‖ + ‖∫ r in q..τ, truncFieldVar A f R hR_pos r (γ r)‖ := norm_sub_le _ _
            _ ≤ R₀ + ((∫ r in q..τ, MA * ‖γ r‖) + ∫ r in q..τ, u r) := add_le_add hη_norm h_norm_int
            _ ≤ (R₀ + U) + ∫ r in q..τ, MA * ‖γ r‖ := by linarith) ⟨le_rfl, hsτ⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
      have hMA_nn : 0 ≤ MA := le_max_right _ _
      have h_exp : (τ - s) * MA ≤ MA * b := by
        rw [mul_comm MA b]
        exact mul_le_mul_of_nonneg_right (by linarith [hs.1, hτ.2]) hMA_nn
      calc ‖γ s‖ ≤ (R₀ + U) * Real.exp ((τ - s) * MA) := hstep
        _ ≤ (R₀ + U) * Real.exp (MA * b) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp) (by positivity)
        _ ≤ (R₀ + U + 1) * Real.exp (MA * b) := by nlinarith [Real.exp_pos (MA * b)]
        _ < R := by linarith [show R = (R₀ + U + 1) * Real.exp (MA * b) + 2 by rfl]
  have hsol_trunc : IsQuasilinearSolOn A f (Icc 0 b) γ := fun s hs ↦ by
    have hd := ODE.hasDerivWithinAt_nonautFlow hτ hcont_trunc hKL η hs
    rwa [truncFieldVar_eq_of_mem A f hR_pos hs.1 (hγ_lt s hs).le] at hd
  have hsol_full : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η) := fun s hs ↦
    (isQuasilinearSolOn_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτ.1 η s hs.1).mono
      Icc_subset_Ici_self
  have hinit_eq : γ τ = quasilinearSol A f τ η τ := by
    dsimp only [γ]
    rw [ODE.nonautFlow_init _ hτ η, quasilinearSol_init]
  exact ⟨hγ_lt t ht, eqOn_of_isQuasilinearSolOn_Icc hA hf hτ (hv_loc b hab) hsol_trunc
    hsol_full hinit_eq ht⟩

private noncomputable def nemytskiiVar {K E F : Type} [TopologicalSpace K]
    [TopologicalSpace E] [TopologicalSpace F]
    (G : K → E → F) (hG : Continuous (uncurry G)) (γ : C(K, E)) : C(K, F) :=
  ⟨fun t ↦ G t (γ t), hG.comp (continuous_id.prodMk γ.continuous)⟩

private lemma continuous_nemytskiiVar {K E F : Type} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (G : K → E → F) (hG : Continuous (uncurry G)) :
    Continuous (nemytskiiVar G hG) := by
  rw [continuous_iff_continuousAt]
  intro γ
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt (uncurry G)
      (fun _ _ ↦ hG.continuousAt) (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [ball_mem_nhds γ hδ] with h hh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun t ↦ ?_) (half_lt_self hε)
  have hpair : dist (t, γ t) (t, h t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hlt : dist (G t (γ t)) (G t (h t)) < ε / 2 := hd hpair (mem_range_self t)
  rw [dist_comm, dist_eq_norm] at hlt
  exact hlt.le

private lemma hasFDerivAt_nemytskiiVar {K E F : Type} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : K → E → F) (hG_cont : Continuous (uncurry G))
    (hG_diff : ∀ t, Differentiable ℝ (G t))
    (hG_fderiv : Continuous (fun p : K × E ↦ fderiv ℝ (G p.1) p.2)) (γ : C(K, E)) :
    HasFDerivAt (nemytskiiVar G hG_cont)
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (G t) (γ t),
          hG_fderiv.comp (continuous_id.prodMk γ.continuous)⟩) γ := by
  let Df : K × E → E →L[ℝ] F := fun p ↦ fderiv ℝ (G p.1) p.2
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt Df
      (fun _ _ ↦ hG_fderiv.continuousAt) (Metric.dist_mem_uniformity hc)
  filter_upwards [ball_mem_nhds γ hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : dist (h t) (γ t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hbound : ∀ z ∈ segment ℝ (γ t) (h t), ‖fderiv ℝ (G t) z - fderiv ℝ (G t) (γ t)‖ ≤ c := by
    intro z hz
    have hseg : dist z (γ t) < δ := by
      simpa only [dist_eq_norm] using (norm_sub_le_of_mem_segment hz).trans_lt
        (by simpa only [dist_eq_norm] using hpoint)
    have hpair : dist (t, γ t) (t, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hseg
    have hlt : dist (Df (t, γ t)) (Df (t, z)) < c := hd hpair (mem_range_self t)
    rw [dist_comm, dist_eq_norm] at hlt
    exact hlt.le
  simp only [ContinuousMap.sub_apply, nemytskiiVar, ContinuousMap.coe_mk,
    ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (γ t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ (hG_diff t z)) hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - γ) t) hc.le)

private lemma contDiff_nemytskiiVar {K E F : Type} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (G : K → E → F) (hG_cont : Continuous (uncurry G))
    (hG_smooth : ∀ t, ContDiff ℝ m (G t))
    (hG_iter : ∀ k ≤ m, Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (G p.1) p.2)) :
    ContDiff ℝ m (nemytskiiVar G hG_cont) := by
  induction m generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_nemytskiiVar G hG_cont)
  | succ m ih =>
    have hG_fderiv_cont : Continuous (fun p : K × E ↦ fderiv ℝ (G p.1) p.2) := by
      have hfun : (fun p : K × E ↦ fderiv ℝ (G p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ E F) ∘
            (fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) := by
        ext p v; simp [continuousMultilinearCurryFin1_apply]
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp
        (hG_iter 1 (Nat.succ_le_succ (Nat.zero_le m)))
    have hG'_iter : ∀ k ≤ m,
        Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) := by
      intro k hk
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ k E F) ∘
            (fun p : K × E ↦ iteratedFDeriv ℝ (k + 1) (G p.1) p.2) := by
        ext p; simp [iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp
        (hG_iter (k + 1) (Nat.succ_le_succ hk))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun γ ↦ ContinuousMap.applyContinuousLinearMap
        (nemytskiiVar (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont γ),
      (ContinuousLinearMap.contDiff _).comp (ih (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont
        (fun t ↦ (hG_smooth t).fderiv_right (m := m) (by exact_mod_cast le_rfl)) hG'_iter),
      fun γ ↦ hasFDerivAt_nemytskiiVar G hG_cont
        (fun t ↦ (hG_smooth t).differentiable (by simp)) hG_fderiv_cont γ⟩

/-- Every `M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) C(Icc a b, E)` gives a continuous
path `Icc a b → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) E` when `E` is finite-dimensional,
because the closed unit ball of `Fin m → E` is compact and `‖M v s - M v t‖` is uniformly small
for `s` near `t`. -/
private lemma continuous_eval_compContinuousMultilinearMap {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a b : ℝ} (m : ℕ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) C(Icc a b, E)) :
    Continuous fun s : Icc a b ↦
      (ContinuousMap.evalCLM (R := ℝ) s).compContinuousMultilinearMap M := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : Set (Fin m → E) := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  let φ : (Icc a b × (Fin m → E)) → ℝ := fun p ↦ ‖M p.2 p.1 - M p.2 s₀‖
  have hφ_cont : Continuous φ := by
    have hev : Continuous fun q : C(Icc a b, E) × Icc a b ↦ q.1 q.2 := continuous_eval
    have hM_ev : Continuous fun p : Icc a b × (Fin m → E) ↦ M p.2 p.1 :=
      hev.comp ((M.cont.comp continuous_snd).prodMk continuous_fst)
    have hM_s₀ : Continuous fun p : Icc a b × (Fin m → E) ↦ M p.2 s₀ :=
      ((ContinuousMap.evalCLM (R := ℝ) s₀).continuous.comp M.cont).comp continuous_snd
    exact (hM_ev.sub hM_s₀).norm
  have hK_nhds : ∀ v ∈ K, ∃ δ > 0, ∃ U ∈ 𝓝 v,
      ∀ s ∈ Metric.ball s₀ δ, ∀ w ∈ U, φ (s, w) < ε / 2 := fun v _ ↦ by
    have h0 : φ (s₀, v) = 0 := by simp [φ]
    have hlt : φ (s₀, v) < ε / 2 := by rw [h0]; positivity
    have hmem : (s₀, v) ∈ φ ⁻¹' Iio (ε / 2) := hlt
    have hopen : IsOpen (φ ⁻¹' Iio (ε / 2)) := isOpen_Iio.preimage hφ_cont
    obtain ⟨U₁, U₂, hU₁, hU₂, hs₀U₁, hvU₂, hsub⟩ :=
      isOpen_prod_iff.mp hopen s₀ v hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₁ s₀ hs₀U₁
    exact ⟨δ, hδ, U₂, hU₂.mem_nhds hvU₂, fun s hs w hw ↦ hsub (mk_mem_prod (hball hs) hw)⟩
  choose δ hδ U hU hprop using hK_nhds
  obtain ⟨t_fin, ht_sub⟩ := hK.elim_nhds_subcover' U fun v hv ↦ hU v hv
  let δ₀ : ℝ := t_fin.attach.inf' (by
    by_cases hne : t_fin.Nonempty
    · exact hne.attach
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0mem : (0 : Fin m → E) ∈ K := by simp [K]
      have hcov := ht_sub h0mem
      simp [hne] at hcov) fun v ↦ δ v.1.1 v.1.2
  have hδ₀ : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro v _
    exact hδ v.1.1 v.1.2
  refine ⟨δ₀, hδ₀, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt
    (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_)
    (half_lt_self hε)
  by_cases hv0 : ∀ i, v i ≠ 0
  · have hnorm_pos : 0 < ∏ i : Fin m, ‖v i‖ := Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hv0 i)
    let w : Fin m → E := fun i ↦ (‖v i‖⁻¹ : ℝ) • v i
    have hwK : w ∈ K := by
      simp only [K, Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
      exact_mod_cast Finset.sup_le fun i _ ↦ by
        simp [w, nnNorm_smul, inv_mul_cancel₀ (nnNorm_ne_zero_iff.mpr (hv0 i))]
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.mp (ht_sub hwK)
    have hs_ball : s ∈ Metric.ball s₀ (δ u.1 u.2) :=
      lt_of_lt_of_le hs (Finset.inf'_le (fun v : {x // x ∈ t_fin} ↦ δ v.1.1 v.1.2)
        (Finset.mem_attach t_fin ⟨u, hu⟩))
    have hφ_lt := hprop u.1 u.2 s hs_ball w hwu
    have hscale : M v s - M v s₀ = (∏ i : Fin m, ‖v i‖) • (M w s - M w s₀) := by
      have hMv : M v = (∏ i : Fin m, ‖v i‖) • M w := by
        have hv_eq : v = fun i ↦ ‖v i‖ • w i := by
          ext i; simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv0 i))]
        calc M v = M (fun i ↦ ‖v i‖ • w i) := by rw [← hv_eq]
          _ = (∏ i : Fin m, ‖v i‖) • M w := M.map_smul_univ (fun i ↦ ‖v i‖) w
      rw [hMv]
      simp [smul_sub]
    change ‖M v s - M v s₀‖ ≤ (ε / 2) * ∏ i : Fin m, ‖v i‖
    rw [hscale, norm_smul, Real.norm_of_nonneg hnorm_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hφ_lt.le hnorm_pos.le
  · push Not at hv0
    obtain ⟨i, hi⟩ := hv0
    have hprod0 : (∏ j : Fin m, ‖v j‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hM0 : M v = 0 := M.map_coord_zero i hi
    change ‖M v s - M v s₀‖ ≤ (ε / 2) * ∏ j : Fin m, ‖v j‖
    rw [hM0, hprod0]
    simp

private lemma hasDerivAt_iteratedFDeriv_nonautFlow {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {m : ℕ} (hm1 : 1 ≤ m)
    (hF_smooth : ∀ s ∈ Icc a b, ContDiff ℝ m (F s))
    (hF_iter : ∀ k ≤ m,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖F s x - F s y‖ ≤ K * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : E) :
    HasDerivAt (fun s ↦ iteratedFDeriv ℝ m (fun y ↦ ODE.nonautFlow F a b t₀ y s) x)
      (iteratedFDeriv ℝ m (fun y ↦ F t (ODE.nonautFlow F a b t₀ y t)) x) t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) := by
    have hfun : uncurry F = (continuousMultilinearCurryFin0 ℝ E E) ∘
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) := by
      ext p; simp [uncurry, continuousMultilinearCurryFin0_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E E).continuous.comp_continuousOn
      (hF_iter 0 (Nat.zero_le m))
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
  have hpath : ContDiff ℝ m (fun y : E ↦
      (⟨fun s : Icc a b ↦ ODE.nonautFlow F a b t₀ y s,
        (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip y).comp_continuous
          continuous_subtype_val fun s ↦ s.2⟩ : C(Icc a b, E))) := by
    rw [hm', Nat.cast_add, Nat.cast_one]
    exact ODE.contDiff_nonautFlow_path (n := (m' : ℕ∞)) ht₀ hF_cont
      (fun s hs ↦ by simpa [hm'] using hF_smooth s hs)
      (fun k hk ↦ hF_iter k (by
        have hk' : k ≤ m' + 1 := by exact_mod_cast hk
        omega))
      hF_lip
  let Φ : E → C(Icc a b, E) := fun y ↦
    ⟨fun s : Icc a b ↦ ODE.nonautFlow F a b t₀ y s,
      (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip y).comp_continuous continuous_subtype_val
        fun s ↦ s.2⟩
  let G : Icc a b → E → E := fun s y ↦ F s y
  have hG_cont : Continuous (uncurry G) :=
    hF_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ _⟩
  have hN : ContDiff ℝ m (nemytskiiVar G hG_cont) :=
    contDiff_nemytskiiVar m G hG_cont (fun s ↦ hF_smooth s s.2)
      (fun r hr ↦ (hF_iter r hr).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.2, mem_univ _⟩)
  let Ψ : E → C(Icc a b, E) := fun y ↦ nemytskiiVar G hG_cont (Φ y)
  have hNΦ : ContDiff ℝ m Ψ := hN.comp hpath
  let vOp : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
    ContinuousMap.intervalIntegralOperator a b hab -
      (ContinuousLinearMap.const ℝ (Icc a b)).comp
        ((ContinuousMap.evalCLM (R := ℝ) (⟨t₀, ht₀⟩ : Icc a b)).comp
          (ContinuousMap.intervalIntegralOperator a b hab))
  have hvOp_apply (f : C(Icc a b, E)) (s : Icc a b) :
      vOp f s = ∫ r in t₀..(s : ℝ), f (projIcc a b hab r) := by
    have hc : Continuous fun r : ℝ ↦ f (projIcc a b hab r) :=
      f.continuous.comp (continuous_projIcc (h := hab))
    simp only [vOp, sub_apply, ContinuousMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.const_apply_apply,
      ContinuousMap.evalCLM_apply, ContinuousMap.intervalIntegralOperator_apply]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a t₀) (hc.intervalIntegrable t₀ s), add_sub_cancel_left]
  have hΦ_eq : Φ = (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) +
      (fun y ↦ vOp (Ψ y)) := by
    ext y s
    simp only [Φ, Ψ, Pi.add_apply, ContinuousMap.add_apply, ContinuousLinearMap.const_apply_apply,
      hvOp_apply, ContinuousMap.coe_mk]
    have hcongr : ∫ r in t₀..(s : ℝ), nemytskiiVar G hG_cont (Φ y) (projIcc a b hab r) =
        ∫ r in t₀..(s : ℝ), F r (ODE.nonautFlow F a b t₀ y r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        simp [nemytskiiVar, G, Φ, projIcc_of_mem hab (uIcc_subset_Icc ht₀ s.2 hr)]
    rw [hcongr]
    exact ODE.nonautFlow_eq_integral ht₀ hF_cont hF_lip y s.2
  let N := iteratedFDeriv ℝ m Ψ x
  let K_path : C(Icc a b, ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) E) :=
    ⟨fun s : Icc a b ↦ (ContinuousMap.evalCLM (R := ℝ) s).compContinuousMultilinearMap N,
      continuous_eval_compContinuousMultilinearMap m N⟩
  have hK_eval (s : Icc a b) :
      K_path s = iteratedFDeriv ℝ m (fun y ↦ F s (ODE.nonautFlow F a b t₀ y s)) x :=
    ((ContinuousMap.evalCLM (R := ℝ) s).iteratedFDeriv_comp_left
      (x := x) (i := m) hNΦ.contDiffAt (by simp)).symm
  let L_path : C(Icc a b, ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) E) :=
    ⟨fun s : Icc a b ↦ (ContinuousMap.evalCLM (R := ℝ) s).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m Φ x),
      continuous_eval_compContinuousMultilinearMap m (iteratedFDeriv ℝ m Φ x)⟩
  have hL_eval (s : Icc a b) :
      L_path s = iteratedFDeriv ℝ m (fun y ↦ ODE.nonautFlow F a b t₀ y s) x :=
    ((ContinuousMap.evalCLM (R := ℝ) s).iteratedFDeriv_comp_left
      (x := x) (i := m) hpath.contDiffAt (by simp)).symm
  have hL_int (s : Icc a b) :
      L_path s = L_path ⟨t₀, ht₀⟩ + ∫ r in t₀..(s : ℝ), K_path (projIcc a b hab r) := by
    have h1 : ContDiff ℝ m (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) :=
      (ContinuousLinearMap.const ℝ (Icc a b) : E →L[ℝ] C(Icc a b, E)).contDiff
    have h2 : ContDiff ℝ m (fun y ↦ vOp (Ψ y)) := vOp.contDiff.comp hNΦ
    have hadd_iter : iteratedFDeriv ℝ m Φ x =
        iteratedFDeriv ℝ m (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) x +
          vOp.compContinuousMultilinearMap N := by
      rw [(congrArg (fun f ↦ iteratedFDeriv ℝ m f x) hΦ_eq).trans
        (congrFun (iteratedFDeriv_add h1 h2) x), Pi.add_apply]
      congr 1
      exact vOp.iteratedFDeriv_comp_left (f := Ψ) hNΦ.contDiffAt (by simp)
    have hconst_eval (u : Icc a b) :
        (ContinuousMap.evalCLM (R := ℝ) u).compContinuousMultilinearMap
            (iteratedFDeriv ℝ m (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) x) =
          (ContinuousMap.evalCLM (R := ℝ) ⟨t₀, ht₀⟩).compContinuousMultilinearMap
            (iteratedFDeriv ℝ m Φ x) := by
      have h_t₀ : (ContinuousMap.evalCLM (R := ℝ) ⟨t₀, ht₀⟩).compContinuousMultilinearMap
          (vOp.compContinuousMultilinearMap N) = 0 := by
        ext v
        simp [hvOp_apply]
      have hmap_add : ∀ L₁ L₂ : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) C(Icc a b, E),
          (ContinuousMap.evalCLM (R := ℝ) ⟨t₀, ht₀⟩).compContinuousMultilinearMap (L₁ + L₂) =
            (ContinuousMap.evalCLM (R := ℝ) ⟨t₀, ht₀⟩).compContinuousMultilinearMap L₁ +
              (ContinuousMap.evalCLM (R := ℝ) ⟨t₀, ht₀⟩).compContinuousMultilinearMap L₂ := by
        intro L₁ L₂; ext v; simp
      rw [hadd_iter, hmap_add, h_t₀, add_zero]
      cases m' with
      | zero =>
        have hm1' : m = 1 := hm'
        subst hm1'
        ext v
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousMap.evalCLM_apply, iteratedFDeriv_one_apply,
          ContinuousLinearMap.fderiv, ContinuousLinearMap.const_apply_apply]
      | succ m'' =>
        have hm_ge : m = m'' + 2 := by omega
        have hzero_c : iteratedFDeriv ℝ m
            (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) x = 0 := by
          rw [hm_ge, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
            show (fun y : E ↦
                fderiv ℝ (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) y) =
              fun _ ↦ ContinuousLinearMap.const ℝ (Icc a b) by
                ext y w r; exact congrArg (fun L : E →L[ℝ] C(Icc a b, E) ↦ L w r)
                  (ContinuousLinearMap.fderiv
                    (ContinuousLinearMap.const ℝ (Icc a b) : E →L[ℝ] C(Icc a b, E))),
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m''), Pi.zero_apply, map_zero]
        rw [hzero_c]
        ext v; simp
    have hcont_K : Continuous fun r : ℝ ↦ K_path (projIcc a b hab r) :=
      K_path.continuous.comp (continuous_projIcc (h := hab))
    have h_int_K : IntervalIntegrable (fun r : ℝ ↦ K_path (projIcc a b hab r)) volume t₀ s :=
      hcont_K.intervalIntegrable t₀ s
    ext v
    let ev_v : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) E →L[ℝ] E :=
      { toFun := fun M ↦ M v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_eval_const v }
    have h_comm := ev_v.intervalIntegral_comp_comm h_int_K
    have h_const_v := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) E ↦ M v)
      (hconst_eval s)
    simp only [L_path, K_path, ContinuousMap.coe_mk, add_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMap.evalCLM_apply] at h_const_v ⊢
    rw [hadd_iter]
    simp only [add_apply, ContinuousMap.add_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hvOp_apply,
      h_const_v]
    have h_t0 : ((iteratedFDeriv ℝ m
        (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) x) v) ⟨t₀, ht₀⟩ =
        ((iteratedFDeriv ℝ m Φ x) v) ⟨t₀, ht₀⟩ := by
      simpa [ContinuousMap.evalCLM_apply] using
        congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) E ↦ M v)
          (hconst_eval ⟨t₀, ht₀⟩)
    rw [h_t0, intervalIntegral.integral_same, add_zero]
    congr 1
  have hprim :=
    (((K_path.continuous.comp (continuous_projIcc (h := hab))).integral_hasStrictDerivAt
      t₀ t).hasDerivAt.const_add (L_path ⟨t₀, ht₀⟩))
  simp only [Function.comp_apply, projIcc_of_mem hab (Ioo_subset_Icc_self ht),
    hK_eval ⟨t, Ioo_subset_Icc_self ht⟩] at hprim
  exact hprim.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ by
    dsimp only; rw [← hL_eval ⟨r, hr⟩, hL_int ⟨r, hr⟩])

/-- First-order variational equation for `quasilinearSol` under `(c4)` of order `1`:
for any `τ ≥ 0`, `t > 0`, and `η ∈ ℝ^d`,
`d/dt [∂_η y(t, τ, η)] = (A(t) + ∂_y f(t, y(t, τ, η))) ∘ ∂_η y(t, τ, η)`. -/
theorem hasDerivAt_fderiv_quasilinearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)
      ((A t + fderiv ℝ (f t) (quasilinearSol A f τ η t)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)) t := by
  set b := max (t + 1) τ
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_right (t + 1) τ⟩
  have htb : t ∈ Ioo 0 b := ⟨ht, lt_of_lt_of_le (by linarith) (le_max_left (t + 1) τ)⟩
  obtain ⟨R, hR, KL, hKL, heq_flow⟩ :=
    truncFieldVar_nonautFlow_eq_quasilinearSol hA hf hf_smooth hu_loc hv_loc hτb η
  let F := truncFieldVar A f R hR
  have hF_smooth : ∀ s ∈ Icc 0 b, ContDiff ℝ 1 (F s) := fun s hs ↦
    contDiff_truncFieldVar hf_smooth R hR hs.1
  have hF_iter : ∀ k ≤ 1,
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (F p.1) p.2) (Icc 0 b ×ˢ univ) := fun k hk ↦
    (continuousOn_iteratedFDeriv_truncFieldVar hA hf_smooth R hR hk).mono
      (prod_mono Icc_subset_Ici_self (subset_univ _))
  have hd_iter := hasDerivAt_iteratedFDeriv_nonautFlow hτb le_rfl hF_smooth hF_iter hKL htb η
  have hcurry : HasDerivAt
      (fun s ↦ continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))
        (iteratedFDeriv ℝ 1 (fun y ↦ ODE.nonautFlow F 0 b τ y s) η))
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))
        (iteratedFDeriv ℝ 1 (fun y ↦ F t (ODE.nonautFlow F 0 b τ y t)) η)) t :=
    (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivAt t hd_iter
  have hlhs : (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η) =ᶠ[𝓝 t]
      (fun s ↦ continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))
        (iteratedFDeriv ℝ 1 (fun y ↦ ODE.nonautFlow F 0 b τ y s) η)) := by
    filter_upwards [Ioo_mem_nhds htb.1 htb.2] with s hs
    have hsb : s ∈ Icc 0 b := Ioo_subset_Icc_self hs
    have hev : (fun y ↦ ODE.nonautFlow F 0 b τ y s) =ᶠ[𝓝 η]
        (fun y ↦ quasilinearSol A f τ y s) := by
      filter_upwards [Metric.ball_mem_nhds η zero_lt_one] with y hy
      exact (heq_flow y hy s hsb).2
    rw [← hev.fderiv_eq]
    ext w; simp [continuousMultilinearCurryFin1_apply]
  have hrhs : continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))
      (iteratedFDeriv ℝ 1 (fun y ↦ F t (ODE.nonautFlow F 0 b τ y t)) η) =
      (A t + fderiv ℝ (f t) (quasilinearSol A f τ η t)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η) := by
    have ht_mem : t ∈ Icc 0 b := Ioo_subset_Icc_self htb
    have hlt_R : ‖ODE.nonautFlow F 0 b τ η t‖ < R :=
      (heq_flow η (Metric.mem_ball_self zero_lt_one) t ht_mem).1
    have heq_t : (fun y ↦ quasilinearSol A f τ y t) =ᶠ[𝓝 η]
        (fun y ↦ ODE.nonautFlow F 0 b τ y t) := by
      filter_upwards [Metric.ball_mem_nhds η zero_lt_one] with y hy
      exact (heq_flow y hy t ht_mem).2.symm
    have hflow_cont : ContinuousAt (fun y ↦ ODE.nonautFlow F 0 b τ y t) η :=
      ((contDiff_quasilinearSol_state hA hf hf_smooth hu_loc hv_loc
        ht.le hτ).continuous.continuousAt).congr heq_t
    have hcomp_ev : (fun y ↦ F t (ODE.nonautFlow F 0 b τ y t)) =ᶠ[𝓝 η]
        (fun y ↦ A t (quasilinearSol A f τ y t) + f t (quasilinearSol A f τ y t)) := by
      have h1 : ∀ᶠ y in 𝓝 η, ODE.nonautFlow F 0 b τ y t ∈
          Metric.ball (ODE.nonautFlow F 0 b τ η t) (R - ‖ODE.nonautFlow F 0 b τ η t‖) :=
        hflow_cont.eventually (Metric.ball_mem_nhds _ (sub_pos.mpr hlt_R))
      filter_upwards [h1, Metric.ball_mem_nhds η zero_lt_one] with y hy1 hy2
      have hy_norm : ‖ODE.nonautFlow F 0 b τ y t‖ ≤ R := by
        have h1' : ‖ODE.nonautFlow F 0 b τ y t - ODE.nonautFlow F 0 b τ η t‖ <
            R - ‖ODE.nonautFlow F 0 b τ η t‖ := by simpa [dist_eq_norm] using hy1
        linarith [norm_sub_norm_le (ODE.nonautFlow F 0 b τ y t) (ODE.nonautFlow F 0 b τ η t)]
      change truncFieldVar A f R hR t (ODE.nonautFlow F 0 b τ y t) = _
      rw [truncFieldVar_eq_of_mem A f hR ht.le hy_norm, (heq_flow y hy2 t ht_mem).2]
    have hfd_eq : fderiv ℝ (fun y ↦ F t (ODE.nonautFlow F 0 b τ y t)) η =
        (A t + fderiv ℝ (f t) (quasilinearSol A f τ η t)).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η) := by
      rw [hcomp_ev.fderiv_eq]
      have hdiff_sol : DifferentiableAt ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η :=
        (contDiff_quasilinearSol_state hA hf hf_smooth hu_loc hv_loc ht.le hτ).differentiable
          one_ne_zero η
      have hdiff_f : DifferentiableAt ℝ (f t) (quasilinearSol A f τ η t) :=
        (hf_smooth.contDiff ht.le).differentiable one_ne_zero _
      have hdiff_lin : HasFDerivAt (fun y ↦ A t (quasilinearSol A f τ y t))
          ((A t).comp (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)) η :=
        (A t).hasFDerivAt.comp η hdiff_sol.hasFDerivAt
      have hdiff_nonlin : HasFDerivAt (fun y ↦ f t (quasilinearSol A f τ y t))
          ((fderiv ℝ (f t) (quasilinearSol A f τ η t)).comp
            (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)) η :=
        hdiff_f.hasFDerivAt.comp η hdiff_sol.hasFDerivAt
      have hadd := (hdiff_lin.add hdiff_nonlin).fderiv
      rw [← ContinuousLinearMap.add_comp] at hadd
      exact hadd
    rw [← hfd_eq]
    ext w
    simp [continuousMultilinearCurryFin1_apply]
  exact (hcurry.congr_of_eventuallyEq hlhs).congr_deriv hrhs

/-- Second-order variational equation for `quasilinearSol` under `(c4)` of order `2`:
for any `τ ≥ 0`, `t > 0`, `η ∈ ℝ^d`, and tangent vectors `v₁, v₂ ∈ ℝ^d`,
`d/dt [∂²_η y(t, τ, η)(v₁, v₂)] = (A(t) + ∂_y f(t, y(t, τ, η))) (∂²_η y(t, τ, η)(v₁, v₂)) +`
`∂²_y f(t, y(t, τ, η))(∂_η y(t, τ, η) v₁, ∂_η y(t, τ, η) v₂)`. -/
theorem hasDerivAt_iteratedFDeriv_two_quasilinearSol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hf_smooth : HasSpatialSmoothness f 2)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) (η : EuclideanSpace ℝ (Fin d))
    (w : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s ↦ iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η w)
      ((A t + fderiv ℝ (f t) (quasilinearSol A f τ η t))
          (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ t) η w) +
        iteratedFDeriv ℝ 2 (f t) (quasilinearSol A f τ η t)
          (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η (w i))) t := by
  set b := max (t + 1) τ
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_right (t + 1) τ⟩
  have htb : t ∈ Ioo 0 b := ⟨ht, lt_of_lt_of_le (by linarith) (le_max_left (t + 1) τ)⟩
  have hf1 : HasSpatialSmoothness f 1 := hf_smooth.of_le le_rfl (by norm_num)
  obtain ⟨R, hR, KL, hKL, heq_flow⟩ :=
    truncFieldVar_nonautFlow_eq_quasilinearSol hA hf hf1 hu_loc hv_loc hτb η
  let F := truncFieldVar A f R hR
  have hF_smooth : ∀ s ∈ Icc 0 b, ContDiff ℝ 2 (F s) := fun s hs ↦
    contDiff_truncFieldVar hf_smooth R hR hs.1
  have hF_iter : ∀ k ≤ 2,
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (F p.1) p.2) (Icc 0 b ×ˢ univ) := fun k hk ↦
    (continuousOn_iteratedFDeriv_truncFieldVar hA hf_smooth R hR hk).mono
      (prod_mono Icc_subset_Ici_self (subset_univ _))
  have hd_iter := hasDerivAt_iteratedFDeriv_nonautFlow hτb (by norm_num) hF_smooth hF_iter hKL htb η
  let ev_w : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun M ↦ M w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const w }
  have hd_w := ev_w.hasFDerivAt.comp_hasDerivAt t hd_iter
  have hlhs : (fun s ↦ iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η w) =ᶠ[𝓝 t]
      (⇑ev_w ∘ fun s ↦ iteratedFDeriv ℝ 2 (fun y ↦ ODE.nonautFlow F 0 b τ y s) η) := by
    filter_upwards [Ioo_mem_nhds htb.1 htb.2] with s hs
    have hsb : s ∈ Icc 0 b := Ioo_subset_Icc_self hs
    have hev : (fun y ↦ ODE.nonautFlow F 0 b τ y s) =ᶠ[𝓝 η]
        (fun y ↦ quasilinearSol A f τ y s) := by
      filter_upwards [Metric.ball_mem_nhds η zero_lt_one] with y hy
      exact (heq_flow y hy s hsb).2
    have heq2 : iteratedFDeriv ℝ 2 (fun y ↦ ODE.nonautFlow F 0 b τ y s) η =
        iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η := by
      ext v
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hev1 : (fun y ↦ fderiv ℝ (fun z ↦ ODE.nonautFlow F 0 b τ z s) y) =ᶠ[𝓝 η]
          (fun y ↦ fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) y) := by
        filter_upwards [Metric.ball_mem_nhds η zero_lt_one] with y (hy : y ∈ Metric.ball η 1)
        have hevy : (fun z ↦ ODE.nonautFlow F 0 b τ z s) =ᶠ[𝓝 y]
            (fun z ↦ quasilinearSol A f τ z s) := by
          filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hy)] with z hz
          have hz1 : z ∈ Metric.ball η 1 := by
            rw [Metric.mem_ball] at hy hz ⊢; linarith [dist_triangle z y η]
          exact (heq_flow z hz1 s hsb).2
        exact hevy.fderiv_eq
      rw [hev1.fderiv_eq]
    exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) ↦ M w) heq2.symm
  have hrhs : iteratedFDeriv ℝ 2 (fun y ↦ F t (ODE.nonautFlow F 0 b τ y t)) η w =
      (A t + fderiv ℝ (f t) (quasilinearSol A f τ η t))
          (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ t) η w) +
        iteratedFDeriv ℝ 2 (f t) (quasilinearSol A f τ η t)
          (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η (w i)) := by
    have ht_mem : t ∈ Icc 0 b := Ioo_subset_Icc_self htb
    have hlt_R : ‖ODE.nonautFlow F 0 b τ η t‖ < R :=
      (heq_flow η (Metric.mem_ball_self zero_lt_one) t ht_mem).1
    have heq_t : (fun y ↦ quasilinearSol A f τ y t) =ᶠ[𝓝 η]
        (fun y ↦ ODE.nonautFlow F 0 b τ y t) := by
      filter_upwards [Metric.ball_mem_nhds η zero_lt_one] with y hy
      exact (heq_flow y hy t ht_mem).2.symm
    have hflow_cont : ContinuousAt (fun y ↦ ODE.nonautFlow F 0 b τ y t) η :=
      ((contDiff_quasilinearSol_state hA hf hf1 hu_loc hv_loc
        ht.le hτ).continuous.continuousAt).congr heq_t
    have hcomp_ev : (fun y ↦ F t (ODE.nonautFlow F 0 b τ y t)) =ᶠ[𝓝 η]
        (fun y ↦ A t (quasilinearSol A f τ y t) + f t (quasilinearSol A f τ y t)) := by
      have h1 : ∀ᶠ y in 𝓝 η, ODE.nonautFlow F 0 b τ y t ∈
          Metric.ball (ODE.nonautFlow F 0 b τ η t) (R - ‖ODE.nonautFlow F 0 b τ η t‖) :=
        hflow_cont.eventually (Metric.ball_mem_nhds _ (sub_pos.mpr hlt_R))
      filter_upwards [h1, Metric.ball_mem_nhds η zero_lt_one] with y hy1 hy2
      have hy_norm : ‖ODE.nonautFlow F 0 b τ y t‖ ≤ R := by
        have h1' : ‖ODE.nonautFlow F 0 b τ y t - ODE.nonautFlow F 0 b τ η t‖ <
            R - ‖ODE.nonautFlow F 0 b τ η t‖ := by simpa [dist_eq_norm] using hy1
        linarith [norm_sub_norm_le (ODE.nonautFlow F 0 b τ y t) (ODE.nonautFlow F 0 b τ η t)]
      change truncFieldVar A f R hR t (ODE.nonautFlow F 0 b τ y t) = _
      rw [truncFieldVar_eq_of_mem A f hR ht.le hy_norm, (heq_flow y hy2 t ht_mem).2]
    have hiter_eq : iteratedFDeriv ℝ 2 (fun y ↦ F t (ODE.nonautFlow F 0 b τ y t)) η =
        iteratedFDeriv ℝ 2 (fun y ↦ A t (quasilinearSol A f τ y t) +
          f t (quasilinearSol A f τ y t)) η := by
      have hnhds : ∃ U ∈ 𝓝 η, ∀ y ∈ U,
          F t (ODE.nonautFlow F 0 b τ y t) =
            A t (quasilinearSol A f τ y t) + f t (quasilinearSol A f τ y t) :=
        ⟨_, hcomp_ev, fun y hy ↦ hy⟩
      obtain ⟨U, hU_mem, hU_eq⟩ := hnhds
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
      have hev1 : (fun y ↦ fderiv ℝ (fun z ↦ F t (ODE.nonautFlow F 0 b τ z t)) y) =ᶠ[𝓝 η]
          (fun y ↦ fderiv ℝ (fun z ↦ A t (quasilinearSol A f τ z t) +
            f t (quasilinearSol A f τ z t)) y) := by
        filter_upwards [Metric.ball_mem_nhds η hδ] with y hy
        have hevy : (fun z ↦ F t (ODE.nonautFlow F 0 b τ z t)) =ᶠ[𝓝 y]
            (fun z ↦ A t (quasilinearSol A f τ z t) + f t (quasilinearSol A f τ z t)) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds y (sub_pos.mpr hy)) fun z hz ↦
            hU_eq z (hball (by
              rw [Metric.mem_ball] at hy hz ⊢; linarith [dist_triangle z y η]))
        exact hevy.fderiv_eq
      ext v
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev1.fderiv_eq]
    rw [hiter_eq]
    have hcd_sol : ContDiff ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ t) :=
      contDiff_quasilinearSol_state hA hf hf_smooth hu_loc hv_loc ht.le hτ
    have hcd_f : ContDiff ℝ 2 (f t) := hf_smooth.contDiff ht.le
    have hcd_A : ContDiff ℝ 2 (fun ζ ↦ A t (quasilinearSol A f τ ζ t)) :=
      (A t).contDiff.comp hcd_sol
    have hcd_comp : ContDiff ℝ 2 (fun ζ ↦ f t (quasilinearSol A f τ ζ t)) :=
      hcd_f.comp hcd_sol
    have hadd := congrFun (iteratedFDeriv_add (i := 2) (hcd_A.of_le (by exact_mod_cast le_rfl))
      (hcd_comp.of_le (by exact_mod_cast le_rfl))) η
    have hlin : iteratedFDeriv ℝ 2 (fun ζ ↦ A t (quasilinearSol A f τ ζ t)) η w =
        A t (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ t) η w) := by
      have hclm := (A t).iteratedFDeriv_comp_left (i := 2) (x := η) hcd_sol.contDiffAt (by simp)
      exact congrArg (fun M ↦ M w) hclm
    have hnonlin : iteratedFDeriv ℝ 2 (fun ζ ↦ f t (quasilinearSol A f τ ζ t)) η w =
        fderiv ℝ (f t) (quasilinearSol A f τ η t)
          (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ t) η w) +
        iteratedFDeriv ℝ 2 (f t) (quasilinearSol A f τ η t)
          (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η (w i)) := by
      let sol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun ζ ↦ quasilinearSol A f τ ζ t
      have hfd_comp : (fun ζ ↦ fderiv ℝ (fun z ↦ f t (sol z)) ζ) =
          fun ζ ↦ (fderiv ℝ (f t) (sol ζ)).comp (fderiv ℝ sol ζ) := by
        ext ζ z i
        have hd1 : DifferentiableAt ℝ (f t) (sol ζ) :=
          hcd_f.differentiable (by norm_num) _
        have hd2 : DifferentiableAt ℝ sol ζ := hcd_sol.differentiable (by norm_num) _
        exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          (L z).ofLp i) (fderiv_comp ζ hd1 hd2)
      rw [iteratedFDeriv_two_apply]
      change ((fderiv ℝ (fun ζ ↦ fderiv ℝ (fun z ↦ f t (sol z)) ζ) η) (w 0)) (w 1) = _
      rw [hfd_comp]
      have hd_f1 : DifferentiableAt ℝ (fderiv ℝ (f t)) (sol η) :=
        ((hcd_f.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable
          (by norm_num) _)
      have hd_sol : DifferentiableAt ℝ sol η := hcd_sol.differentiable (by norm_num) η
      have hd_sol1 : DifferentiableAt ℝ (fderiv ℝ sol) η :=
        ((hcd_sol.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable
          (by norm_num) η)
      have hderiv_comp :=
        (hd_f1.hasFDerivAt.comp η hd_sol.hasFDerivAt).clm_comp hd_sol1.hasFDerivAt
      have hfd2 : fderiv ℝ (fun ζ ↦ (fderiv ℝ (f t) (sol ζ)).comp (fderiv ℝ sol ζ)) η = _ :=
        hderiv_comp.fderiv
      rw [hfd2]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        iteratedFDeriv_two_apply, Function.comp_apply]
      rfl
    have hfull : iteratedFDeriv ℝ 2 (fun y ↦ A t (quasilinearSol A f τ y t) +
        f t (quasilinearSol A f τ y t)) η w =
        (A t + fderiv ℝ (f t) (quasilinearSol A f τ η t))
            (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ t) η w) +
          iteratedFDeriv ℝ 2 (f t) (quasilinearSol A f τ η t)
            (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η (w i)) := by
      change (iteratedFDeriv ℝ 2 ((fun ζ ↦ A t (quasilinearSol A f τ ζ t)) +
        (fun ζ ↦ f t (quasilinearSol A f τ ζ t))) η) w = _
      rw [hadd]
      change (iteratedFDeriv ℝ 2 (fun ζ ↦ A t (quasilinearSol A f τ ζ t)) η) w +
        (iteratedFDeriv ℝ 2 (fun ζ ↦ f t (quasilinearSol A f τ ζ t)) η) w = _
      rw [hlin, hnonlin]
      simp only [add_apply]
      abel
    exact hfull
  exact (hd_w.congr_of_eventuallyEq hlhs).congr_deriv hrhs

end QuasilinearVariational

end Papers.arxiv_2107_06745
