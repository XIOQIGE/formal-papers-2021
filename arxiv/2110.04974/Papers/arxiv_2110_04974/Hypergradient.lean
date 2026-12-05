/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.PenalizedEnvelope

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Optimistic and Pessimistic Hypergradient Formulas for BVFSM

This module formalizes the parametric hypergradient differentiability theorems for unconstrained
optimistic and pessimistic BVFSM from Sections 3.2 and 3.4 of Liu, Liu, Zeng, Zhang, and Zhang
(`arXiv:2110.04974v1`) (with constrained hypergradients in
`Papers.arxiv_2110_04974.ConstrainedHypergradient`):

1. **Optimistic hypergradient formula (Proposition 1, Eq. `\eqref{eq:def_G}`)**:
   - Strict Fréchet differentiability and Hilbert-space gradient of the regularized lower-level
     value function `regLowerVal` (`hasStrictFDerivAt_regLowerVal`, `hasGradientAt_regLowerVal`,
     `gradient_regLowerVal_eq`),
   - Strict Fréchet differentiability and Hilbert-space gradient of `bvfsmApproxVal`
     (`hasStrictFDerivAt_bvfsmApproxVal`, `hasGradientAt_bvfsmApproxVal`,
     `gradient_bvfsmApproxVal_eq`), proving exact equality with `bvfsmHypergradApprox`, plus
     specializations for standard penalties and modified barriers.
2. **Pessimistic hypergradient extension (Proposition 3)**:
   - Strict Fréchet differentiability and Hilbert-space gradient of `pessBvfsmApproxVal`
     (`hasStrictFDerivAt_pessBvfsmApproxVal`, `hasGradientAt_pessBvfsmApproxVal`), plus
     specializations for standard penalties and modified barriers.

## Main declarations

- `Papers.arxiv_2110_04974.hasStrictFDerivAt_regLowerVal`,
  `Papers.arxiv_2110_04974.hasGradientAt_regLowerVal`,
  `Papers.arxiv_2110_04974.gradient_regLowerVal_eq`,
  `Papers.arxiv_2110_04974.hasStrictFDerivAt_bvfsmApproxVal`,
  `Papers.arxiv_2110_04974.hasGradientAt_bvfsmApproxVal`,
  `Papers.arxiv_2110_04974.gradient_bvfsmApproxVal_eq`,
  `Papers.arxiv_2110_04974.hasGradientAt_bvfsmApproxVal_of_isStdPenalty`,
  `Papers.arxiv_2110_04974.hasGradientAt_bvfsmApproxVal_of_modifiedBarrier`.
- `Papers.arxiv_2110_04974.hasStrictFDerivAt_pessBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.hasGradientAt_pessBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.hasGradientAt_pessBvfsmApproxVal_of_isStdPenalty`,
  `Papers.arxiv_2110_04974.hasGradientAt_pessBvfsmApproxVal_of_modifiedBarrier`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 3.2, Proposition 1 (`\label{prop1}`, Eq. `\eqref{eq:def_G}`):
  `hasStrictFDerivAt_regLowerVal` through `hasGradientAt_bvfsmApproxVal_of_modifiedBarrier`.
- Section 3.4, Proposition 3: `hasStrictFDerivAt_pessBvfsmApproxVal` through
  `hasGradientAt_pessBvfsmApproxVal_of_modifiedBarrier`.

## Formalization Notes

None in this section.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2110_04974

private lemma slice_inl_fderiv' {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E × Y → ℝ} (hg : ContDiff ℝ 1 g) (x₀ : E) (y₀ : Y) :
    HasFDerivAt (fun u : E ↦ g (u, y₀))
      ((fderiv ℝ g (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y)) x₀ := by
  have hinl : HasFDerivAt (fun u : E ↦ (u, y₀)) (ContinuousLinearMap.inl ℝ E Y) x₀ :=
    ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact (hg.differentiable one_ne_zero (x₀, y₀)).hasFDerivAt.comp x₀ hinl

private lemma toDualSymm_slice_inl' {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E × Y → ℝ} (hg : ContDiff ℝ 1 g) (x₀ : E) (y₀ : Y) :
    (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ g (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y)) =
      gradient (fun u ↦ g (u, y₀)) x₀ :=
  (slice_inl_fderiv' hg x₀ y₀).hasGradientAt.gradient.symm

section OptimisticHypergradient

/-- **Proposition 1 (inner value-function derivative)**: if `f : E × Y → ℝ` is `C^1` and bounded
below, `0 < μ`, and `z₀` is the unique minimizer in `regLowerSolSet f μ x₀`, then
`x ↦ (regLowerVal f μ x).toReal` is strictly Fréchet differentiable at `x₀` with derivative
`(fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y)`. -/
theorem hasStrictFDerivAt_regLowerVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : E × Y → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {μ : ℝ} (hμ : 0 < μ) {x₀ : E} {z₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀)
    (huniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀) :
    HasStrictFDerivAt (fun x : E ↦ (regLowerVal f μ x).toReal)
      ((fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y)) x₀ := by
  have hobj : ∀ (x : E) (y : Y),
      ((f (x, y) : EReal) + (∑ k : Fin 0, (0 : EReal)) +
        (0 : EReal) + (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) =
      ((f (x, y) + (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := fun x y ↦ by
    simp [EReal.coe_add]
  have hfin : (⨅ y : Y,
      ((f (x₀, y) : EReal) + (∑ k : Fin 0, (0 : EReal)) +
        (0 : EReal) + (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))) < ⊤ := by
    simp_rw [hobj]
    rw [← regLowerVal_def]
    exact lt_top_iff_ne_top.2 (regLowerVal_finite hf_bdd hμ x₀).1
  have hmain := hasStrictFDerivAt_iInf_penalized_comp (K := 0)
    (F := f) hf_c1 hf_bdd (g := Fin.elim0) (fun k ↦ Fin.elim0 k)
    (Q := fun _ _ ↦ (0 : EReal)) (fun k ↦ Fin.elim0 k)
    (f := f) hf_c1 (P_f := fun _ ↦ (0 : EReal)) isRegularAuxFn_zero hμ
    (r := fun _ ↦ (0 : ℝ)) (Lr := 0) (x₀ := x₀) (r₀ := 0) rfl (hasStrictFDerivAt_const 0 x₀)
    z₀
    (fun y ↦ by
      rw [hobj, hobj, EReal.coe_le_coe_iff]
      exact hz₀ y)
    (fun y hy ↦ huniq y fun w ↦ by
      have h := hy w
      rwa [hobj, hobj, EReal.coe_le_coe_iff] at h)
    hfin
  have heq_fn : (fun x : E ↦ (regLowerVal f μ x).toReal) =
      fun x : E ↦ (⨅ y : Y,
        ((f (x, y) : EReal) + (∑ k : Fin 0, (0 : EReal)) +
          (0 : EReal) + (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))).toReal := by
    ext x
    simp_rw [hobj]
    rfl
  rw [heq_fn]
  refine hmain.congr_fderiv ?_
  ext dx
  simp

/-- **Proposition 1 (inner value-function Hilbert-space gradient)**: under the hypotheses of
`hasStrictFDerivAt_regLowerVal` with complete inner product space `E`,
`x ↦ (regLowerVal f μ x).toReal` has gradient `gradient (fun u ↦ f (u, z₀)) x₀` at `x₀`. -/
theorem hasGradientAt_regLowerVal {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : E × Y → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {μ : ℝ} (hμ : 0 < μ) {x₀ : E} {z₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀)
    (huniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀) :
    HasGradientAt (fun x : E ↦ (regLowerVal f μ x).toReal)
      (gradient (fun u ↦ f (u, z₀)) x₀) x₀ := by
  have hstrict := hasStrictFDerivAt_regLowerVal hf_c1 hf_bdd hμ hz₀ huniq
  rw [← toDualSymm_slice_inl' hf_c1 x₀ z₀, hasGradientAt_iff_hasFDerivAt,
    LinearIsometryEquiv.apply_symm_apply]
  exact hstrict.hasFDerivAt

/-- Gradient equality for `regLowerVal` matching Proposition 1. -/
theorem gradient_regLowerVal_eq {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : E × Y → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {μ : ℝ} (hμ : 0 < μ) {x₀ : E} {z₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀)
    (huniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀) :
    gradient (fun x : E ↦ (regLowerVal f μ x).toReal) x₀ =
      gradient (fun u ↦ f (u, z₀)) x₀ :=
  (hasGradientAt_regLowerVal hf_c1 hf_bdd hμ hz₀ huniq).gradient

/-- **Proposition 1 (`\label{prop1}`, strict Fréchet derivative)**: if `F` and `f` are `C^1` and
bounded below, `P` satisfies `IsRegularAuxFn`, `0 < θ`, `0 < μ`, `z₀` and `y₀` are unique
global minimizers of the inner regularized subproblems at `x₀`, and
`bvfsmApproxVal F f P θ μ x₀ < ⊤`, then `x ↦ (bvfsmApproxVal F f P θ μ x).toReal` is strictly
Fréchet differentiable at `x₀` with the chain-rule hypergradient derivative from
Eq. `\eqref{eq:def_G}`. -/
theorem hasStrictFDerivAt_bvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {P : ℝ → EReal} (hP : IsRegularAuxFn P) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ bvfsmApproxSolSet F f P θ μ x₀)
    (hy_uniq : ∀ y ∈ bvfsmApproxSolSet F f P θ μ x₀, y = y₀)
    (hfin : bvfsmApproxVal F f P θ μ x₀ < ⊤) :
    HasStrictFDerivAt (fun x : E ↦ (bvfsmApproxVal F f P θ μ x).toReal)
      ((fderiv ℝ F (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
        deriv (fun ω ↦ (P ω).toReal) (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          ((fderiv ℝ f (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
            (fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))) x₀ := by
  let r : E → ℝ := fun x ↦ (regLowerVal f μ x).toReal
  have hr_coe : ∀ x : E, (r x : EReal) = regLowerVal f μ x := regLowerVal_coe_toReal hf_bdd hμ
  have hr_deriv := hasStrictFDerivAt_regLowerVal hf_c1 hf_bdd hμ hz₀ hz_uniq
  have hobj : ∀ (x : E) (y : Y),
      ((F (x, y) : EReal) + (∑ k : Fin 0, (0 : EReal)) +
        P (f (x, y) - r x) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) =
      (F (x, y) : EReal) + erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) +
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := fun x y ↦ by
    simp [← hr_coe x]
  have hfin' : (⨅ y : Y,
      ((F (x₀, y) : EReal) + (∑ k : Fin 0, (0 : EReal)) +
        P (f (x₀, y) - r x₀) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))) < ⊤ := by
    simp_rw [hobj]
    rwa [← bvfsmApproxVal_def]
  have hmain := hasStrictFDerivAt_iInf_penalized_comp (K := 0)
    (F := F) hF_c1 hF_bdd (g := Fin.elim0) (fun k ↦ Fin.elim0 k)
    (Q := fun _ _ ↦ (0 : EReal)) (fun k ↦ Fin.elim0 k)
    (f := f) hf_c1 (P_f := P) hP hθ
    (r := r) (Lr := (fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))
    (x₀ := x₀) (r₀ := r x₀) rfl hr_deriv y₀
    (fun y ↦ by
      rw [hobj, hobj]
      exact hy₀ y)
    (fun y hy ↦ hy_uniq y fun w ↦ by
      have h := hy w
      rwa [hobj, hobj] at h)
    hfin'
  have heq_fn : (fun x : E ↦ (bvfsmApproxVal F f P θ μ x).toReal) =
      fun x : E ↦ (⨅ y : Y,
        ((F (x, y) : EReal) + (∑ k : Fin 0, (0 : EReal)) +
          P (f (x, y) - r x) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))).toReal := by
    ext x
    simp_rw [hobj]
    rfl
  rw [heq_fn]
  refine hmain.congr_fderiv ?_
  ext dx
  simp [r]

/-- **Proposition 1 (`\label{prop1}`, Hilbert-space gradient & Eq. `\eqref{eq:a_g_vphi}`)**:
on a complete real inner product space `E`, `x ↦ (bvfsmApproxVal F f P θ μ x).toReal` has
gradient equal to `bvfsmHypergradApprox F f P x₀ y₀ z₀ (regLowerVal f μ x₀).toReal` at `x₀`. -/
theorem hasGradientAt_bvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {P : ℝ → EReal} (hP : IsRegularAuxFn P) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ bvfsmApproxSolSet F f P θ μ x₀)
    (hy_uniq : ∀ y ∈ bvfsmApproxSolSet F f P θ μ x₀, y = y₀)
    (hfin : bvfsmApproxVal F f P θ μ x₀ < ⊤) :
    HasGradientAt (fun x : E ↦ (bvfsmApproxVal F f P θ μ x).toReal)
      (bvfsmHypergradApprox F f P x₀ y₀ z₀ (regLowerVal f μ x₀).toReal) x₀ := by
  have hstrict := hasStrictFDerivAt_bvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd hP hθ hμ
    hz₀ hz_uniq hy₀ hy_uniq hfin
  have hmap : (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ F (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
        deriv (fun ω ↦ (P ω).toReal) (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          ((fderiv ℝ f (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
            (fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))) =
      bvfsmHypergradApprox F f P x₀ y₀ z₀ (regLowerVal f μ x₀).toReal := by
    simp only [map_add, map_smul, map_sub, toDualSymm_slice_inl' hF_c1,
      toDualSymm_slice_inl' hf_c1, bvfsmHypergradApprox_def]
  rw [← hmap, hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hstrict.hasFDerivAt

/-- Exact equality between the true BVFSM hypergradient and `bvfsmHypergradApprox`. -/
theorem gradient_bvfsmApproxVal_eq {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {P : ℝ → EReal} (hP : IsRegularAuxFn P) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ bvfsmApproxSolSet F f P θ μ x₀)
    (hy_uniq : ∀ y ∈ bvfsmApproxSolSet F f P θ μ x₀, y = y₀)
    (hfin : bvfsmApproxVal F f P θ μ x₀ < ⊤) :
    gradient (fun x : E ↦ (bvfsmApproxVal F f P θ μ x).toReal) x₀ =
      bvfsmHypergradApprox F f P x₀ y₀ z₀ (regLowerVal f μ x₀).toReal :=
  (hasGradientAt_bvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd hP hθ hμ
    hz₀ hz_uniq hy₀ hy_uniq hfin).gradient

/-- Specialization of Proposition 1 for any standard penalty function
`P = fun ω ↦ ρ ω σ` (`IsStdPenalty ρ`, `0 < σ`), where finiteness holds automatically. -/
theorem hasGradientAt_bvfsmApproxVal_of_isStdPenalty {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {ρ : ℝ → ℝ → EReal} (hρ : IsStdPenalty ρ) {σ θ μ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ bvfsmApproxSolSet F f (fun ω ↦ ρ ω σ) θ μ x₀)
    (hy_uniq : ∀ y ∈ bvfsmApproxSolSet F f (fun ω ↦ ρ ω σ) θ μ x₀, y = y₀) :
    HasGradientAt (fun x : E ↦ (bvfsmApproxVal F f (fun ω ↦ ρ ω σ) θ μ x).toReal)
      (bvfsmHypergradApprox F f (fun ω ↦ ρ ω σ) x₀ y₀ z₀ (regLowerVal f μ x₀).toReal) x₀ := by
  have hne := (hρ σ hσ).1 (f (x₀, z₀) - (regLowerVal f μ x₀).toReal)
  exact hasGradientAt_bvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd (hρ.isRegularAuxFn hσ) hθ hμ
    hz₀ hz_uniq hy₀ hy_uniq
    (bvfsmApproxVal_lt_top_of_coe F f hf_bdd hμ x₀ z₀ (EReal.coe_toReal hne.1 hne.2))

/-- Specialization of Proposition 1 for any modified barrier function
`modifiedBarrier ρ η σ₁` (`IsStdBarrier ρ`, `0 < η`, `0 < σ₁`), where finiteness at `z₀`
holds automatically since `f (x₀, z₀) - f_μ^*(x₀) = -(μ / 2) * ‖z₀‖ ^ 2 ≤ 0 < η`. -/
theorem hasGradientAt_bvfsmApproxVal_of_modifiedBarrier {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ) {η σ₁ θ μ : ℝ}
    (hη : 0 < η) (hσ₁ : 0 < σ₁) (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ bvfsmApproxSolSet F f (modifiedBarrier ρ η σ₁) θ μ x₀)
    (hy_uniq : ∀ y ∈ bvfsmApproxSolSet F f (modifiedBarrier ρ η σ₁) θ μ x₀, y = y₀) :
    HasGradientAt (fun x : E ↦ (bvfsmApproxVal F f (modifiedBarrier ρ η σ₁) θ μ x).toReal)
      (bvfsmHypergradApprox F f (modifiedBarrier ρ η σ₁) x₀ y₀ z₀
        (regLowerVal f μ x₀).toReal) x₀ :=
  hasGradientAt_bvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd
    (hρ.modifiedBarrier_isRegularAuxFn η hσ₁) hθ hμ hz₀ hz_uniq hy₀ hy_uniq
    (bvfsmApproxVal_lt_top_of_coe F f hf_bdd hμ x₀ z₀
      (modifiedBarrier_coe_at_regSol hf_bdd hρ hη hσ₁ hμ hz₀))

end OptimisticHypergradient

section PessimisticHypergradient

private lemma ereal_neg_sub_sub_eq (a : ℝ) (p : EReal) (q : ℝ) :
    -((a : EReal) - p - (q : EReal)) = ((-a : ℝ) : EReal) + p + (q : EReal) := by
  induction p with
  | bot => simp [sub_eq_add_neg]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  | top => simp [sub_eq_add_neg]

private lemma ereal_toReal_neg (z : EReal) : (-z).toReal = -z.toReal := by
  induction z <;> simp

/-- **Proposition 3 (`\label{propPBO}`, strict Fréchet derivative)**: if `-F` and `f` are `C^1` and
bounded below, `P` satisfies `IsRegularAuxFn`, `0 < θ, μ`, `z₀` is the unique minimizer in
`regLowerSolSet f μ x₀`, `y₀` is the unique maximizer in `pessBvfsmApproxSolSet F f P θ μ x₀`, and
`⊥ < pessBvfsmApproxVal F f P θ μ x₀`, then `x ↦ (pessBvfsmApproxVal F f P θ μ x).toReal` is
strictly Fréchet differentiable at `x₀` with derivative
`∂_x F(x₀, y₀) - P'(f(x₀, y₀) - f_μ^*(x₀)) (∂_x f(x₀, y₀) - ∂_x f(x₀, z₀))`. -/
theorem hasStrictFDerivAt_pessBvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ -F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {P : ℝ → EReal} (hP : IsRegularAuxFn P) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ pessBvfsmApproxSolSet F f P θ μ x₀)
    (hy_uniq : ∀ y ∈ pessBvfsmApproxSolSet F f P θ μ x₀, y = y₀)
    (hfin : ⊥ < pessBvfsmApproxVal F f P θ μ x₀) :
    HasStrictFDerivAt (fun x : E ↦ (pessBvfsmApproxVal F f P θ μ x).toReal)
      ((fderiv ℝ F (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
        deriv (fun ω ↦ (P ω).toReal) (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          ((fderiv ℝ f (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
            (fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))) x₀ := by
  have hy₀_mem : y₀ ∈ bvfsmApproxSolSet (fun p ↦ -F p) f P θ μ x₀ := fun z ↦ by
    have hle := EReal.neg_le_neg_iff.2 (hy₀ z)
    rwa [ereal_neg_sub_sub_eq, ereal_neg_sub_sub_eq] at hle
  have hy_uniq_opt : ∀ y ∈ bvfsmApproxSolSet (fun p ↦ -F p) f P θ μ x₀, y = y₀ := by
    intro y hy
    refine hy_uniq y fun z ↦ EReal.neg_le_neg_iff.1 ?_
    have h := hy z
    rwa [← ereal_neg_sub_sub_eq, ← ereal_neg_sub_sub_eq] at h
  have hfin_opt : bvfsmApproxVal (fun p ↦ -F p) f P θ μ x₀ < ⊤ := by
    rw [← neg_pessBvfsmApproxVal, ← EReal.neg_bot]
    exact EReal.neg_lt_neg_iff.2 hfin
  have hopt := hasStrictFDerivAt_bvfsmApproxVal hF_c1.neg hf_c1 hF_bdd hf_bdd hP hθ hμ
    hz₀ hz_uniq hy₀_mem hy_uniq_opt hfin_opt
  have heq : (fun x : E ↦ (pessBvfsmApproxVal F f P θ μ x).toReal) =
      fun x : E ↦ -(bvfsmApproxVal (fun p ↦ -F p) f P θ μ x).toReal := by
    ext x
    rw [← neg_pessBvfsmApproxVal, ereal_toReal_neg, neg_neg]
  rw [heq]
  have hneg := hopt.fun_neg
  refine hneg.congr_fderiv ?_
  ext dx
  have hfderiv_neg : fderiv ℝ (fun p ↦ -F p) (x₀, y₀) = -fderiv ℝ F (x₀, y₀) :=
    fderiv_neg (x := (x₀, y₀))
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    smul_apply, sub_apply, hfderiv_neg, smul_eq_mul]
  ring

/-- **Proposition 3 (`\label{propPBO}`, Hilbert-space gradient)**: on a complete real inner
product space `E`, `x ↦ (pessBvfsmApproxVal F f P θ μ x).toReal` has gradient
`∇_x F(x₀, y₀) - P'(f(x₀, y₀) - f_μ^*(x₀)) • (∇_x f(x₀, y₀) - ∇_x f(x₀, z₀))`. -/
theorem hasGradientAt_pessBvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ -F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {P : ℝ → EReal} (hP : IsRegularAuxFn P) {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ pessBvfsmApproxSolSet F f P θ μ x₀)
    (hy_uniq : ∀ y ∈ pessBvfsmApproxSolSet F f P θ μ x₀, y = y₀)
    (hfin : ⊥ < pessBvfsmApproxVal F f P θ μ x₀) :
    HasGradientAt (fun x : E ↦ (pessBvfsmApproxVal F f P θ μ x).toReal)
      (gradient (fun u ↦ F (u, y₀)) x₀ -
        deriv (fun ω ↦ (P ω).toReal) (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          (gradient (fun u ↦ f (u, y₀)) x₀ - gradient (fun u ↦ f (u, z₀)) x₀)) x₀ := by
  have hstrict := hasStrictFDerivAt_pessBvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd hP hθ hμ
    hz₀ hz_uniq hy₀ hy_uniq hfin
  have hmap : (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ F (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
        deriv (fun ω ↦ (P ω).toReal) (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          ((fderiv ℝ f (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
            (fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))) =
      gradient (fun u ↦ F (u, y₀)) x₀ -
        deriv (fun ω ↦ (P ω).toReal) (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          (gradient (fun u ↦ f (u, y₀)) x₀ - gradient (fun u ↦ f (u, z₀)) x₀) := by
    simp only [map_sub, map_smul, toDualSymm_slice_inl' hF_c1, toDualSymm_slice_inl' hf_c1]
  rw [← hmap, hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hstrict.hasFDerivAt

private lemma bot_lt_pessBvfsmApproxVal_of_coe {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) {P : ℝ → EReal} (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {θ μ : ℝ} (hμ : 0 < μ) (x₀ : E) (z₀ : Y) {p₀ : ℝ}
    (hp₀ : (p₀ : EReal) = P (f (x₀, z₀) - (regLowerVal f μ x₀).toReal)) :
    ⊥ < pessBvfsmApproxVal F f P θ μ x₀ := by
  rw [← EReal.neg_lt_neg_iff, neg_pessBvfsmApproxVal, EReal.neg_bot]
  exact bvfsmApproxVal_lt_top_of_coe (fun p ↦ -F p) f hf_bdd hμ x₀ z₀ hp₀

/-- Specialization of Proposition 3 for any standard penalty function
`P = fun ω ↦ ρ ω σ` (`IsStdPenalty ρ`, `0 < σ`), where finiteness (`⊥ < φ^p_{μ,θ,σ}(x₀)`) holds
automatically. -/
theorem hasGradientAt_pessBvfsmApproxVal_of_isStdPenalty {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ -F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {ρ : ℝ → ℝ → EReal} (hρ : IsStdPenalty ρ) {σ θ μ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ pessBvfsmApproxSolSet F f (fun ω ↦ ρ ω σ) θ μ x₀)
    (hy_uniq : ∀ y ∈ pessBvfsmApproxSolSet F f (fun ω ↦ ρ ω σ) θ μ x₀, y = y₀) :
    HasGradientAt (fun x : E ↦ (pessBvfsmApproxVal F f (fun ω ↦ ρ ω σ) θ μ x).toReal)
      (gradient (fun u ↦ F (u, y₀)) x₀ -
        deriv (fun ω ↦ (ρ ω σ).toReal) (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          (gradient (fun u ↦ f (u, y₀)) x₀ - gradient (fun u ↦ f (u, z₀)) x₀)) x₀ := by
  have hne := (hρ σ hσ).1 (f (x₀, z₀) - (regLowerVal f μ x₀).toReal)
  exact hasGradientAt_pessBvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd (hρ.isRegularAuxFn hσ) hθ hμ
    hz₀ hz_uniq hy₀ hy_uniq
    (bot_lt_pessBvfsmApproxVal_of_coe F f hf_bdd hμ x₀ z₀ (EReal.coe_toReal hne.1 hne.2))

/-- Specialization of Proposition 3 for any modified barrier function
`modifiedBarrier ρ η σ₁` (`IsStdBarrier ρ`, `0 < η`, `0 < σ₁`), where finiteness at `z₀`
holds automatically since `f (x₀, z₀) - f_μ^*(x₀) = -(μ / 2) * ‖z₀‖ ^ 2 ≤ 0 < η`. -/
theorem hasGradientAt_pessBvfsmApproxVal_of_modifiedBarrier {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ -F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ) {η σ₁ θ μ : ℝ}
    (hη : 0 < η) (hσ₁ : 0 < σ₁) (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) (hz_uniq : ∀ y ∈ regLowerSolSet f μ x₀, y = z₀)
    (hy₀ : y₀ ∈ pessBvfsmApproxSolSet F f (modifiedBarrier ρ η σ₁) θ μ x₀)
    (hy_uniq : ∀ y ∈ pessBvfsmApproxSolSet F f (modifiedBarrier ρ η σ₁) θ μ x₀, y = y₀) :
    HasGradientAt (fun x : E ↦ (pessBvfsmApproxVal F f (modifiedBarrier ρ η σ₁) θ μ x).toReal)
      (gradient (fun u ↦ F (u, y₀)) x₀ -
        deriv (fun ω ↦ (modifiedBarrier ρ η σ₁ ω).toReal)
          (f (x₀, y₀) - (regLowerVal f μ x₀).toReal) •
          (gradient (fun u ↦ f (u, y₀)) x₀ - gradient (fun u ↦ f (u, z₀)) x₀)) x₀ :=
  hasGradientAt_pessBvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd
    (hρ.modifiedBarrier_isRegularAuxFn η hσ₁) hθ hμ hz₀ hz_uniq hy₀ hy_uniq
    (bot_lt_pessBvfsmApproxVal_of_coe F f hf_bdd hμ x₀ z₀
      (modifiedBarrier_coe_at_regSol hf_bdd hρ hη hσ₁ hμ hz₀))

end PessimisticHypergradient

end Papers.arxiv_2110_04974
