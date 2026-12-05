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
# Constrained BVFSM Hypergradient Formulas (Proposition 2)

This module formalizes the parametric differentiability and Hilbert-space hypergradient formulas for
functionally constrained bilevel optimization from Section 3.3 (Proposition 2) of Liu, Liu, Zeng,
Zhang, and Zhang (`arXiv:2110.04974v1`):

1. **Constrained inner regularized value function**:
   strict Fréchet differentiability and gradient of `constrRegLowerVal`
   (`hasStrictFDerivAt_constrRegLowerVal`, `hasGradientAt_constrRegLowerVal`).
2. **Constrained BVFSM objective (`\label{prop constrain}`, Proposition 2)**:
   strict Fréchet differentiability and gradient of `constrBvfsmApproxVal` under inequality
   constraints `H_j` and `h_{j'}` (`hasStrictFDerivAt_constrBvfsmApproxVal`,
   `hasGradientAt_constrBvfsmApproxVal`), together with the strict-feasibility specialization
   `hasGradientAt_constrBvfsmApproxVal_of_barrier_penalty` for standard barriers and penalties.

## Main declarations

- `Papers.arxiv_2110_04974.hasStrictFDerivAt_constrRegLowerVal`,
  `Papers.arxiv_2110_04974.hasGradientAt_constrRegLowerVal`,
  `Papers.arxiv_2110_04974.hasStrictFDerivAt_constrBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.hasGradientAt_constrBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.hasGradientAt_constrBvfsmApproxVal_of_barrier_penalty`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 3.3, Proposition 2: `hasStrictFDerivAt_constrRegLowerVal`
  through `hasGradientAt_constrBvfsmApproxVal_of_barrier_penalty`.

## Formalization Notes

None in this section.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2110_04974

private lemma coe_finset_sum_ereal' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma coe_sum_toReal_ereal' {K : ℕ} {g : Fin K → ℝ} {Q : Fin K → ℝ → EReal}
    (hQ : ∀ k, ((Q k (g k)).toReal : EReal) = Q k (g k)) :
    (∑ k : Fin K, Q k (g k)) = ((∑ k : Fin K, (Q k (g k)).toReal : ℝ) : EReal) := by
  rw [← coe_finset_sum_ereal']
  exact Finset.sum_congr rfl fun k _ ↦ (hQ k).symm

private lemma ereal_sum_eq_top_of_exists_eq_top' {ι : Type*} (s : Finset ι)
    {f : ι → EReal} (hf : ∀ i ∈ s, 0 ≤ f i) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ :=
  top_le_iff.1 (htop.symm.trans_le (Finset.single_le_sum hf hi₀))

private lemma slice_inl_fderiv'' {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E × Y → ℝ} (hg : ContDiff ℝ 1 g) (x₀ : E) (y₀ : Y) :
    HasFDerivAt (fun u : E ↦ g (u, y₀))
      ((fderiv ℝ g (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y)) x₀ := by
  have hinl : HasFDerivAt (fun u : E ↦ (u, y₀)) (ContinuousLinearMap.inl ℝ E Y) x₀ :=
    ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact (hg.differentiable one_ne_zero (x₀, y₀)).hasFDerivAt.comp x₀ hinl

private lemma toDualSymm_slice_inl'' {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E × Y → ℝ} (hg : ContDiff ℝ 1 g) (x₀ : E) (y₀ : Y) :
    (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ g (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y)) =
      gradient (fun u ↦ g (u, y₀)) x₀ :=
  (slice_inl_fderiv'' hg x₀ y₀).hasGradientAt.gradient.symm

section ConstrainedHypergradient

private lemma constrRegLowerVal_finite {E Y : Type*} [SeminormedAddCommGroup Y] {J' : ℕ}
    {f : E × Y → ℝ} (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {h : Fin J' → E × Y → ℝ} {P_B : ℝ → EReal} (hPB_nn : ∀ ω : ℝ, 0 ≤ P_B ω)
    {μ : ℝ} (hμ : 0 < μ) {x : E} (hfin : constrRegLowerVal f h P_B μ x < ⊤) :
    constrRegLowerVal f h P_B μ x ≠ ⊤ ∧ constrRegLowerVal f h P_B μ x ≠ ⊥ := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine ⟨hfin.ne, ne_of_gt ((EReal.bot_lt_coe (M - 1)).trans_le (le_iInf fun y ↦ ?_))⟩
  have h1 : ((M - 1 : ℝ) : EReal) ≤ (f (x, y) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith [hM (x, y)])
  have h2 : (0 : EReal) ≤ (∑ j' : Fin J', P_B (h j' (x, y))) +
      (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
    add_nonneg (Finset.sum_nonneg fun j' _ ↦ hPB_nn _)
      (EReal.coe_nonneg.2 (by positivity))
  have h3 := add_le_add h1 h2
  rw [add_zero] at h3
  exact h3.trans_eq (by simp [add_assoc])

/-- **Proposition 2 (constrained inner barrier-regularized value derivative)**: if `f` and
`h j'` are `C^1`, `f` is bounded below, `P_B` satisfies `IsRegularAuxFn`, `0 < μ`,
`constrRegLowerVal f h P_B μ x₀ < ⊤`, and `z₀` is the unique minimizer in
`constrRegLowerSolSet f h P_B μ x₀`, then `x ↦ (constrRegLowerVal f h P_B μ x).toReal` is strictly
Fréchet differentiable at `x₀` with derivative
`∂_x f(x₀, z₀) + ∑ j', P_B'(h_{j'}(x₀, z₀)) ∂_x h_{j'}(x₀, z₀)`. -/
theorem hasStrictFDerivAt_constrRegLowerVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {J' : ℕ}
    {f : E × Y → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {h : Fin J' → E × Y → ℝ} (hh_c1 : ∀ j', ContDiff ℝ 1 (h j'))
    {P_B : ℝ → EReal} (hPB : IsRegularAuxFn P_B) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : E} {z₀ : Y}
    (hz₀ : z₀ ∈ constrRegLowerSolSet f h P_B μ x₀)
    (hz_uniq : ∀ y ∈ constrRegLowerSolSet f h P_B μ x₀, y = z₀)
    (hfin : constrRegLowerVal f h P_B μ x₀ < ⊤) :
    HasStrictFDerivAt (fun x : E ↦ (constrRegLowerVal f h P_B μ x).toReal)
      ((fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
        ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
          ((fderiv ℝ (h j') (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))) x₀ := by
  have hobj : ∀ (x : E) (y : Y),
      ((f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
        (0 : EReal) + (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) =
      (f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
        (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := fun x y ↦ by
    simp
  have hfin' : (⨅ y : Y,
      ((f (x₀, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x₀, y))) +
        (0 : EReal) + (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))) < ⊤ := by
    simp_rw [hobj]
    rwa [← constrRegLowerVal_def]
  have hmain := hasStrictFDerivAt_iInf_penalized_comp (K := J')
    (F := f) hf_c1 hf_bdd (g := h) hh_c1 (Q := fun _ ↦ P_B) (fun _ ↦ hPB)
    (f := f) hf_c1 (P_f := fun _ ↦ (0 : EReal)) isRegularAuxFn_zero hμ
    (r := fun _ ↦ (0 : ℝ)) (Lr := 0) (x₀ := x₀) (r₀ := 0) rfl (hasStrictFDerivAt_const 0 x₀)
    z₀
    (fun y ↦ by
      rw [hobj, hobj]
      exact hz₀ y)
    (fun y hy ↦ hz_uniq y fun w ↦ by
      have h := hy w
      rwa [hobj, hobj] at h)
    hfin'
  have heq_fn : (fun x : E ↦ (constrRegLowerVal f h P_B μ x).toReal) =
      fun x : E ↦ (⨅ y : Y,
        ((f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
          (0 : EReal) + (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))).toReal := by
    ext x
    simp_rw [hobj]
    rfl
  rw [heq_fn]
  refine hmain.congr_fderiv ?_
  ext dx
  simp

/-- **Proposition 2 (constrained inner barrier-regularized Hilbert-space gradient)**: under the
hypotheses of `hasStrictFDerivAt_constrRegLowerVal` with complete inner product space `E`,
`x ↦ (constrRegLowerVal f h P_B μ x).toReal` has gradient
`∇_x f(x₀, z₀) + ∑ j', P_B'(h_{j'}(x₀, z₀)) • ∇_x h_{j'}(x₀, z₀)`. -/
theorem hasGradientAt_constrRegLowerVal {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {J' : ℕ}
    {f : E × Y → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {h : Fin J' → E × Y → ℝ} (hh_c1 : ∀ j', ContDiff ℝ 1 (h j'))
    {P_B : ℝ → EReal} (hPB : IsRegularAuxFn P_B) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : E} {z₀ : Y}
    (hz₀ : z₀ ∈ constrRegLowerSolSet f h P_B μ x₀)
    (hz_uniq : ∀ y ∈ constrRegLowerSolSet f h P_B μ x₀, y = z₀)
    (hfin : constrRegLowerVal f h P_B μ x₀ < ⊤) :
    HasGradientAt (fun x : E ↦ (constrRegLowerVal f h P_B μ x).toReal)
      (gradient (fun u ↦ f (u, z₀)) x₀ +
        ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
          gradient (fun u ↦ h j' (u, z₀)) x₀) x₀ := by
  have hstrict := hasStrictFDerivAt_constrRegLowerVal hf_c1 hf_bdd hh_c1 hPB hμ
    hz₀ hz_uniq hfin
  have hmap : (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
        ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
          ((fderiv ℝ (h j') (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))) =
      gradient (fun u ↦ f (u, z₀)) x₀ +
        ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
          gradient (fun u ↦ h j' (u, z₀)) x₀ := by
    simp only [map_add, map_sum, map_smul, toDualSymm_slice_inl'' hf_c1,
      fun j' ↦ toDualSymm_slice_inl'' (hh_c1 j') x₀ z₀]
  rw [← hmap, hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hstrict.hasFDerivAt

/-- **Proposition 2 (`\label{prop constrain}`, strict Fréchet derivative)**: under `C^1` and
lower-boundedness assumptions on `F, f`, `C^1` regularity on `H, h`, `IsRegularAuxFn` on
`P_B, P_H, P_h, P_f`, `0 < θ, μ`, finiteness of `constrRegLowerVal` and `constrBvfsmApproxVal` at
`x₀`, and uniqueness of inner minimizers `z₀` and `y₀`, `x ↦ (constrBvfsmApproxVal ... x).toReal`
is strictly Fréchet differentiable at `x₀`. -/
theorem hasStrictFDerivAt_constrBvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {J J' : ℕ}
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {H : Fin J → E × Y → ℝ} (hH_c1 : ∀ j, ContDiff ℝ 1 (H j))
    {h : Fin J' → E × Y → ℝ} (hh_c1 : ∀ j', ContDiff ℝ 1 (h j'))
    {P_B P_H P_h P_f : ℝ → EReal}
    (hPB : IsRegularAuxFn P_B) (hPH : IsRegularAuxFn P_H)
    (hPh : IsRegularAuxFn P_h) (hPf : IsRegularAuxFn P_f)
    {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ constrRegLowerSolSet f h P_B μ x₀)
    (hz_uniq : ∀ y ∈ constrRegLowerSolSet f h P_B μ x₀, y = z₀)
    (hfin_r : constrRegLowerVal f h P_B μ x₀ < ⊤)
    (hy₀ : y₀ ∈ constrBvfsmApproxSolSet F f H h P_B P_H P_h P_f θ μ x₀)
    (hy_uniq : ∀ y ∈ constrBvfsmApproxSolSet F f H h P_B P_H P_h P_f θ μ x₀, y = y₀)
    (hfin_v : constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x₀ < ⊤) :
    HasStrictFDerivAt (fun x : E ↦ (constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x).toReal)
      ((fderiv ℝ F (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
        (∑ j : Fin J, deriv (fun ω ↦ (P_H ω).toReal) (H j (x₀, y₀)) •
          ((fderiv ℝ (H j) (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y)) +
         ∑ j' : Fin J', deriv (fun ω ↦ (P_h ω).toReal) (h j' (x₀, y₀)) •
          ((fderiv ℝ (h j') (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y))) +
        deriv (fun ω ↦ (P_f ω).toReal)
          (f (x₀, y₀) - (constrRegLowerVal f h P_B μ x₀).toReal) •
          ((fderiv ℝ f (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
            ((fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
              ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
                ((fderiv ℝ (h j') (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))))) x₀ := by
  let r : E → ℝ := fun x ↦ (constrRegLowerVal f h P_B μ x).toReal
  let Lr : E →L[ℝ] ℝ := (fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
    ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
      ((fderiv ℝ (h j') (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))
  have hr_deriv : HasStrictFDerivAt r Lr x₀ :=
    hasStrictFDerivAt_constrRegLowerVal hf_c1 hf_bdd hh_c1 hPB hμ hz₀ hz_uniq hfin_r
  have hr_coe : ∀ᶠ x in 𝓝 x₀, (r x : EReal) = constrRegLowerVal f h P_B μ x := by
    have hlt_ev : ∀ᶠ x in 𝓝 x₀, constrRegLowerVal f h P_B μ x < ⊤ := by
      have hle_ev : ∀ᶠ x in 𝓝 x₀,
          constrRegLowerVal f h P_B μ x ≤
            ((f (x, z₀) : EReal) + (∑ j' : Fin J', P_B (h j' (x, z₀))) +
              (((μ / 2) * ‖z₀‖ ^ 2 : ℝ) : EReal)) :=
        Eventually.of_forall fun x ↦ iInf_le _ z₀
      have hz₀_lt : ((f (x₀, z₀) : EReal) + (∑ j' : Fin J', P_B (h j' (x₀, z₀))) +
          (((μ / 2) * ‖z₀‖ ^ 2 : ℝ) : EReal)) < ⊤ := by
        have heq_r : constrRegLowerVal f h P_B μ x₀ =
            (f (x₀, z₀) : EReal) + (∑ j' : Fin J', P_B (h j' (x₀, z₀))) +
              (((μ / 2) * ‖z₀‖ ^ 2 : ℝ) : EReal) :=
          le_antisymm
            (iInf_le (fun y : Y ↦ (f (x₀, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x₀, y))) +
              (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) z₀)
            (le_iInf fun y ↦ hz₀ y)
        exact heq_r ▸ hfin_r
      have hj_dom : ∀ j', h j' (x₀, z₀) ∈ {ω : ℝ | P_B ω < ⊤} := by
        intro j'
        by_contra hnot
        have htop : P_B (h j' (x₀, z₀)) = ⊤ := top_le_iff.1 (not_lt.1 hnot)
        have hsum_top : (∑ k : Fin J', P_B (h k (x₀, z₀))) = ⊤ :=
          ereal_sum_eq_top_of_exists_eq_top' Finset.univ (fun k _ ↦ hPB.2.1 _)
            (Finset.mem_univ j') htop
        have hall_top : ((f (x₀, z₀) : EReal) + (∑ k : Fin J', P_B (h k (x₀, z₀))) +
            (((μ / 2) * ‖z₀‖ ^ 2 : ℝ) : EReal)) = ⊤ := by
          rw [hsum_top, EReal.coe_add_top, EReal.top_add_coe]
        exact lt_irrefl ⊤ (hall_top ▸ hz₀_lt)
      have hj_ev : ∀ᶠ x in 𝓝 x₀, ∀ j' : Fin J', h j' (x, z₀) ∈ {ω : ℝ | P_B ω < ⊤} := by
        rw [eventually_all]
        intro j'
        have hcont : Continuous (fun x : E ↦ h j' (x, z₀)) :=
          (hh_c1 j').continuous.comp (continuous_id.prodMk continuous_const)
        exact hcont.continuousAt.preimage_mem_nhds (hPB.1.mem_nhds (hj_dom j'))
      filter_upwards [hle_ev, hj_ev] with x hx_le hx_j
      refine hx_le.trans_lt ?_
      have hQ_coe : ∀ j', ((P_B (h j' (x, z₀))).toReal : EReal) = P_B (h j' (x, z₀)) :=
        fun j' ↦ EReal.coe_toReal (hx_j j').ne
          (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hPB.2.1 _)))
      have hsum_coe : (∑ j' : Fin J', P_B (h j' (x, z₀))) =
          ((∑ j' : Fin J', (P_B (h j' (x, z₀))).toReal : ℝ) : EReal) :=
        coe_sum_toReal_ereal' hQ_coe
      rw [hsum_coe, ← EReal.coe_add, ← EReal.coe_add]
      exact EReal.coe_lt_top _
    filter_upwards [hlt_ev] with x hx
    have hfin_x := constrRegLowerVal_finite hf_bdd hPB.2.1 hμ hx
    exact EReal.coe_toReal hfin_x.1 hfin_x.2
  let g : Fin (J + J') → E × Y → ℝ := fun k p ↦ Fin.addCases H h k p
  let Q : Fin (J + J') → ℝ → EReal := fun k ω ↦ Fin.addCases (fun _ ↦ P_H) (fun _ ↦ P_h) k ω
  have hg_c1 : ∀ k : Fin (J + J'), ContDiff ℝ 1 (g k) := fun k ↦ by
    cases k using Fin.addCases with
    | left j => simpa [g] using hH_c1 j
    | right j' => simpa [g] using hh_c1 j'
  have hQ_reg : ∀ k : Fin (J + J'), IsRegularAuxFn (Q k) := fun k ↦ by
    cases k using Fin.addCases with
    | left j => simpa [Q] using hPH
    | right j' => simpa [Q] using hPh
  have hsum_eq : ∀ x y,
      (∑ k : Fin (J + J'), Q k (g k (x, y))) =
        (∑ j : Fin J, P_H (H j (x, y))) + (∑ j' : Fin J', P_h (h j' (x, y))) := by
    intro x y
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simp [g, Q]
    · simp [g, Q]
  have hobj_x₀ : ∀ y : Y,
      ((F (x₀, y) : EReal) + (∑ k : Fin (J + J'), Q k (g k (x₀, y))) +
        P_f (f (x₀, y) - r x₀) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) =
      ((F (x₀, y) : EReal) + (∑ j : Fin J, P_H (H j (x₀, y))) +
        (∑ j' : Fin J', P_h (h j' (x₀, y))) +
        erealLift P_f ((f (x₀, y) : EReal) - constrRegLowerVal f h P_B μ x₀) +
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) := by
    intro y
    rw [← hr_coe.self_of_nhds, erealLift_coe_sub_coe, hsum_eq x₀ y]
    simp only [add_assoc]
  have hmain := hasStrictFDerivAt_iInf_penalized_comp (K := J + J')
    (F := F) hF_c1 hF_bdd (g := g) hg_c1 (Q := Q) hQ_reg
    (f := f) hf_c1 (P_f := P_f) hPf hθ (r := r) (Lr := Lr) (x₀ := x₀) (r₀ := r x₀)
    rfl hr_deriv y₀
    (fun y ↦ by rw [hobj_x₀ y₀, hobj_x₀ y]; exact hy₀ y)
    (fun y hy ↦ hy_uniq y fun w ↦ by rw [← hobj_x₀ y, ← hobj_x₀ w]; exact hy w)
    (by simp_rw [hobj_x₀, ← constrBvfsmApproxVal_def]; exact hfin_v)
  have hfn_ev :
      (fun x : E ↦ (⨅ y : Y,
        ((F (x, y) : EReal) + (∑ k : Fin (J + J'), Q k (g k (x, y))) +
          P_f (f (x, y) - r x) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))).toReal) =ᶠ[𝓝 x₀]
      fun x : E ↦ (constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x).toReal := by
    filter_upwards [hr_coe] with x hx
    congr 1
    rw [constrBvfsmApproxVal_def]
    refine iInf_congr fun y ↦ ?_
    rw [← hx, erealLift_coe_sub_coe, hsum_eq x y]
    simp only [add_assoc]
  have hmain2 := hmain.congr_of_eventuallyEq hfn_ev
  refine hmain2.congr_fderiv ?_
  ext dx
  dsimp only [Lr, r]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    smul_apply, sub_apply, sum_apply, smul_eq_mul]
  have hsum_deriv :
      (∑ k : Fin (J + J'), deriv (fun ω ↦ (Q k ω).toReal) (g k (x₀, y₀)) *
        fderiv ℝ (g k) (x₀, y₀) (dx, 0)) =
      (∑ j : Fin J, deriv (fun ω ↦ (P_H ω).toReal) (H j (x₀, y₀)) *
        fderiv ℝ (H j) (x₀, y₀) (dx, 0)) +
      (∑ j' : Fin J', deriv (fun ω ↦ (P_h ω).toReal) (h j' (x₀, y₀)) *
        fderiv ℝ (h j') (x₀, y₀) (dx, 0)) := by
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simp [g, Q]
    · simp [g, Q]
  rw [hsum_deriv]

/-- **Proposition 2 (`\label{prop constrain}`, Hilbert-space gradient)**: on a complete real
inner product space `E`, `x ↦ (constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x).toReal` has
gradient at `x₀` matching Proposition 2 of `arXiv:2110.04974v1`. -/
theorem hasGradientAt_constrBvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {J J' : ℕ}
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {H : Fin J → E × Y → ℝ} (hH_c1 : ∀ j, ContDiff ℝ 1 (H j))
    {h : Fin J' → E × Y → ℝ} (hh_c1 : ∀ j', ContDiff ℝ 1 (h j'))
    {P_B P_H P_h P_f : ℝ → EReal}
    (hPB : IsRegularAuxFn P_B) (hPH : IsRegularAuxFn P_H)
    (hPh : IsRegularAuxFn P_h) (hPf : IsRegularAuxFn P_f)
    {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hz₀ : z₀ ∈ constrRegLowerSolSet f h P_B μ x₀)
    (hz_uniq : ∀ y ∈ constrRegLowerSolSet f h P_B μ x₀, y = z₀)
    (hfin_r : constrRegLowerVal f h P_B μ x₀ < ⊤)
    (hy₀ : y₀ ∈ constrBvfsmApproxSolSet F f H h P_B P_H P_h P_f θ μ x₀)
    (hy_uniq : ∀ y ∈ constrBvfsmApproxSolSet F f H h P_B P_H P_h P_f θ μ x₀, y = y₀)
    (hfin_v : constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x₀ < ⊤) :
    HasGradientAt (fun x : E ↦ (constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x).toReal)
      (gradient (fun u ↦ F (u, y₀)) x₀ +
        (∑ j : Fin J, deriv (fun ω ↦ (P_H ω).toReal) (H j (x₀, y₀)) •
          gradient (fun u ↦ H j (u, y₀)) x₀ +
         ∑ j' : Fin J', deriv (fun ω ↦ (P_h ω).toReal) (h j' (x₀, y₀)) •
          gradient (fun u ↦ h j' (u, y₀)) x₀) +
        deriv (fun ω ↦ (P_f ω).toReal)
          (f (x₀, y₀) - (constrRegLowerVal f h P_B μ x₀).toReal) •
          (gradient (fun u ↦ f (u, y₀)) x₀ -
            (gradient (fun u ↦ f (u, z₀)) x₀ +
              ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
                gradient (fun u ↦ h j' (u, z₀)) x₀))) x₀ := by
  have hstrict := hasStrictFDerivAt_constrBvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd
    hH_c1 hh_c1 hPB hPH hPh hPf hθ hμ hz₀ hz_uniq hfin_r hy₀ hy_uniq hfin_v
  have hmap : (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ F (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
        (∑ j : Fin J, deriv (fun ω ↦ (P_H ω).toReal) (H j (x₀, y₀)) •
          ((fderiv ℝ (H j) (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y)) +
         ∑ j' : Fin J', deriv (fun ω ↦ (P_h ω).toReal) (h j' (x₀, y₀)) •
          ((fderiv ℝ (h j') (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y))) +
        deriv (fun ω ↦ (P_f ω).toReal)
          (f (x₀, y₀) - (constrRegLowerVal f h P_B μ x₀).toReal) •
          ((fderiv ℝ f (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) -
            ((fderiv ℝ f (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
              ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
                ((fderiv ℝ (h j') (x₀, z₀)).comp (ContinuousLinearMap.inl ℝ E Y))))) =
      gradient (fun u ↦ F (u, y₀)) x₀ +
        (∑ j : Fin J, deriv (fun ω ↦ (P_H ω).toReal) (H j (x₀, y₀)) •
          gradient (fun u ↦ H j (u, y₀)) x₀ +
         ∑ j' : Fin J', deriv (fun ω ↦ (P_h ω).toReal) (h j' (x₀, y₀)) •
          gradient (fun u ↦ h j' (u, y₀)) x₀) +
        deriv (fun ω ↦ (P_f ω).toReal)
          (f (x₀, y₀) - (constrRegLowerVal f h P_B μ x₀).toReal) •
          (gradient (fun u ↦ f (u, y₀)) x₀ -
            (gradient (fun u ↦ f (u, z₀)) x₀ +
              ∑ j' : Fin J', deriv (fun ω ↦ (P_B ω).toReal) (h j' (x₀, z₀)) •
                gradient (fun u ↦ h j' (u, z₀)) x₀)) := by
    simp only [map_add, map_sub, map_sum, map_smul, toDualSymm_slice_inl'' hF_c1,
      toDualSymm_slice_inl'' hf_c1, fun j ↦ toDualSymm_slice_inl'' (hH_c1 j) x₀ y₀,
      fun j' ↦ toDualSymm_slice_inl'' (hh_c1 j') x₀ y₀,
      fun j' ↦ toDualSymm_slice_inl'' (hh_c1 j') x₀ z₀]
  rw [← hmap, hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hstrict.hasFDerivAt

/-- Specialization of Proposition 2 for a standard barrier `ρ_B`
on lower-level constraints under strict lower-level feasibility `∃ y, ∀ j', h j' (x₀, y) < 0`
and standard penalty functions `ρ_H, ρ_h, ρ_f`, where both finiteness conditions hold
automatically. -/
theorem hasGradientAt_constrBvfsmApproxVal_of_barrier_penalty {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {J J' : ℕ}
    {F f : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {H : Fin J → E × Y → ℝ} (hH_c1 : ∀ j, ContDiff ℝ 1 (H j))
    {h : Fin J' → E × Y → ℝ} (hh_c1 : ∀ j', ContDiff ℝ 1 (h j'))
    {ρ_B ρ_H ρ_h ρ_f : ℝ → ℝ → EReal}
    (hB : IsStdBarrier ρ_B) (hH : IsStdPenalty ρ_H)
    (hh : IsStdPenalty ρ_h) (hf : IsStdPenalty ρ_f)
    {σ_B σ_H σ_h σ_f θ μ : ℝ}
    (hσB : 0 < σ_B) (hσH : 0 < σ_H) (hσh : 0 < σ_h) (hσf : 0 < σ_f)
    (hθ : 0 < θ) (hμ : 0 < μ)
    {x₀ : E} {z₀ y₀ : Y}
    (hstrict_feas : ∃ y : Y, ∀ j', h j' (x₀, y) < 0)
    (hz₀ : z₀ ∈ constrRegLowerSolSet f h (fun ω ↦ ρ_B ω σ_B) μ x₀)
    (hz_uniq : ∀ y ∈ constrRegLowerSolSet f h (fun ω ↦ ρ_B ω σ_B) μ x₀, y = z₀)
    (hy₀ : y₀ ∈ constrBvfsmApproxSolSet F f H h (fun ω ↦ ρ_B ω σ_B)
      (fun ω ↦ ρ_H ω σ_H) (fun ω ↦ ρ_h ω σ_h) (fun ω ↦ ρ_f ω σ_f) θ μ x₀)
    (hy_uniq : ∀ y ∈ constrBvfsmApproxSolSet F f H h (fun ω ↦ ρ_B ω σ_B)
      (fun ω ↦ ρ_H ω σ_H) (fun ω ↦ ρ_h ω σ_h) (fun ω ↦ ρ_f ω σ_f) θ μ x₀, y = y₀) :
    HasGradientAt (fun x : E ↦ (constrBvfsmApproxVal F f H h (fun ω ↦ ρ_B ω σ_B)
      (fun ω ↦ ρ_H ω σ_H) (fun ω ↦ ρ_h ω σ_h) (fun ω ↦ ρ_f ω σ_f) θ μ x).toReal)
      (gradient (fun u ↦ F (u, y₀)) x₀ +
        (∑ j : Fin J, deriv (fun ω ↦ (ρ_H ω σ_H).toReal) (H j (x₀, y₀)) •
          gradient (fun u ↦ H j (u, y₀)) x₀ +
         ∑ j' : Fin J', deriv (fun ω ↦ (ρ_h ω σ_h).toReal) (h j' (x₀, y₀)) •
          gradient (fun u ↦ h j' (u, y₀)) x₀) +
        deriv (fun ω ↦ (ρ_f ω σ_f).toReal)
          (f (x₀, y₀) - (constrRegLowerVal f h (fun ω ↦ ρ_B ω σ_B) μ x₀).toReal) •
          (gradient (fun u ↦ f (u, y₀)) x₀ -
            (gradient (fun u ↦ f (u, z₀)) x₀ +
              ∑ j' : Fin J', deriv (fun ω ↦ (ρ_B ω σ_B).toReal) (h j' (x₀, z₀)) •
                gradient (fun u ↦ h j' (u, z₀)) x₀))) x₀ := by
  obtain ⟨y_s, hy_s⟩ := hstrict_feas
  have hfin_r : constrRegLowerVal f h (fun ω ↦ ρ_B ω σ_B) μ x₀ < ⊤ := by
    have hle := iInf_le (fun y : Y ↦ (f (x₀, y) : EReal) +
      (∑ j' : Fin J', ρ_B (h j' (x₀, y)) σ_B) + (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) y_s
    have hB_coe : ∀ j', (((ρ_B (h j' (x₀, y_s)) σ_B).toReal : ℝ) : EReal) =
        ρ_B (h j' (x₀, y_s)) σ_B := fun j' ↦
      EReal.coe_toReal ((hB σ_B hσB).1 _ (hy_s j')).1 ((hB σ_B hσB).1 _ (hy_s j')).2
    have hsum_coe : (∑ j' : Fin J', ρ_B (h j' (x₀, y_s)) σ_B) =
        ((∑ j' : Fin J', (ρ_B (h j' (x₀, y_s)) σ_B).toReal : ℝ) : EReal) :=
      coe_sum_toReal_ereal' hB_coe
    rw [constrRegLowerVal_def]
    refine hle.trans_lt ?_
    rw [hsum_coe, ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  have hfin_v : constrBvfsmApproxVal F f H h (fun ω ↦ ρ_B ω σ_B)
      (fun ω ↦ ρ_H ω σ_H) (fun ω ↦ ρ_h ω σ_h) (fun ω ↦ ρ_f ω σ_f) θ μ x₀ < ⊤ := by
    have hr_fin := constrRegLowerVal_finite hf_bdd (hB.nonneg hσB) hμ hfin_r
    have hr_coe : ((constrRegLowerVal f h (fun ω ↦ ρ_B ω σ_B) μ x₀).toReal : EReal) =
        constrRegLowerVal f h (fun ω ↦ ρ_B ω σ_B) μ x₀ :=
      EReal.coe_toReal hr_fin.1 hr_fin.2
    have hH_coe : ∀ j, (((ρ_H (H j (x₀, z₀)) σ_H).toReal : ℝ) : EReal) =
        ρ_H (H j (x₀, z₀)) σ_H := fun j ↦
      EReal.coe_toReal ((hH σ_H hσH).1 _).1 ((hH σ_H hσH).1 _).2
    have hh_coe : ∀ j', (((ρ_h (h j' (x₀, z₀)) σ_h).toReal : ℝ) : EReal) =
        ρ_h (h j' (x₀, z₀)) σ_h := fun j' ↦
      EReal.coe_toReal ((hh σ_h hσh).1 _).1 ((hh σ_h hσh).1 _).2
    have hf_coe : (((ρ_f (f (x₀, z₀) -
        (constrRegLowerVal f h (fun ω ↦ ρ_B ω σ_B) μ x₀).toReal) σ_f).toReal : ℝ) : EReal) =
        ρ_f (f (x₀, z₀) - (constrRegLowerVal f h (fun ω ↦ ρ_B ω σ_B) μ x₀).toReal) σ_f :=
      EReal.coe_toReal ((hf σ_f hσf).1 _).1 ((hf σ_f hσf).1 _).2
    have hsumH : (∑ j : Fin J, ρ_H (H j (x₀, z₀)) σ_H) =
        ((∑ j : Fin J, (ρ_H (H j (x₀, z₀)) σ_H).toReal : ℝ) : EReal) :=
      coe_sum_toReal_ereal' hH_coe
    have hsumh : (∑ j' : Fin J', ρ_h (h j' (x₀, z₀)) σ_h) =
        ((∑ j' : Fin J', (ρ_h (h j' (x₀, z₀)) σ_h).toReal : ℝ) : EReal) :=
      coe_sum_toReal_ereal' hh_coe
    have hle := iInf_le (fun y : Y ↦ (F (x₀, y) : EReal) +
      (∑ j : Fin J, ρ_H (H j (x₀, y)) σ_H) +
      (∑ j' : Fin J', ρ_h (h j' (x₀, y)) σ_h) +
      erealLift (fun ω ↦ ρ_f ω σ_f)
        ((f (x₀, y) : EReal) - constrRegLowerVal f h (fun ω ↦ ρ_B ω σ_B) μ x₀) +
      (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) z₀
    rw [constrBvfsmApproxVal_def]
    refine hle.trans_lt ?_
    rw [← hr_coe, erealLift_coe_sub_coe, hsumH, hsumh, ← hf_coe,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  exact hasGradientAt_constrBvfsmApproxVal hF_c1 hf_c1 hF_bdd hf_bdd hH_c1 hh_c1
    (hB.isRegularAuxFn hσB) (hH.isRegularAuxFn hσH) (hh.isRegularAuxFn hσh)
    (hf.isRegularAuxFn hσf) hθ hμ hz₀ hz_uniq hfin_r hy₀ hy_uniq hfin_v

end ConstrainedHypergradient

end Papers.arxiv_2110_04974
