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

public import Papers.arxiv_2110_04974.ConvergenceBounds

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Global Sequential Convergence for Optimistic and Pessimistic BLO

This module formalizes the main global convergence theorems (Theorem 1 and Corollary 1) from
Section 4.1 of Liu, Liu, Zeng, Zhang, and Zhang (`arXiv:2110.04974v1`), building on
`Papers.arxiv_2110_04974.SequentialSchedules` and
`Papers.arxiv_2110_04974.ConvergenceBounds`:

1. **Optimistic BVFSM epiconvergence and global convergence (`\label{thm}`, Theorem 1)**:
   - `epiconverges_constrBvfsmApproxVal`, `epiconverges_constrBvfsmApproxVal_of_finOne`,
     `limsup_iInf_constrBvfsmApproxVal_le`,
     `isMinOn_and_tendsto_constrOptBilevelVal_of_subseq_tendsto`,
     `exists_subseq_tendsto_isMinOn_constrOptBilevelVal`,
     `isMinOn_and_tendsto_constrOptBilevelVal_of_finOne`, and `epiconverges_bvfsmApproxVal`.
2. **Pessimistic BLO convergence (`\label{corollary}`, Corollary 1)**:
   - `tendstoHypoOn_pessBvfsmApproxVal`, `limsup_iInf_pessBvfsmApproxVal_le`,
     `isMinOn_and_tendsto_pessBilevelVal_of_subseq_tendsto_of_lsc`, and
     `isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet`.

## Main declarations

- `Papers.arxiv_2110_04974.epiconverges_constrBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.epiconverges_constrBvfsmApproxVal_of_finOne`,
  `Papers.arxiv_2110_04974.limsup_iInf_constrBvfsmApproxVal_le`,
  `Papers.arxiv_2110_04974.isMinOn_and_tendsto_constrOptBilevelVal_of_subseq_tendsto`,
  `Papers.arxiv_2110_04974.exists_subseq_tendsto_isMinOn_constrOptBilevelVal`,
  `Papers.arxiv_2110_04974.isMinOn_and_tendsto_constrOptBilevelVal_of_finOne`,
  `Papers.arxiv_2110_04974.epiconverges_bvfsmApproxVal`.
- `Papers.arxiv_2110_04974.tendstoHypoOn_pessBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.limsup_iInf_pessBvfsmApproxVal_le`,
  `Papers.arxiv_2110_04974.isMinOn_and_tendsto_pessBilevelVal_of_subseq_tendsto_of_lsc`,
  `Papers.arxiv_2110_04974.isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 4.1:
  - Theorem 1: `epiconverges_constrBvfsmApproxVal` through
    `epiconverges_bvfsmApproxVal`.
  - Corollary 1: `tendstoHypoOn_pessBvfsmApproxVal` through
    `isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet`.

## Formalization Notes

See `README.md#formalization-notes` for details on the multi-constraint (`J' ≥ 2`) strict
feasibility condition in Theorem 1 and the lower-semicontinuity / bounded-maximizer condition in
Corollary 1.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel

namespace Papers.arxiv_2110_04974

section ERealConvergenceHelpers

private lemma ereal_sub_le_zero_of_coe_le' {r : ℝ} {v : EReal} (h : (r : EReal) ≤ v) :
    (r : EReal) - v ≤ 0 := by
  induction v with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe r) h)
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_nonpos]
    exact sub_nonpos.2 (EReal.coe_le_coe_iff.1 h)
  | top => simp [sub_eq_add_neg]

private lemma tendsto_nonneg_ereal_toReal_zero {g : ℕ → EReal}
    (hnn : ∀ k : ℕ, 0 ≤ g k) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k ↦ (g k).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.1 hg).2 (ε : EReal) (EReal.coe_pos.2 hε)] with k hk
  have hreal_lt : (g k).toReal < ε := by
    induction hgk : g k with
    | bot => simpa [hgk] using hε
    | coe r => rw [hgk, EReal.coe_lt_coe_iff] at hk; simpa [hgk] using hk
    | top => rw [hgk] at hk; exact False.elim (not_top_lt hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (EReal.toReal_nonneg (hnn k))]
  exact hreal_lt

end ERealConvergenceHelpers

section OptimisticMainTheorem

/-- **Theorem 1 (`\label{thm}`, Part 1 — Epiconvergence, general `J, J'`)**: on a closed set
`X : Set E`, under `BilevelAssumptions F f H h X` and strict lower-level feasibility approximation
on `X`, the indicator-extended BVFSM approximations `indicatorExtend (φ_k k) X` epiconverge
(`Epiconverges` / `TauCeti.TendstoGamma`) to `indicatorExtend (constrOptBilevelVal F f H h) X`. -/
theorem epiconverges_constrBvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J J' : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    {X : Set E} (hX : IsClosed X) (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    (hstrict : ∀ x ∈ X, ∀ y ∈ constrLowerFeasSet h x, ∀ ε > 0,
      ∃ z : Y, (∀ j' : Fin J', h j' (x, z) < 0) ∧ ‖z - y‖ < ε) :
    Epiconverges
      (fun k ↦ indicatorExtend
        (constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k) (θ k) (μ k)) X)
      (indicatorExtend (constrOptBilevelVal F f H h) X) := by
  rw [epiconverges_iff_tendstoGamma]
  refine tendstoGamma_indicatorExtend_of_pointwise_limsup hX ?_ ?_
  · intro x hx u hu huX
    exact le_liminf_constrBvfsmApproxVal hass hP_B hP_H hP_h hP_f hθ_nn hμ_lim hx huX hu
      (hstrict x hx)
  · intro x _
    exact limsup_constrBvfsmApproxVal_le F f H h hP_B hP_H hP_h hP_f hθ_lim hμ_nn x

/-- **Theorem 1 (`\label{thm}`, Part 1 — Epiconvergence, `J' = 1`)**: for a single lower-level
constraint (`J' = 1`), epiconvergence holds unconditionally from `BilevelAssumptions F f H h X`. -/
theorem epiconverges_constrBvfsmApproxVal_of_finOne {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin 1 → E × Y → ℝ}
    {X : Set E} (hX : IsClosed X) (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0)) :
    Epiconverges
      (fun k ↦ indicatorExtend
        (constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k) (θ k) (μ k)) X)
      (indicatorExtend (constrOptBilevelVal F f H h) X) := by
  rcases hass with ⟨hne, hF, hf, hH, hh, hF_lb, hnonmin⟩
  rw [epiconverges_iff_tendstoGamma]
  refine tendstoGamma_indicatorExtend_of_pointwise_limsup hX ?_ ?_
  · intro x hx u hu huX
    exact le_liminf_constrBvfsmApproxVal_of_finOne ⟨hne, hF, hf, hH, hh, hF_lb, hnonmin⟩
      hP_B hP_H hP_h hP_f hθ_nn hμ_lim hx huX hu
  · intro x _
    exact limsup_constrBvfsmApproxVal_le F f H h hP_B hP_H hP_h hP_f hθ_lim hμ_nn x

/-- **Theorem 1 (`\label{thm}`, Part 2 — Optimal value upper semicontinuity)**:
`limsup_{k → ∞} (inf_{x ∈ X} φ_k(x)) ≤ inf_{x ∈ X} φ(x)`. -/
theorem limsup_iInf_constrBvfsmApproxVal_le {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J J' : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    {X : Set E} (hX : IsClosed X) (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    (hstrict : ∀ x ∈ X, ∀ y ∈ constrLowerFeasSet h x, ∀ ε > 0,
      ∃ z : Y, (∀ j' : Fin J', h j' (x, z) < 0) ∧ ‖z - y‖ < ε) :
    limsup (fun k ↦ ⨅ x ∈ X,
      constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k) (θ k) (μ k) x) atTop ≤
      ⨅ x ∈ X, constrOptBilevelVal F f H h x :=
  limsup_iInf_le_of_tendstoGamma_indicatorExtend
    ((epiconverges_iff_tendstoGamma _ _).1
      (epiconverges_constrBvfsmApproxVal hX hass hP_B hP_H hP_h hP_f hθ_nn hθ_lim
        hμ_nn hμ_lim hstrict))

private lemma isMinOn_and_tendsto_of_epi {E : Type*} [TopologicalSpace E]
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (hepi : Epiconverges (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xTilde : E}
    (hmin : ∀ l : ℕ, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xTilde)) :
    xTilde ∈ X ∧ IsMinOn φ X xTilde ∧
      Tendsto (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) := by
  have hGamma := (epiconverges_iff_tendstoGamma _ _).1 hepi
  obtain ⟨hxTilde, hminTilde⟩ :=
    isMinOn_of_subseq_tendsto_of_tendstoGamma_indicatorExtend hX hGamma hψ hmin hx
  exact ⟨hxTilde, hminTilde,
    tendsto_iInf_of_subseq_tendsto_of_tendstoGamma_indicatorExtend hX hGamma hψ hmin hx⟩

/-- **Theorem 1 (`\label{thm}`, Part 2 — Subsequential minimizer and optimal-value convergence)**:
if `x_seq l ∈ argmin_{x ∈ X} φ_{ψ l}(x)` along `ψ l → ∞` and `x_seq l → xTilde`, then
`xTilde ∈ argmin_{x ∈ X} φ(x)` and
`Tendsto (fun l ↦ ⨅ x ∈ X, φ_{ψ l}(x)) atTop (𝓝 (⨅ x ∈ X, φ(x)))`. -/
theorem isMinOn_and_tendsto_constrOptBilevelVal_of_subseq_tendsto {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J J' : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    {X : Set E} (hX : IsClosed X) (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    (hstrict : ∀ x ∈ X, ∀ y ∈ constrLowerFeasSet h x, ∀ ε > 0,
      ∃ z : Y, (∀ j' : Fin J', h j' (x, z) < 0) ∧ ‖z - y‖ < ε)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xTilde : E}
    (hmin : ∀ l : ℕ, x_seq l ∈ X ∧
      IsMinOn (constrBvfsmApproxVal F f H h (P_B (ψ l)) (P_H (ψ l)) (P_h (ψ l)) (P_f (ψ l))
        (θ (ψ l)) (μ (ψ l))) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xTilde)) :
    xTilde ∈ X ∧ IsMinOn (constrOptBilevelVal F f H h) X xTilde ∧
      Tendsto (fun l ↦ ⨅ x ∈ X,
        constrBvfsmApproxVal F f H h (P_B (ψ l)) (P_H (ψ l)) (P_h (ψ l)) (P_f (ψ l))
          (θ (ψ l)) (μ (ψ l)) x) atTop (𝓝 (⨅ x ∈ X, constrOptBilevelVal F f H h x)) :=
  isMinOn_and_tendsto_of_epi hX
    (epiconverges_constrBvfsmApproxVal hX hass hP_B hP_H hP_h hP_f
      hθ_nn hθ_lim hμ_nn hμ_lim hstrict)
    hψ hmin hx

/-- **Theorem 1 (`\label{thm}`, Part 2 — Compact-domain subsequence extraction)**: when `X` is
compact and every BVFSM subproblem attains its minimum on `X`, a subsequence extracts a global
constrained minimizer `xTilde ∈ X` of `constrOptBilevelVal F f H h` and achieves optimal-value
convergence. -/
theorem exists_subseq_tendsto_isMinOn_constrOptBilevelVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J J' : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    {X : Set E} (hX_comp : IsCompact X) (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    (hstrict : ∀ x ∈ X, ∀ y ∈ constrLowerFeasSet h x, ∀ ε > 0,
      ∃ z : Y, (∀ j' : Fin J', h j' (x, z) < 0) ∧ ‖z - y‖ < ε)
    (hmin : ∀ k : ℕ, ∃ x ∈ X,
      IsMinOn (constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k)
        (θ k) (μ k)) X x) :
    ∃ (ψ : ℕ → ℕ) (xTilde : E), StrictMono ψ ∧ xTilde ∈ X ∧
      IsMinOn (constrOptBilevelVal F f H h) X xTilde ∧
      Tendsto (fun l ↦ ⨅ x ∈ X,
        constrBvfsmApproxVal F f H h (P_B (ψ l)) (P_H (ψ l)) (P_h (ψ l)) (P_f (ψ l))
          (θ (ψ l)) (μ (ψ l)) x) atTop (𝓝 (⨅ x ∈ X, constrOptBilevelVal F f H h x)) :=
  exists_subseq_tendsto_isMinOn_of_isCompact_of_tendstoGamma_indicatorExtend hX_comp
    ((epiconverges_iff_tendstoGamma _ _).1
      (epiconverges_constrBvfsmApproxVal hX_comp.isClosed hass hP_B hP_H hP_h hP_f hθ_nn hθ_lim
        hμ_nn hμ_lim hstrict))
    hmin

/-- **Theorem 1 (`\label{thm}`, single lower-level constraint `J' = 1` minimizer and optimal-value
convergence)**: under `BilevelAssumptions F f H h X` alone, every limit point `xTilde` of
constrained minimizers `x_seq l` of `φ_{ψ l}` on `X` minimizes `φ` on `X` and achieves optimal-value
convergence. -/
theorem isMinOn_and_tendsto_constrOptBilevelVal_of_finOne {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin 1 → E × Y → ℝ}
    {X : Set E} (hX : IsClosed X) (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xTilde : E}
    (hmin : ∀ l : ℕ, x_seq l ∈ X ∧
      IsMinOn (constrBvfsmApproxVal F f H h (P_B (ψ l)) (P_H (ψ l)) (P_h (ψ l)) (P_f (ψ l))
        (θ (ψ l)) (μ (ψ l))) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xTilde)) :
    xTilde ∈ X ∧ IsMinOn (constrOptBilevelVal F f H h) X xTilde ∧
      Tendsto (fun l ↦ ⨅ x ∈ X,
        constrBvfsmApproxVal F f H h (P_B (ψ l)) (P_H (ψ l)) (P_h (ψ l)) (P_f (ψ l))
          (θ (ψ l)) (μ (ψ l)) x) atTop (𝓝 (⨅ x ∈ X, constrOptBilevelVal F f H h x)) :=
  isMinOn_and_tendsto_of_epi hX
    (epiconverges_constrBvfsmApproxVal_of_finOne hX hass hP_B hP_H hP_h hP_f
      hθ_nn hθ_lim hμ_nn hμ_lim)
    hψ hmin hx

/-- **Theorem 1 (`\label{thm}`, unconstrained `J = J' = 0` specialization)**: epiconvergence
for unconstrained optimistic BVFSM without any functional constraint hypotheses. -/
theorem epiconverges_bvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} {X : Set E} (hX : IsClosed X)
    (hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty)
    (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (F p : EReal)) X)
    {P_f : ℕ → ℝ → EReal} (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0)) :
    Epiconverges
      (fun k ↦ indicatorExtend (bvfsmApproxVal F f (P_f k) (θ k) (μ k)) X)
      (indicatorExtend (optBilevelVal F f) X) := by
  have hass : BilevelAssumptions F f Fin.elim0 Fin.elim0 X :=
    ⟨fun x hx ↦ by simpa using hne x hx, hF_c1, hf_c1,
      fun j ↦ Fin.elim0 j, fun j' ↦ Fin.elim0 j', hF_lb, fun j' ↦ Fin.elim0 j'⟩
  have hB : IsSeqBarrier (fun (k : ℕ) ω ↦ invBarrier ω (1 / ((k : ℝ) + 1))) :=
    isStdBarrier_invBarrier.isSeqBarrier
      (fun k : ℕ ↦ by positivity : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hQ : IsSeqPenaltyOrModifiedBarrier (fun (k : ℕ) ω ↦ quadPenalty ω (1 / ((k : ℝ) + 1))) :=
    isStdPenalty_quadPenalty.isSeqPenaltyOrModifiedBarrier
      (fun k : ℕ ↦ by positivity : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hfn : ∀ k : ℕ,
      constrBvfsmApproxVal F f Fin.elim0 Fin.elim0 (fun ω ↦ invBarrier ω (1 / ((k : ℝ) + 1)))
        (fun ω ↦ quadPenalty ω (1 / ((k : ℝ) + 1))) (fun ω ↦ quadPenalty ω (1 / ((k : ℝ) + 1)))
        (P_f k) (θ k) (μ k) = bvfsmApproxVal F f (P_f k) (θ k) (μ k) :=
    fun k ↦ funext fun x ↦ constrBvfsmApproxVal_zero_zero _ _ _ _ _ _ _ _ _ _ x
  have hopt : constrOptBilevelVal F f Fin.elim0 Fin.elim0 = optBilevelVal F f :=
    funext fun x ↦ constrOptBilevelVal_zero_zero _ _ _ _ x
  have hepi := epiconverges_constrBvfsmApproxVal hX hass hB hQ hQ hP_f
    hθ_nn hθ_lim hμ_nn hμ_lim (fun x _ y _ ε hε ↦ ⟨y, fun j' ↦ Fin.elim0 j', by simp [hε]⟩)
  simp only [hfn, hopt] at hepi
  exact hepi

end OptimisticMainTheorem

section PessimisticMainCorollary

private lemma coe_le_pessBvfsmApproxVal_add_of_mem_lowerSolSet {E Y : Type*}
    [SeminormedAddCommGroup Y] (F f : E × Y → ℝ) {P : ℝ → EReal}
    (hP_mono : Monotone P) (hP0_nn : 0 ≤ P 0) (hP0 : P 0 < ⊤)
    (θ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) {y : Y} (hy : y ∈ lowerSolSet f x) :
    (F (x, y) : EReal) ≤
      pessBvfsmApproxVal F f P θ μ x + P 0 + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have hy_val : (f (x, y) : EReal) ≤ regLowerVal f μ x :=
    (mem_lowerSolSet_iff_eq_lowerVal.1 hy).le.trans (lowerVal_le_regLowerVal f hμ x)
  have hP_le : erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) ≤ P 0 :=
    erealLift_monotone hP_mono (ereal_sub_le_zero_of_coe_le' hy_val)
  have hsup : (F (x, y) : EReal) - erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) -
      (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤ pessBvfsmApproxVal F f P θ μ x :=
    le_iSup (fun z : Y ↦ (F (x, z) : EReal) -
      erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) -
      (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y
  have hP0_ne_bot : P 0 ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hP0_nn).ne'
  induction hA : pessBvfsmApproxVal F f P θ μ x with
  | top =>
    rw [EReal.top_add_of_ne_bot hP0_ne_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  | bot =>
    rw [hA, le_bot_iff] at hsup
    have hq_top : erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) = ⊤ := by
      induction hq : erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) with
      | top => rfl
      | bot =>
        rw [hq, EReal.coe_sub_bot, EReal.top_sub_coe] at hsup
        exact False.elim (bot_ne_top hsup.symm)
      | coe q =>
        rw [hq, ← EReal.coe_sub, ← EReal.coe_sub] at hsup
        exact False.elim (EReal.coe_ne_bot _ hsup)
    exact False.elim (hP0.ne (top_le_iff.1 (hq_top ▸ hP_le)))
  | coe a =>
    have hP0_coe : (((P 0).toReal : ℝ) : EReal) = P 0 := EReal.coe_toReal hP0.ne hP0_ne_bot
    rw [← hP0_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hq_le : erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) ≤ ((P 0).toReal : EReal) :=
      hP0_coe.symm ▸ hP_le
    induction hq : erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) with
    | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 (hq ▸ hq_le)))
    | bot =>
      rw [hq, EReal.coe_sub_bot, EReal.top_sub_coe] at hsup
      exact False.elim (EReal.coe_ne_top a (top_le_iff.1 (hsup.trans_eq hA)))
    | coe q =>
      rw [hq, EReal.coe_le_coe_iff] at hq_le
      rw [hq, hA, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsup
      linarith

/-- **Corollary 1 (`\label{corollary}`, Part 1 — Restricted hypoconvergence)**: on a closed set
`X : Set E`, under `hne`, `C^1` smoothness of `F, f`, and local uniform upper level-boundedness
of `F` on `X` (`IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X`), the pessimistic
BVFSM approximations `pessBvfsmApproxVal F f (P_f k) (θ k) (μ k)` hypoconverge
(`TendstoHypoOn`) to `pessBilevelVal F f` on `X`. -/
theorem tendstoHypoOn_pessBvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} {X : Set E} (hX : IsClosed X) (hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty)
    (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_neg_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X)
    {P_f : ℕ → ℝ → EReal} (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0)) :
    TendstoHypoOn (fun k ↦ pessBvfsmApproxVal F f (P_f k) (θ k) (μ k))
      (pessBilevelVal F f) X := by
  rw [tendstoHypoOn_def]
  simp_rw [neg_pessBvfsmApproxVal, neg_pessBilevelVal]
  exact (epiconverges_iff_tendstoGamma _ _).1
    (epiconverges_bvfsmApproxVal hX hne hF_c1.neg hf_c1 hF_neg_lb hP_f
      hθ_nn hθ_lim hμ_nn hμ_lim)

/-- **Corollary 1 (`\label{corollary}`, Part 2 — Unconditional optimal-value inequality)**:
`limsup_{k → ∞} (inf_{x ∈ X} φ^p_k(x)) ≤ inf_{x ∈ X} φ^p(x)` holds unconditionally under the
hypotheses of `tendstoHypoOn_pessBvfsmApproxVal`, without any lower semicontinuity assumption
on `φ^p`. -/
theorem limsup_iInf_pessBvfsmApproxVal_le {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} {X : Set E} (hX : IsClosed X) (hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty)
    (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_neg_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X)
    {P_f : ℕ → ℝ → EReal} (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0)) :
    limsup (fun k ↦ ⨅ x ∈ X, pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) x) atTop ≤
      ⨅ x ∈ X, pessBilevelVal F f x :=
  limsup_iInf_le_of_tendstoHypoOn
    (tendstoHypoOn_pessBvfsmApproxVal hX hne hF_c1 hf_c1 hF_neg_lb hP_f hθ_nn hθ_lim hμ_nn hμ_lim)

private lemma isMinOn_and_tendsto_of_hypo {E : Type*} [TopologicalSpace E]
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (hHypo : TendstoHypoOn φ_k φ X) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x_seq : ℕ → E} {xTilde : E}
    (hmin : ∀ l : ℕ, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xTilde))
    (hliminf : φ xTilde ≤ liminf (fun l ↦ φ_k (ψ l) (x_seq l)) atTop) :
    xTilde ∈ X ∧ IsMinOn φ X xTilde ∧
      Tendsto (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) := by
  obtain ⟨hxTilde, hminTilde⟩ :=
    isMinOn_of_subseq_tendsto_of_tendstoHypoOn hX hHypo hψ hmin hx hliminf
  exact ⟨hxTilde, hminTilde,
    tendsto_iInf_of_subseq_tendsto_of_tendstoHypoOn hX hHypo hψ hmin hx hliminf⟩

private lemma seq_eval_zero_lt_top_and_toReal {P_f : ℕ → ℝ → EReal}
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    (∀ᶠ l in atTop, P_f (ψ l) 0 < ⊤) ∧ Tendsto (fun l ↦ (P_f (ψ l) 0).toReal) atTop (𝓝 0) :=
  ⟨have _ : IsCoboundedUnder (· ≤ ·) atTop (fun l ↦ P_f (ψ l) 0) := by isBoundedDefault
   eventually_lt_of_limsup_lt
     (((hP_f.2.1 0 le_rfl).comp hψ).limsup_eq.le.trans_lt (EReal.coe_lt_top 0)),
   tendsto_nonneg_ereal_toReal_zero (fun l ↦ (hP_f.1 (ψ l)).2.1 0) ((hP_f.2.1 0 le_rfl).comp hψ)⟩

private lemma pessBilevelVal_le_liminf_of_lsc {E Y : Type*}
    [TopologicalSpace E] [SeminormedAddCommGroup Y]
    {F f : E × Y → ℝ} {X : Set E}
    (hF_neg_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X)
    {P_f : ℕ → ℝ → EReal} (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x_seq : ℕ → E} {xTilde : E} (hx_mem : ∀ l : ℕ, x_seq l ∈ X)
    (hx : Tendsto x_seq atTop (𝓝 xTilde)) (hxTilde_mem : xTilde ∈ X)
    (hlsc : LowerSemicontinuousWithinAt (pessBilevelVal F f) X xTilde) :
    pessBilevelVal F f xTilde ≤
      liminf (fun l ↦ pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l)) atTop := by
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, ha_r, hr_lt⟩ := EReal.exists_between_coe_real ha
  obtain ⟨m, ha_m, hm_r⟩ := EReal.exists_between_coe_real ha_r
  refine ha_m.trans_le ?_
  apply le_liminf_of_le
  · isBoundedDefault
  obtain ⟨hP0_ev, hP0_toReal⟩ := seq_eval_zero_lt_top_and_toReal hP_f hψ
  obtain ⟨V, hV, R, hR⟩ :=
    isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le.1 hF_neg_lb xTilde hxTilde_mem (-r)
  have hx_within : Tendsto x_seq atTop (𝓝[X] xTilde) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x_seq hx (Eventually.of_forall hx_mem)
  have hval_ev : ∀ᶠ l in atTop, (r : EReal) < pessBilevelVal F f (x_seq l) :=
    hx_within.eventually (hlsc (r : EReal) hr_lt)
  have hV_ev : ∀ᶠ l in atTop, x_seq l ∈ V := hx_within.eventually hV
  let ε : ℕ → ℝ := fun l ↦ (P_f (ψ l) 0).toReal + (θ (ψ l) / 2) * R ^ 2
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using hP0_toReal.add (((hθ_lim.comp hψ).div_const 2).mul_const (R ^ 2))
  have hsub_ev : ∀ᶠ l in atTop, (m : EReal) ≤ ((r - ε l : ℝ) : EReal) := by
    have hreal : Tendsto (fun l ↦ r - ε l) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub hε_lim
    have hlim : Tendsto (fun l ↦ ((r - ε l : ℝ) : EReal)) atTop (𝓝 (r : EReal)) :=
      (continuous_coe_real_ereal.tendsto r).comp hreal
    exact ((tendsto_order.1 hlim).1 (m : EReal) hm_r).mono fun _ h ↦ h.le
  filter_upwards [hP0_ev, hval_ev, hV_ev, hsub_ev] with l hl_top hval_l hl_V hla_l
  rw [pessBilevelVal_def] at hval_l
  obtain ⟨y_l, hy_l_mem, hr_yl⟩ := lt_biSup_iff.1 hval_l
  rw [EReal.coe_lt_coe_iff] at hr_yl
  have hy_norm : ‖y_l‖ ≤ R := hR (x_seq l) hl_V y_l
    (EReal.coe_le_coe_iff.2 (neg_le_neg hr_yl.le))
  have hP0_ne_bot : P_f (ψ l) 0 ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe 0) ((hP_f.1 (ψ l)).2.1 0)).ne'
  have hcoe : (((P_f (ψ l) 0).toReal : ℝ) : EReal) = P_f (ψ l) 0 :=
    EReal.coe_toReal hl_top.ne hP0_ne_bot
  have hpt := coe_le_pessBvfsmApproxVal_add_of_mem_lowerSolSet F f (hP_f.1 (ψ l)).1
    ((hP_f.1 (ψ l)).2.1 0) hl_top (θ (ψ l)) (hμ_nn (ψ l)) (x_seq l) hy_l_mem
  have hnorm_le : (θ (ψ l) / 2) * ‖y_l‖ ^ 2 ≤ (θ (ψ l) / 2) * R ^ 2 := by
    have := hθ_nn (ψ l)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y_l) hy_norm 2) (by positivity)
  have h1 : (r : EReal) ≤ pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l) +
      (ε l : EReal) := by
    calc
      (r : EReal) ≤ (F (x_seq l, y_l) : EReal) := EReal.coe_le_coe_iff.2 hr_yl.le
      _ ≤ pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l) + P_f (ψ l) 0 +
            (((θ (ψ l) / 2) * ‖y_l‖ ^ 2 : ℝ) : EReal) := hpt
      _ ≤ pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l) + P_f (ψ l) 0 +
            (((θ (ψ l) / 2) * R ^ 2 : ℝ) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.2 hnorm_le)
      _ = pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l) + (ε l : EReal) := by
          rw [add_assoc, ← hcoe, ← EReal.coe_add]
  have h2 : ((r - ε l : ℝ) : EReal) ≤
      pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l) := by
    induction hV : pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l) with
    | bot =>
      rw [hV, EReal.bot_add] at h1
      exact False.elim (not_le_of_gt (EReal.bot_lt_coe r) h1)
    | top => exact le_top
    | coe v =>
      rw [hV, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [EReal.coe_le_coe_iff]
      linarith
  exact hla_l.trans h2

/-- **Corollary 1 (`\label{corollary}`, Part 2 — Repaired minimizer and optimal-value convergence
under within-set lower semicontinuity)**: when `pessBilevelVal F f` is lower semicontinuous within
`X` at `xTilde`, any limit point `xTilde` of constrained minimizers of `pessBvfsmApproxVal`
minimizes `pessBilevelVal F f` on `X` and achieves optimal-value convergence. -/
theorem isMinOn_and_tendsto_pessBilevelVal_of_subseq_tendsto_of_lsc {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} {X : Set E} (hX : IsClosed X) (hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty)
    (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_neg_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X)
    {P_f : ℕ → ℝ → EReal} (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xTilde : E}
    (hmin : ∀ l : ℕ, x_seq l ∈ X ∧
      IsMinOn (pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l))) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xTilde))
    (hlsc : LowerSemicontinuousWithinAt (pessBilevelVal F f) X xTilde) :
    xTilde ∈ X ∧ IsMinOn (pessBilevelVal F f) X xTilde ∧
      Tendsto (fun l ↦ ⨅ x ∈ X, pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) x)
        atTop (𝓝 (⨅ x ∈ X, pessBilevelVal F f x)) :=
  isMinOn_and_tendsto_of_hypo hX
    (tendstoHypoOn_pessBvfsmApproxVal hX hne hF_c1 hf_c1 hF_neg_lb hP_f hθ_nn hθ_lim hμ_nn hμ_lim)
    hψ hmin hx
    (pessBilevelVal_le_liminf_of_lsc hF_neg_lb hP_f hθ_nn hθ_lim hμ_nn hψ
      (fun l ↦ (hmin l).1) hx (hX.mem_of_tendsto hx (Eventually.of_forall fun l ↦ (hmin l).1))
      hlsc)

private lemma pessBilevelVal_le_liminf_of_singleton_lowerSolSet {E Y : Type*}
    [TopologicalSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} {X : Set E} (hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty)
    (hF_cont : Continuous F) (hf_cont : Continuous f)
    (hf_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (f p : EReal)) X)
    {P_f : ℕ → ℝ → EReal} (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_lim : Tendsto θ atTop (𝓝 0)) (hμ_nn : ∀ k : ℕ, 0 ≤ μ k)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x_seq : ℕ → E} (hx_mem : ∀ l : ℕ, x_seq l ∈ X)
    {xTilde : E} (hx : Tendsto x_seq atTop (𝓝 xTilde)) (hxTilde_mem : xTilde ∈ X)
    {yTilde : Y} (hyTilde : yTilde ∈ lowerSolSet f xTilde)
    (hy_uniq : ∀ y ∈ lowerSolSet f xTilde, y = yTilde) :
    pessBilevelVal F f xTilde ≤
      liminf (fun l ↦ pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l)) atTop := by
  let z_seq : ℕ → Y := fun l ↦ (hne (x_seq l) (hx_mem l)).choose
  have hz_mem : ∀ l : ℕ, z_seq l ∈ lowerSolSet f (x_seq l) :=
    fun l ↦ (hne (x_seq l) (hx_mem l)).choose_spec
  obtain ⟨V, hV, R, hR⟩ :=
    isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le.1 hf_lb xTilde hxTilde_mem
      (f (xTilde, yTilde) + 1)
  have hx_within : Tendsto x_seq atTop (𝓝[X] xTilde) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x_seq hx (Eventually.of_forall hx_mem)
  have hf_yTilde : Tendsto (fun l ↦ f (x_seq l, yTilde)) atTop (𝓝 (f (xTilde, yTilde))) :=
    (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hx
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    ((hx_within.eventually hV).and ((tendsto_order.1 hf_yTilde).2 (f (xTilde, yTilde) + 1)
      (by linarith)))
  have hz_lim : Tendsto z_seq atTop (𝓝 yTilde) := by
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (hφ.eventually (eventually_ge_atTop L₀))
    have hsub_ball : ∀ s : ℕ, z_seq (φ (s + S₀)) ∈ Metric.closedBall (0 : Y) R := fun s ↦ by
      have hL : L₀ ≤ φ (s + S₀) := hS₀ (s + S₀) (Nat.le_add_left S₀ s)
      have hf_le : f (x_seq (φ (s + S₀)), z_seq (φ (s + S₀))) ≤ f (xTilde, yTilde) + 1 :=
        (hz_mem (φ (s + S₀)) yTilde).trans (hL₀ _ hL).2.le
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hR (x_seq (φ (s + S₀))) (hL₀ _ hL).1 (z_seq (φ (s + S₀)))
          (EReal.coe_le_coe_iff.2 hf_le)
    obtain ⟨zHat, _, φ₂, hφ₂_mono, hzHat_lim⟩ :=
      (isCompact_closedBall (0 : Y) R).tendsto_subseq hsub_ball
    let η : ℕ → ℕ := fun s ↦ φ (φ₂ s + S₀)
    have hη_top : Tendsto η atTop atTop :=
      hφ.comp ((tendsto_add_atTop_nat S₀).comp hφ₂_mono.tendsto_atTop)
    have hzHat_sol : zHat ∈ lowerSolSet f xTilde := fun w ↦ by
      have hpair : Tendsto (fun s ↦ (x_seq (η s), z_seq (η s))) atTop (𝓝 (xTilde, zHat)) :=
        (hx.comp hη_top).prodMk_nhds hzHat_lim
      have h1 : Tendsto (fun s ↦ f (x_seq (η s), z_seq (η s))) atTop (𝓝 (f (xTilde, zHat))) :=
        hf_cont.continuousAt.tendsto.comp hpair
      have h2 : Tendsto (fun s ↦ f (x_seq (η s), w)) atTop (𝓝 (f (xTilde, w))) :=
        (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
          (hx.comp hη_top)
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun s ↦ hz_mem (η s) w)
    exact ⟨fun s ↦ φ₂ s + S₀, hy_uniq zHat hzHat_sol ▸ hzHat_lim⟩
  have hpess_eq : pessBilevelVal F f xTilde = (F (xTilde, yTilde) : EReal) := by
    rw [pessBilevelVal_def]
    exact le_antisymm (iSup₂_le fun y hy ↦ by rw [hy_uniq y hy])
      (le_iSup₂ (f := fun y (_ : y ∈ lowerSolSet f xTilde) ↦ (F (xTilde, y) : EReal))
        yTilde hyTilde)
  obtain ⟨hP0_ev, hP0_toReal⟩ := seq_eval_zero_lt_top_and_toReal hP_f hψ
  let lhs : ℕ → ℝ := fun l ↦
    F (x_seq l, z_seq l) - (P_f (ψ l) 0).toReal - (θ (ψ l) / 2) * ‖z_seq l‖ ^ 2
  have hlhs_lim : Tendsto (fun l ↦ (lhs l : EReal)) atTop (𝓝 (F (xTilde, yTilde) : EReal)) := by
    have hF_l : Tendsto (fun l ↦ F (x_seq l, z_seq l)) atTop (𝓝 (F (xTilde, yTilde))) :=
      hF_cont.continuousAt.tendsto.comp (hx.prodMk_nhds hz_lim)
    have hq_l : Tendsto (fun l ↦ (θ (ψ l) / 2) * ‖z_seq l‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hθ_lim.comp hψ).div_const 2).mul (hz_lim.norm.pow 2)
    have hlhs_real : Tendsto lhs atTop (𝓝 (F (xTilde, yTilde))) := by
      simpa [lhs] using (hF_l.sub hP0_toReal).sub hq_l
    exact (continuous_coe_real_ereal.tendsto _).comp hlhs_real
  have hle_ev : ∀ᶠ l in atTop, (lhs l : EReal) ≤
      pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) (x_seq l) := by
    filter_upwards [hP0_ev] with l hl_top
    have hcoe : (((P_f (ψ l) 0).toReal : ℝ) : EReal) = P_f (ψ l) 0 :=
      EReal.coe_toReal hl_top.ne (lt_of_lt_of_le (EReal.bot_lt_coe 0) ((hP_f.1 (ψ l)).2.1 0)).ne'
    have hz_val : (f (x_seq l, z_seq l) : EReal) ≤ regLowerVal f (μ (ψ l)) (x_seq l) :=
      (mem_lowerSolSet_iff_eq_lowerVal.1 (hz_mem l)).le.trans
        (lowerVal_le_regLowerVal f (hμ_nn (ψ l)) (x_seq l))
    set P_val : EReal := erealLift (P_f (ψ l))
      ((f (x_seq l, z_seq l) : EReal) - regLowerVal f (μ (ψ l)) (x_seq l))
    have hP_le : P_val ≤ ((P_f (ψ l) 0).toReal : EReal) :=
      hcoe.symm ▸ erealLift_monotone (hP_f.1 (ψ l)).1 (ereal_sub_le_zero_of_coe_le' hz_val)
    have hsub2 : (lhs l : EReal) ≤
        (F (x_seq l, z_seq l) : EReal) - P_val -
          (((θ (ψ l) / 2) * ‖z_seq l‖ ^ 2 : ℝ) : EReal) := by
      induction hPv : P_val with
      | bot => rw [EReal.coe_sub_bot, EReal.top_sub_coe]; exact le_top
      | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 (hPv ▸ hP_le)))
      | coe q =>
        rw [hPv, EReal.coe_le_coe_iff] at hP_le
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        dsimp only [lhs]
        linarith
    exact hsub2.trans (le_iSup (fun z : Y ↦ (F (x_seq l, z) : EReal) -
      erealLift (P_f (ψ l)) ((f (x_seq l, z) : EReal) - regLowerVal f (μ (ψ l)) (x_seq l)) -
      (((θ (ψ l) / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) (z_seq l))
  rw [hpess_eq, ← hlhs_lim.liminf_eq]
  exact liminf_le_liminf hle_ev

/-- **Corollary 1 (`\label{corollary}`, Part 2 — Repaired minimizer and optimal-value convergence
when `S(xTilde)` is a singleton `{yTilde}`)**: when `lowerSolSet f xTilde = {yTilde}` and `f` is
level-bounded in `y` locally uniformly on `X`, any limit point `xTilde` of constrained minimizers
of `pessBvfsmApproxVal` minimizes `pessBilevelVal F f` on `X` and achieves optimal-value
convergence without needing an explicit lower semicontinuity hypothesis on `pessBilevelVal F f`. -/
theorem isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {F f : E × Y → ℝ} {X : Set E} (hX : IsClosed X) (hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty)
    (hF_c1 : ContDiff ℝ 1 F) (hf_c1 : ContDiff ℝ 1 f)
    (hF_neg_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X)
    (hf_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (f p : EReal)) X)
    {P_f : ℕ → ℝ → EReal} (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xTilde : E}
    (hmin : ∀ l : ℕ, x_seq l ∈ X ∧
      IsMinOn (pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l))) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xTilde))
    {yTilde : Y} (hyTilde : yTilde ∈ lowerSolSet f xTilde)
    (hy_uniq : ∀ y ∈ lowerSolSet f xTilde, y = yTilde) :
    xTilde ∈ X ∧ IsMinOn (pessBilevelVal F f) X xTilde ∧
      Tendsto (fun l ↦ ⨅ x ∈ X, pessBvfsmApproxVal F f (P_f (ψ l)) (θ (ψ l)) (μ (ψ l)) x)
        atTop (𝓝 (⨅ x ∈ X, pessBilevelVal F f x)) :=
  isMinOn_and_tendsto_of_hypo hX
    (tendstoHypoOn_pessBvfsmApproxVal hX hne hF_c1 hf_c1 hF_neg_lb hP_f hθ_nn hθ_lim hμ_nn hμ_lim)
    hψ hmin hx
    (pessBilevelVal_le_liminf_of_singleton_lowerSolSet hne hF_c1.continuous hf_c1.continuous hf_lb
      hP_f hθ_lim hμ_nn hψ (fun l ↦ (hmin l).1) hx
      (hX.mem_of_tendsto hx (Eventually.of_forall fun l ↦ (hmin l).1)) hyTilde hy_uniq)

end PessimisticMainCorollary

end Papers.arxiv_2110_04974
