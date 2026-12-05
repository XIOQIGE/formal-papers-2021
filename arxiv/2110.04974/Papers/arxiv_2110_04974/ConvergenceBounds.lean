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

public import Papers.arxiv_2110_04974.SequentialSchedules

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sequential Value-Function and BVFSM Liminf/Limsup Bounds (Lemmas 2–4)

This module formalizes the lower-level value upper semicontinuity and BVFSM liminf/limsup bounds
from Section 4.1 of Liu, Liu, Zeng, Zhang, and Zhang (`arXiv:2110.04974v1`):

1. **Lower-level regularized value epigraph bound (`\label{lem2}`, Lemma 2)**:
   `limsup_constrRegLowerVal_le` (general `J'` under strict joint lower-level feasibility
   approximation), `limsup_constrRegLowerVal_le_of_finOne` (`J' = 1` unconditionally from
   Assumption 1), and `limsup_regLowerVal_le` (unconstrained `J' = 0`).
2. **BVFSM epiconvergence liminf lower bound (`\label{lem3}`, Lemma 3)**:
   `le_liminf_constrBvfsmApproxVal` (general `J, J'`) and `le_liminf_constrBvfsmApproxVal_of_finOne`
   (`J' = 1`).
3. **BVFSM recovery limsup upper bound (`\label{lem4}`, Lemma 4)**:
   `constrLowerVal_le_constrRegLowerVal` and `limsup_constrBvfsmApproxVal_le`.

## Main declarations

- `Papers.arxiv_2110_04974.limsup_constrRegLowerVal_le`,
  `Papers.arxiv_2110_04974.limsup_constrRegLowerVal_le_of_finOne`,
  `Papers.arxiv_2110_04974.limsup_regLowerVal_le`.
- `Papers.arxiv_2110_04974.le_liminf_constrBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.le_liminf_constrBvfsmApproxVal_of_finOne`.
- `Papers.arxiv_2110_04974.constrLowerVal_le_constrRegLowerVal`,
  `Papers.arxiv_2110_04974.limsup_constrBvfsmApproxVal_le`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 4.1:
  - Lemma 2: `limsup_constrRegLowerVal_le`,
    `limsup_constrRegLowerVal_le_of_finOne`, `limsup_regLowerVal_le`.
  - Lemma 3: `le_liminf_constrBvfsmApproxVal`,
    `le_liminf_constrBvfsmApproxVal_of_finOne`.
  - Lemma 4: `constrLowerVal_le_constrRegLowerVal`,
    `limsup_constrBvfsmApproxVal_le`.

## Formalization Notes

See `README.md#formalization-notes` for details on the multi-constraint (`J' ≥ 2`) strict
feasibility condition in Lemma 2 and Lemma 3.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel

namespace Papers.arxiv_2110_04974

section ERealBoundsHelpers

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b := by
  by_contra hnot
  have hlt : b < a := lt_of_not_ge hnot
  induction a with
  | bot => exact not_lt_of_ge bot_le hlt
  | coe s =>
    induction b with
    | bot =>
      have h1 := h 1 zero_lt_one; rw [EReal.bot_add] at h1
      exact not_le_of_gt (EReal.bot_lt_coe s) h1
    | coe t =>
      have hts := EReal.coe_lt_coe_iff.1 hlt
      have h1 := h ((s - t) / 2) (by linarith)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith
    | top => exact not_lt_of_ge le_top hlt
  | top =>
    induction b with
    | bot =>
      have h1 := h 1 zero_lt_one; rw [EReal.bot_add] at h1
      exact False.elim (bot_ne_top (top_le_iff.1 h1))
    | coe t =>
      have h1 := h 1 zero_lt_one; rw [← EReal.coe_add] at h1
      exact EReal.coe_ne_top (t + 1) (top_le_iff.1 h1)
    | top => exact lt_irrefl ⊤ hlt

private lemma ereal_sub_le_zero_of_coe_le {r : ℝ} {v : EReal} (h : (r : EReal) ≤ v) :
    (r : EReal) - v ≤ 0 := by
  induction v with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe r) h)
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_nonpos]
    exact sub_nonpos.2 (EReal.coe_le_coe_iff.1 h)
  | top => simp [sub_eq_add_neg]

private lemma ereal_add_le_coe_of_coe_add_le {a : ℝ} {x : EReal} {α M : ℝ}
    (hsum : (a : EReal) + x ≤ (α : EReal)) (ha : α - M + 1 ≤ a) :
    x ≤ (M : EReal) := by
  induction x with
  | bot => exact bot_le
  | top =>
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot a)] at hsum
    exact False.elim (EReal.coe_ne_top α (top_le_iff.1 hsum))
  | coe p =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hsum
    rw [EReal.coe_le_coe_iff]
    linarith

private lemma tendsto_ereal_add_zero {f g : ℕ → EReal} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 (a : EReal))) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k + g k) atTop (𝓝 (a : EReal)) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨r, hcr, hra⟩ := EReal.exists_between_coe_real hc
    have h1 := (tendsto_order.1 hf).1 ((a + r) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_lt_coe_iff.1 hra]))
    have h2 := (tendsto_order.1 hg).1 ((r - a) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_lt_coe_iff.1 hra]))
    filter_upwards [h1, h2] with k hk1 hk2
    have hsum : (r : EReal) = (((a + r) / 2 : ℝ) : EReal) + (((r - a) / 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    exact hcr.trans_le (hsum ▸ add_le_add hk1.le hk2.le)
  · obtain ⟨r, har, hrc⟩ := EReal.exists_between_coe_real hc
    have h1 := (tendsto_order.1 hf).2 ((a + r) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_lt_coe_iff.1 har]))
    have h2 := (tendsto_order.1 hg).2 ((r - a) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_lt_coe_iff.1 har]))
    filter_upwards [h1, h2] with k hk1 hk2
    have hsum : (((a + r) / 2 : ℝ) : EReal) + (((r - a) / 2 : ℝ) : EReal) = (r : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    exact lt_of_le_of_lt ((add_le_add hk1.le hk2.le).trans_eq hsum) hrc

private lemma ereal_nonneg_finset_sum_tendsto_zero {ι : Type*} [Fintype ι]
    {a : ι → ℕ → EReal} (hnn : ∀ i k, 0 ≤ a i k)
    (hlim : ∀ i, Tendsto (a i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : ι, a i k) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun k ↦ hc.trans_le (Finset.sum_nonneg fun i _ ↦ hnn i k),
    fun c hc ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [hc]
  · obtain ⟨ε, hε0, hεc⟩ := EReal.exists_between_coe_real hc
    rw [EReal.coe_pos] at hε0
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hev : ∀ i : ι, ∀ᶠ k in atTop, a i k ≤ ((ε / (Fintype.card ι : ℝ) : ℝ) : EReal) :=
      fun i ↦ ((tendsto_order.1 (hlim i)).2 _
        (EReal.coe_pos.2 (div_pos hε0 hcard_pos))).mono fun _ h ↦ h.le
    refine (eventually_all.2 hev).mono fun k hk ↦ ?_
    have hconst : (∑ _i : ι, ((ε / (Fintype.card ι : ℝ) : ℝ) : EReal)) = (ε : EReal) := by
      rw [Finset.sum_const, Finset.card_univ, ← EReal.coe_nsmul, nsmul_eq_mul, EReal.coe_eq_coe_iff]
      field_simp [hcard_pos.ne']
    exact (Finset.sum_le_sum fun i _ ↦ hk i).trans_lt (hconst ▸ hεc)

private lemma ereal_nonneg_finset_sum_contains_top {ι : Type*} [Fintype ι]
    {a : ι → EReal} (hnn : ∀ i, 0 ≤ a i) {i₀ : ι} (htop : a i₀ = ⊤) :
    (∑ i : ι, a i) = ⊤ := by
  classical
  have hle : a i₀ ≤ ∑ i : ι, a i := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₀)
  exact top_le_iff.1 (htop ▸ hle)

end ERealBoundsHelpers

section LowerLevelEpigraphConvergence

/-- **Lemma 2 (`\label{lem2}`, general `J'`)**: under strict lower-level feasibility
approximation at `xBar`
(`∀ y ∈ constrLowerFeasSet h xBar, ∀ ε > 0, ∃ z, (∀ j', h j' (xBar, z) < 0) ∧ ‖z - y‖ < ε`),
if `P_B` is a sequential barrier schedule, `μ k → 0`, and `x_seq → xBar`, then
`limsup (fun k ↦ constrRegLowerVal f h (P_B k) (μ k) (x_seq k)) atTop ≤ constrLowerVal f h xBar`. -/
theorem limsup_constrRegLowerVal_le {E Y : Type*}
    [TopologicalSpace E] [SeminormedAddCommGroup Y]
    {J' : ℕ} {f : E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    (hf : Continuous f) (hh : ∀ j' : Fin J', Continuous (h j'))
    {P_B : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    {μ : ℕ → ℝ} (hμ_lim : Tendsto μ atTop (𝓝 0))
    {x_seq : ℕ → E} {xBar : E} (hx : Tendsto x_seq atTop (𝓝 xBar))
    (hstrict : ∀ y ∈ constrLowerFeasSet h xBar, ∀ ε > 0,
      ∃ z : Y, (∀ j' : Fin J', h j' (xBar, z) < 0) ∧ ‖z - y‖ < ε) :
    limsup (fun k ↦ constrRegLowerVal f h (P_B k) (μ k) (x_seq k)) atTop ≤
      constrLowerVal f h xBar := by
  rw [constrLowerVal_def]
  refine le_iInf₂ fun yBar hyBar ↦ ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1
    (hf.comp ((continuous_const : Continuous fun _ : Y ↦ xBar).prodMk continuous_id)).continuousAt
    ε hε
  obtain ⟨zHat, hzHat_lt, hzHat_dist⟩ := hstrict yBar hyBar δ hδpos
  have hf_zHat : f (xBar, zHat) < f (xBar, yBar) + ε := by
    have habs : |f (xBar, zHat) - f (xBar, yBar)| < ε := by
      simpa [Real.dist_eq] using hδ (by simpa [dist_eq_norm] using hzHat_dist)
    rw [abs_lt] at habs; linarith
  have hB_lim : Tendsto (fun k ↦ ∑ j' : Fin J', P_B k (h j' (x_seq k, zHat))) atTop (𝓝 0) := by
    refine ereal_nonneg_finset_sum_tendsto_zero
      (fun j' k ↦ (hP_B.1 k).2.1 (h j' (x_seq k, zHat))) (fun j' ↦ ?_)
    set d : ℝ := h j' (xBar, zHat)
    have hd_neg : d < 0 := hzHat_lt j'
    have hh_lim : Tendsto (fun k ↦ h j' (x_seq k, zHat)) atTop (𝓝 d) :=
      ((hh j').comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hP_B.2 (d / 2) (by linarith)) (Eventually.of_forall fun k ↦ (hP_B.1 k).2.1 _)
      (((tendsto_order.1 hh_lim).2 (d / 2) (by linarith)).mono fun k hk ↦ (hP_B.1 k).1 hk.le)
  have hf_seq_lim : Tendsto (fun k ↦ (f (x_seq k, zHat) : EReal)) atTop
      (𝓝 (f (xBar, zHat) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((hf.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hx)
  have hq_lim : Tendsto (fun k ↦ (((μ k / 2) * ‖zHat‖ ^ 2 : ℝ) : EReal)) atTop (𝓝 0) :=
    (continuous_coe_real_ereal.tendsto 0).comp (by simpa using (hμ_lim.div_const 2).mul_const _)
  have hsum2 : Tendsto
      (fun k ↦ (f (x_seq k, zHat) : EReal) + (∑ j' : Fin J', P_B k (h j' (x_seq k, zHat))) +
        (((μ k / 2) * ‖zHat‖ ^ 2 : ℝ) : EReal))
      atTop (𝓝 (f (xBar, zHat) : EReal)) :=
    tendsto_ereal_add_zero (tendsto_ereal_add_zero hf_seq_lim hB_lim) hq_lim
  have hlimsup_le : limsup (fun k ↦ constrRegLowerVal f h (P_B k) (μ k) (x_seq k)) atTop ≤
      (f (xBar, zHat) : EReal) :=
    (limsup_le_limsup (Eventually.of_forall fun k ↦ iInf_le _ zHat)).trans_eq hsum2.limsup_eq
  exact hlimsup_le.trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hf_zHat.le)

/-- **Lemma 2 (`\label{lem2}`, single lower-level constraint `J' = 1`)**: under the exact
non-local-minimum condition `h 0 (xBar, y) = 0 → ¬ IsLocalMin (fun z ↦ h 0 (xBar, z)) y` from
Assumption 1.(4), `limsup (fun k ↦ constrRegLowerVal f h (P_B k) (μ k) (x_seq k)) atTop ≤
constrLowerVal f h xBar`. -/
theorem limsup_constrRegLowerVal_le_of_finOne {E Y : Type*}
    [TopologicalSpace E] [SeminormedAddCommGroup Y]
    {f : E × Y → ℝ} {h : Fin 1 → E × Y → ℝ}
    (hf : Continuous f) (hh : Continuous (h 0))
    {P_B : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    {μ : ℕ → ℝ} (hμ_lim : Tendsto μ atTop (𝓝 0))
    {x_seq : ℕ → E} {xBar : E} (hx : Tendsto x_seq atTop (𝓝 xBar))
    (hnonmin : ∀ y : Y, h 0 (xBar, y) = 0 → ¬ IsLocalMin (fun z ↦ h 0 (xBar, z)) y) :
    limsup (fun k ↦ constrRegLowerVal f h (P_B k) (μ k) (x_seq k)) atTop ≤
      constrLowerVal f h xBar := by
  refine limsup_constrRegLowerVal_le hf (fun j' ↦ by fin_cases j'; exact hh) hP_B hμ_lim hx
    fun y hy ε hε ↦ ?_
  rcases lt_or_eq_of_le (hy 0) with hlt | heq
  · exact ⟨y, Fin.forall_fin_one.2 hlt, by simp [hε]⟩
  · have hfreq : ∃ᶠ z in 𝓝 y, h 0 (xBar, z) < 0 :=
      (not_eventually.1 (hnonmin y heq)).mono fun z hz ↦ heq ▸ lt_of_not_ge hz
    obtain ⟨z, hz_lt, hz_ball⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds y hε)).exists
    exact ⟨z, Fin.forall_fin_one.2 hz_lt, by simpa [dist_eq_norm] using hz_ball⟩

/-- **Lemma 2 (`\label{lem2}`, unconstrained `J' = 0`)**: when there are no lower-level
functional constraints, `limsup (fun k ↦ regLowerVal f (μ k) (x_seq k)) atTop ≤ lowerVal f xBar`
whenever `f` is continuous, `μ k → 0`, and `x_seq → xBar`. -/
theorem limsup_regLowerVal_le {E Y : Type*}
    [TopologicalSpace E] [SeminormedAddCommGroup Y]
    {f : E × Y → ℝ} (hf : Continuous f)
    {μ : ℕ → ℝ} (hμ_lim : Tendsto μ atTop (𝓝 0))
    {x_seq : ℕ → E} {xBar : E} (hx : Tendsto x_seq atTop (𝓝 xBar)) :
    limsup (fun k ↦ regLowerVal f (μ k) (x_seq k)) atTop ≤ lowerVal f xBar := by
  have hres := limsup_constrRegLowerVal_le hf (h := Fin.elim0) (fun j' ↦ Fin.elim0 j')
    (isStdBarrier_invBarrier.isSeqBarrier
      (fun k : ℕ ↦ by positivity : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat)
    hμ_lim hx (fun y _ ε hε ↦ ⟨y, fun j' ↦ Fin.elim0 j', by simp [hε]⟩)
  simpa only [constrRegLowerVal_zero, constrLowerVal_def, mem_constrLowerFeasSet_iff,
    IsEmpty.forall_iff, iInf_true, lowerVal_def] using hres

end LowerLevelEpigraphConvergence

section LiminfAndLimsupBounds

private lemma constraint_le_zero_of_penalty_bound {E Y : Type*}
    [TopologicalSpace E] [TopologicalSpace Y]
    {F g : E × Y → ℝ} (hg : Continuous g)
    {P : ℕ → ℝ → EReal} (hP : IsSeqPenaltyOrModifiedBarrier P)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {u : ℕ → E × Y} {pBar : E × Y} (hu : Tendsto u atTop (𝓝 pBar)) (α : ℝ)
    (hF_ev : ∀ᶠ s in atTop, F pBar - 1 ≤ F (u s))
    (hsum_ev : ∀ᶠ s in atTop, (F (u s) : EReal) + P (ψ s) (g (u s)) ≤ (α : EReal)) :
    g pBar ≤ 0 := by
  set M : ℝ := α - F pBar + 2
  have hev : ∀ᶠ s in atTop, P (ψ s) (g (u s)) ≤ (M : EReal) := by
    filter_upwards [hF_ev, hsum_ev] with s hFs hsums
    exact ereal_add_le_coe_of_coe_add_le hsums (by dsimp only [M]; linarith)
  have hcb : IsCoboundedUnder (· ≤ ·) atTop (fun s ↦ P (ψ s) (g (u s))) := by isBoundedDefault
  have hsup : limsup (fun s ↦ P (ψ s) (g (u s))) atTop ≤ (M : EReal) :=
    limsup_le_of_le hcb hev
  have hω_le := (hP.comp hψ).2.2 (fun s ↦ g (u s)) (hsup.trans_lt (EReal.coe_lt_top M))
  have hg_lim : Tendsto (fun s ↦ (g (u s) : EReal)) atTop (𝓝 (g pBar : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hg.continuousAt.tendsto.comp hu)
  rwa [hg_lim.limsup_eq, EReal.coe_nonpos] at hω_le

private lemma le_liminf_constrBvfsmApproxVal_of_limsup_le {E Y : Type*}
    [TopologicalSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {J J' : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    {X : Set E} {xBar : E} (hxBar : xBar ∈ X)
    (hne : (constrLowerSolSet f h xBar).Nonempty)
    (hF : Continuous F) (hf : Continuous f)
    (hH : ∀ j : Fin J, Continuous (H j)) (hh : ∀ j' : Fin J', Continuous (h j'))
    (hF_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (F p : EReal)) X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_H : IsSeqPenaltyOrModifiedBarrier P_H)
    (hP_h : IsSeqPenaltyOrModifiedBarrier P_h) (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k)
    {x_seq : ℕ → E} (hx_mem : ∀ k : ℕ, x_seq k ∈ X) (hx : Tendsto x_seq atTop (𝓝 xBar))
    (hlem2 : limsup (fun k ↦ constrRegLowerVal f h (P_B k) (μ k) (x_seq k)) atTop ≤
      constrLowerVal f h xBar) :
    constrOptBilevelVal F f H h xBar ≤
      liminf (fun k ↦ constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k)
        (θ k) (μ k) (x_seq k)) atTop := by
  by_contra hnot
  obtain ⟨α, hlim_lt, hα_lt⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
  have hcb : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k)
        (θ k) (μ k) (x_seq k)) := by isBoundedDefault
  have hfreq : ∃ᶠ k in atTop,
      constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k) (θ k) (μ k) (x_seq k) <
        (α : EReal) :=
    frequently_lt_of_liminf_lt hcb hlim_lt
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_lt⟩ := extraction_of_frequently_atTop hfreq
  have hy₁_ex : ∀ t : ℕ, ∃ y : Y,
      ((F (x_seq (ψ₁ t), y) : EReal) +
        (∑ j : Fin J, P_H (ψ₁ t) (H j (x_seq (ψ₁ t), y))) +
        (∑ j' : Fin J', P_h (ψ₁ t) (h j' (x_seq (ψ₁ t), y))) +
        erealLift (P_f (ψ₁ t)) ((f (x_seq (ψ₁ t), y) : EReal) -
          constrRegLowerVal f h (P_B (ψ₁ t)) (μ (ψ₁ t)) (x_seq (ψ₁ t))) +
        (((θ (ψ₁ t) / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) < (α : EReal) := fun t ↦ by
    have hinf := hψ₁_lt t
    rw [constrBvfsmApproxVal_def] at hinf
    exact iInf_lt_iff.1 hinf
  choose y₁ hy₁_lt using hy₁_ex
  have hterm_nn : ∀ t : ℕ,
      (0 : EReal) ≤ ∑ j : Fin J, P_H (ψ₁ t) (H j (x_seq (ψ₁ t), y₁ t)) ∧
      (0 : EReal) ≤ ∑ j' : Fin J', P_h (ψ₁ t) (h j' (x_seq (ψ₁ t), y₁ t)) ∧
      (0 : EReal) ≤ erealLift (P_f (ψ₁ t)) ((f (x_seq (ψ₁ t), y₁ t) : EReal) -
        constrRegLowerVal f h (P_B (ψ₁ t)) (μ (ψ₁ t)) (x_seq (ψ₁ t))) ∧
      (0 : EReal) ≤ (((θ (ψ₁ t) / 2) * ‖y₁ t‖ ^ 2 : ℝ) : EReal) := fun t ↦
    ⟨Finset.sum_nonneg fun j _ ↦ (hP_H.1 (ψ₁ t)).2.1 _,
     Finset.sum_nonneg fun j' _ ↦ (hP_h.1 (ψ₁ t)).2.1 _,
     erealLift_nonneg (fun ω ↦ (hP_f.1 (ψ₁ t)).2.1 ω) _,
     EReal.coe_nonneg.2 (by have := hθ_nn (ψ₁ t); positivity)⟩
  have hobj_ge : ∀ t : ℕ, (F (x_seq (ψ₁ t), y₁ t) : EReal) ≤ (α : EReal) := fun t ↦ by
    rcases hterm_nn t with ⟨h1, h2, h3, h4⟩
    exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg le_rfl h1) h2) h3) h4).trans (hy₁_lt t).le
  obtain ⟨V, hV, R, hR⟩ := isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le.1 hF_lb xBar hxBar α
  have hx₁_within : Tendsto (fun t ↦ x_seq (ψ₁ t)) atTop (𝓝[X] xBar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hx.comp hψ₁_mono.tendsto_atTop) (Eventually.of_forall fun t ↦ hx_mem (ψ₁ t))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hx₁_within.eventually hV)
  have hy_ball : ∀ n : ℕ, y₁ (T₀ + n) ∈ Metric.closedBall (0 : Y) R := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hR (x_seq (ψ₁ (T₀ + n))) (hT₀ (T₀ + n) (Nat.le_add_right T₀ n)) (y₁ (T₀ + n))
        (hobj_ge (T₀ + n))
  obtain ⟨yHat, _, ψ₂, hψ₂_mono, hy_lim⟩ := (isCompact_closedBall (0 : Y) R).tendsto_subseq hy_ball
  let ψ : ℕ → ℕ := fun s ↦ ψ₁ (T₀ + ψ₂ s)
  let y_sub : ℕ → Y := fun s ↦ y₁ (T₀ + ψ₂ s)
  have hψ_mono : StrictMono ψ := fun a b hab ↦ hψ₁_mono (Nat.add_lt_add_left (hψ₂_mono hab) T₀)
  have hx_sub : Tendsto (fun s ↦ x_seq (ψ s)) atTop (𝓝 xBar) :=
    hx.comp hψ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun s ↦ (x_seq (ψ s), y_sub s)) atTop (𝓝 (xBar, yHat)) :=
    hx_sub.prodMk_nhds hy_lim
  have hF_lim : Tendsto (fun s ↦ F (x_seq (ψ s), y_sub s)) atTop (𝓝 (F (xBar, yHat))) :=
    hF.continuousAt.tendsto.comp hpair_lim
  have hf_lim : Tendsto (fun s ↦ f (x_seq (ψ s), y_sub s)) atTop (𝓝 (f (xBar, yHat))) :=
    hf.continuousAt.tendsto.comp hpair_lim
  have hF_ev : ∀ᶠ s in atTop, F (xBar, yHat) - 1 ≤ F (x_seq (ψ s), y_sub s) :=
    ((tendsto_order.1 hF_lim).1 (F (xBar, yHat) - 1) (by linarith)).mono fun _ h ↦ h.le
  have hyHat_H : ∀ j : Fin J, H j (xBar, yHat) ≤ 0 := fun j ↦
    constraint_le_zero_of_penalty_bound (hH j) hP_H hψ_mono hpair_lim α hF_ev
      (Eventually.of_forall fun s ↦ by
        rcases hterm_nn (T₀ + ψ₂ s) with ⟨_, h2, h3, h4⟩
        have hs := Finset.single_le_sum
          (f := fun k : Fin J ↦ P_H (ψ s) (H k (x_seq (ψ s), y_sub s)))
          (fun k _ ↦ (hP_H.1 (ψ s)).2.1 _) (Finset.mem_univ j)
        exact (add_le_add le_rfl hs).trans ((le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg le_rfl h2) h3) h4).trans (hy₁_lt (T₀ + ψ₂ s)).le))
  have hyHat_h : ∀ j' : Fin J', h j' (xBar, yHat) ≤ 0 := fun j' ↦
    constraint_le_zero_of_penalty_bound (hh j') hP_h hψ_mono hpair_lim α hF_ev
      (Eventually.of_forall fun s ↦ by
        rcases hterm_nn (T₀ + ψ₂ s) with ⟨h1, _, h3, h4⟩
        have hs := Finset.single_le_sum
          (f := fun k : Fin J' ↦ P_h (ψ s) (h k (x_seq (ψ s), y_sub s)))
          (fun k _ ↦ (hP_h.1 (ψ s)).2.1 _) (Finset.mem_univ j')
        have hF1 : (F (x_seq (ψ s), y_sub s) : EReal) ≤
            (F (x_seq (ψ s), y_sub s) : EReal) +
              (∑ k : Fin J, P_H (ψ s) (H k (x_seq (ψ s), y_sub s))) :=
          le_add_of_nonneg_right h1
        exact (add_le_add le_rfl hs).trans ((le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (add_le_add hF1 le_rfl) h3) h4).trans (hy₁_lt (T₀ + ψ₂ s)).le))
  have hP_f_ev : ∀ᶠ s in atTop,
      erealLift (P_f (ψ s)) ((f (x_seq (ψ s), y_sub s) : EReal) -
        constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s))) ≤
        ((α - F (xBar, yHat) + 2 : ℝ) : EReal) := by
    filter_upwards [hF_ev] with s hs
    rcases hterm_nn (T₀ + ψ₂ s) with ⟨h1, h2, _, h4⟩
    have hF12 : (F (x_seq (ψ s), y_sub s) : EReal) ≤
        (F (x_seq (ψ s), y_sub s) : EReal) +
          (∑ k : Fin J, P_H (ψ s) (H k (x_seq (ψ s), y_sub s))) +
          (∑ k : Fin J', P_h (ψ s) (h k (x_seq (ψ s), y_sub s))) :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_right h1) h2
    have hsum_le : (F (x_seq (ψ s), y_sub s) : EReal) +
        erealLift (P_f (ψ s)) ((f (x_seq (ψ s), y_sub s) : EReal) -
          constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s))) ≤ (α : EReal) :=
      (le_add_of_le_of_nonneg (add_le_add hF12 le_rfl) h4).trans (hy₁_lt (T₀ + ψ₂ s)).le
    exact ereal_add_le_coe_of_coe_add_le hsum_le (by linarith)
  obtain ⟨yStar, hyStar⟩ := hne
  have hlower_lt_top : constrLowerVal f h xBar < ⊤ :=
    (iInf₂_le yStar hyStar.1).trans_lt (EReal.coe_lt_top _)
  have hsub_lem2 : limsup (fun s ↦ constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s)))
      atTop ≤ constrLowerVal f h xBar :=
    (hψ_mono.tendsto_atTop.limsup_comp_le_limsup
      (u := fun k ↦ constrRegLowerVal f h (P_B k) (μ k) (x_seq k))).trans hlem2
  have hcb_sub : IsCoboundedUnder (· ≤ ·) atTop
      (fun s ↦ constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s))) := by isBoundedDefault
  have hsub_lt_top : ∀ᶠ s in atTop,
      constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s)) < ⊤ :=
    eventually_lt_of_limsup_lt (hsub_lem2.trans_lt hlower_lt_top)
  let r_seq : ℕ → ℝ := fun s ↦ (constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s))).toReal
  have hr_eq : ∀ᶠ s in atTop,
      ((r_seq s : ℝ) : EReal) = constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s)) := by
    filter_upwards [hsub_lt_top] with s hs_top
    refine EReal.coe_toReal hs_top.ne fun hbot ↦ ?_
    rcases hterm_nn (T₀ + ψ₂ s) with ⟨h1, h2, _, h4⟩
    have hsub_top : (f (x_seq (ψ s), y_sub s) : EReal) -
        constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s)) = ⊤ := by
      rw [hbot]; simp [sub_eq_add_neg]
    have hne_bot1 : (F (x_seq (ψ s), y_sub s) : EReal) +
        (∑ k : Fin J, P_H (ψ s) (H k (x_seq (ψ s), y_sub s))) +
        (∑ k : Fin J', P_h (ψ s) (h k (x_seq (ψ s), y_sub s))) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _)
        (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl h1) h2)).ne'
    have hobj_top : (F (x_seq (ψ s), y_sub s) : EReal) +
        (∑ k : Fin J, P_H (ψ s) (H k (x_seq (ψ s), y_sub s))) +
        (∑ k : Fin J', P_h (ψ s) (h k (x_seq (ψ s), y_sub s))) +
        erealLift (P_f (ψ s)) ((f (x_seq (ψ s), y_sub s) : EReal) -
          constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s))) +
        (((θ (ψ s) / 2) * ‖y_sub s‖ ^ 2 : ℝ) : EReal) = ⊤ := by
      rw [hsub_top, erealLift_top, EReal.add_top_of_ne_bot hne_bot1,
        EReal.top_add_of_ne_bot (lt_of_lt_of_le (EReal.bot_lt_coe 0) h4).ne']
    exact lt_irrefl ⊤ ((hobj_top ▸ hy₁_lt (T₀ + ψ₂ s)).trans (EReal.coe_lt_top α))
  have hP_f_diff_ev : ∀ᶠ s in atTop,
      P_f (ψ s) (f (x_seq (ψ s), y_sub s) - r_seq s) ≤
        ((α - F (xBar, yHat) + 2 : ℝ) : EReal) := by
    filter_upwards [hP_f_ev, hr_eq] with s hs_M hs_eq
    rwa [← hs_eq, erealLift_coe_sub_coe] at hs_M
  have hdiff_lim : limsup (fun s ↦ ((f (x_seq (ψ s), y_sub s) - r_seq s : ℝ) : EReal)) atTop ≤ 0 :=
    (hP_f.comp hψ_mono).2.2 (fun s ↦ f (x_seq (ψ s), y_sub s) - r_seq s)
      ((limsup_le_of_le (by isBoundedDefault) hP_f_diff_ev).trans_lt (EReal.coe_lt_top _))
  have hcb_diff : IsCoboundedUnder (· ≤ ·) atTop
      (fun s ↦ ((f (x_seq (ψ s), y_sub s) - r_seq s : ℝ) : EReal)) := by isBoundedDefault
  have hle_of_lt : ∀ b : ℝ, constrLowerVal f h xBar < (b : EReal) → f (xBar, yHat) ≤ b := by
    intro b hb
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev1 : ∀ᶠ s in atTop,
        constrRegLowerVal f h (P_B (ψ s)) (μ (ψ s)) (x_seq (ψ s)) < (b : EReal) :=
      eventually_lt_of_limsup_lt (hsub_lem2.trans_lt hb)
    have hev2 : ∀ᶠ s in atTop, f (x_seq (ψ s), y_sub s) - r_seq s < δ / 2 := by
      filter_upwards [eventually_lt_of_limsup_lt
        (hdiff_lim.trans_lt (EReal.coe_pos.2 (by linarith : 0 < δ / 2)))] with s hs
      exact EReal.coe_lt_coe_iff.1 hs
    have hev3 : ∀ᶠ s in atTop, f (xBar, yHat) - δ / 2 < f (x_seq (ψ s), y_sub s) :=
      (tendsto_order.1 hf_lim).1 (f (xBar, yHat) - δ / 2) (by linarith)
    obtain ⟨s, hs_eq, hs1, hs2, hs3⟩ := (hr_eq.and (hev1.and (hev2.and hev3))).exists
    have hr_lt : r_seq s < b := by rw [← EReal.coe_lt_coe_iff, hs_eq]; exact hs1
    linarith
  have hyHat_opt : (f (xBar, yHat) : EReal) ≤ constrLowerVal f h xBar := by
    induction hL : constrLowerVal f h xBar with
    | top => exact le_top
    | bot =>
      have hlt := hle_of_lt (f (xBar, yHat) - 1) (hL ▸ EReal.bot_lt_coe _)
      linarith
    | coe v =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦
        hle_of_lt (v + ε) (hL ▸ EReal.coe_lt_coe_iff.2 (by linarith))
  have hyHat_sol : yHat ∈ constrLowerSolSet f h xBar :=
    mem_constrLowerSolSet_iff_le_constrLowerVal.2 ⟨hyHat_opt, hyHat_h⟩
  have hopt_le : constrOptBilevelVal F f H h xBar ≤ (F (xBar, yHat) : EReal) :=
    iInf₂_le yHat ⟨hyHat_H, hyHat_sol⟩
  have hF_le_α : (F (xBar, yHat) : EReal) ≤ (α : EReal) := by
    have hF_ereal : Tendsto (fun s ↦ (F (x_seq (ψ s), y_sub s) : EReal)) atTop
        (𝓝 (F (xBar, yHat) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hF_lim
    exact le_of_tendsto hF_ereal (Eventually.of_forall fun s ↦ hobj_ge (T₀ + ψ₂ s))
  exact lt_irrefl (α : EReal) (hα_lt.trans_le (hopt_le.trans hF_le_α))

/-- **Lemma 3 (`\label{lem3}`, general `J, J'`)**: under `BilevelAssumptions`, sequential
schedule conditions (Lemma 1), and joint strict lower-level feasibility approximation at `xBar ∈ X`,
if `x_seq → xBar` in `X`, then
`constrOptBilevelVal F f H h xBar ≤ liminf (fun k ↦ φ_k k (x_seq k)) atTop`. -/
theorem le_liminf_constrBvfsmApproxVal {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J J' : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    {X : Set E} (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {xBar : E} (hxBar : xBar ∈ X) {x_seq : ℕ → E}
    (hx_mem : ∀ k : ℕ, x_seq k ∈ X) (hx : Tendsto x_seq atTop (𝓝 xBar))
    (hstrict : ∀ y ∈ constrLowerFeasSet h xBar, ∀ ε > 0,
      ∃ z : Y, (∀ j' : Fin J', h j' (xBar, z) < 0) ∧ ‖z - y‖ < ε) :
    constrOptBilevelVal F f H h xBar ≤
      liminf (fun k ↦ constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k)
        (θ k) (μ k) (x_seq k)) atTop := by
  rcases hass with ⟨hne, hF, hf, hH, hh, hF_lb, _⟩
  exact le_liminf_constrBvfsmApproxVal_of_limsup_le hxBar (hne xBar hxBar)
    hF.continuous hf.continuous (fun j ↦ (hH j).continuous) (fun j' ↦ (hh j').continuous)
    hF_lb hP_H hP_h hP_f hθ_nn hx_mem hx
    (limsup_constrRegLowerVal_le hf.continuous (fun j' ↦ (hh j').continuous)
      hP_B hμ_lim hx hstrict)

/-- **Lemma 3 (`\label{lem3}`, single lower-level constraint `J' = 1`)**: under
`BilevelAssumptions`, at any `xBar ∈ X`,
`constrOptBilevelVal F f H h xBar ≤ liminf (fun k ↦ φ_k k (x_seq k)) atTop`. -/
theorem le_liminf_constrBvfsmApproxVal_of_finOne {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {J : ℕ} {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin 1 → E × Y → ℝ}
    {X : Set E} (hass : BilevelAssumptions F f H h X)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal} (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H) (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_nn : ∀ k : ℕ, 0 ≤ θ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {xBar : E} (hxBar : xBar ∈ X)
    {x_seq : ℕ → E} (hx_mem : ∀ k : ℕ, x_seq k ∈ X) (hx : Tendsto x_seq atTop (𝓝 xBar)) :
    constrOptBilevelVal F f H h xBar ≤
      liminf (fun k ↦ constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k)
        (θ k) (μ k) (x_seq k)) atTop := by
  rcases hass with ⟨hne, hF, hf, hH, hh, hF_lb, hnonmin⟩
  exact le_liminf_constrBvfsmApproxVal_of_limsup_le hxBar (hne xBar hxBar)
    hF.continuous hf.continuous (fun j ↦ (hH j).continuous) (fun j' ↦ (hh j').continuous)
    hF_lb hP_H hP_h hP_f hθ_nn hx_mem hx
    (limsup_constrRegLowerVal_le_of_finOne hf.continuous (hh 0).continuous hP_B hμ_lim hx
      (fun y hy ↦ hnonmin 0 xBar hxBar y hy))

/-- Lower-level value monotonicity `constrLowerVal f h x ≤ constrRegLowerVal f h P_B μ x`
for any nonnegative `μ ≥ 0` and any nonnegative barrier function `P_B` taking `⊤` on `[0, ∞)`. -/
theorem constrLowerVal_le_constrRegLowerVal {E Y : Type*} [SeminormedAddCommGroup Y] {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) {P_B : ℝ → EReal}
    (hP_B_nn : ∀ ω : ℝ, 0 ≤ P_B ω) (hP_B_top : ∀ ω : ℝ, 0 ≤ ω → P_B ω = ⊤)
    {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    constrLowerVal f h x ≤ constrRegLowerVal f h P_B μ x := by
  refine le_iInf fun y ↦ ?_
  by_cases hy : y ∈ constrLowerFeasSet h x
  · have hsum_nn : (0 : EReal) ≤ ∑ j' : Fin J', P_B (h j' (x, y)) :=
      Finset.sum_nonneg fun j' _ ↦ hP_B_nn _
    have hq_nn : (0 : EReal) ≤ (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (iInf₂_le y hy) hsum_nn) hq_nn
  · rw [mem_constrLowerFeasSet_iff] at hy
    push Not at hy
    obtain ⟨j₀, hj₀⟩ := hy
    have hsum_top : (∑ j' : Fin J', P_B (h j' (x, y))) = ⊤ :=
      ereal_nonneg_finset_sum_contains_top (fun j' ↦ hP_B_nn _) (hP_B_top _ hj₀.le)
    have hobj_top : (f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
        (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) = ⊤ := by
      rw [hsum_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hobj_top]
    exact le_top

/-- **Lemma 4**: for any `x : E`, if `P_B` is a sequential barrier schedule,
`P_H, P_h, P_f` satisfy `IsSeqPenaltyOrModifiedBarrier`, `0 ≤ μ k`, and `θ k → 0`, then
`limsup (fun k ↦ φ_k k x) atTop ≤ constrOptBilevelVal F f H h x`. -/
theorem limsup_constrBvfsmApproxVal_le {E Y : Type*} [SeminormedAddCommGroup Y] {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    {P_B P_H P_h P_f : ℕ → ℝ → EReal}
    (hP_B : IsSeqBarrier P_B)
    (hP_H : IsSeqPenaltyOrModifiedBarrier P_H)
    (hP_h : IsSeqPenaltyOrModifiedBarrier P_h)
    (hP_f : IsSeqPenaltyOrModifiedBarrier P_f)
    {θ μ : ℕ → ℝ} (hθ_lim : Tendsto θ atTop (𝓝 0)) (hμ_nn : ∀ k : ℕ, 0 ≤ μ k) (x : E) :
    limsup (fun k ↦ constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k)
      (θ k) (μ k) x) atTop ≤ constrOptBilevelVal F f H h x := by
  rw [constrOptBilevelVal_def]
  refine le_iInf₂ fun yBar ⟨hyBar_H, hyBar_sol⟩ ↦ ?_
  have hyBar_h : ∀ j' : Fin J', h j' (x, yBar) ≤ 0 := hyBar_sol.1
  have hyBar_val : (f (x, yBar) : EReal) ≤ constrLowerVal f h x :=
    (mem_constrLowerSolSet_iff_le_constrLowerVal.1 hyBar_sol).1
  have hP_f_le : ∀ k : ℕ,
      erealLift (P_f k) ((f (x, yBar) : EReal) - constrRegLowerVal f h (P_B k) (μ k) x) ≤
        P_f k 0 := fun k ↦ by
    have hval_k : (f (x, yBar) : EReal) ≤ constrRegLowerVal f h (P_B k) (μ k) x :=
      hyBar_val.trans (constrLowerVal_le_constrRegLowerVal f h
        (hP_B.1 k).2.1 (hP_B.1 k).2.2.1 (hμ_nn k) x)
    exact erealLift_monotone (hP_f.1 k).1 (ereal_sub_le_zero_of_coe_le hval_k)
  have hobj_le : ∀ k : ℕ,
      constrBvfsmApproxVal F f H h (P_B k) (P_H k) (P_h k) (P_f k) (θ k) (μ k) x ≤
        (F (x, yBar) : EReal) +
          (∑ j : Fin J, P_H k (H j (x, yBar))) +
          (∑ j' : Fin J', P_h k (h j' (x, yBar))) +
          P_f k 0 + (((θ k / 2) * ‖yBar‖ ^ 2 : ℝ) : EReal) := fun k ↦
    (iInf_le _ yBar).trans (add_le_add (add_le_add le_rfl (hP_f_le k)) le_rfl)
  have hH_lim : Tendsto (fun k ↦ ∑ j : Fin J, P_H k (H j (x, yBar))) atTop (𝓝 0) :=
    ereal_nonneg_finset_sum_tendsto_zero
      (fun j k ↦ (hP_H.1 k).2.1 _) (fun j ↦ hP_H.2.1 (H j (x, yBar)) (hyBar_H j))
  have hh_lim : Tendsto (fun k ↦ ∑ j' : Fin J', P_h k (h j' (x, yBar))) atTop (𝓝 0) :=
    ereal_nonneg_finset_sum_tendsto_zero
      (fun j' k ↦ (hP_h.1 k).2.1 _) (fun j' ↦ hP_h.2.1 (h j' (x, yBar)) (hyBar_h j'))
  have hf_lim : Tendsto (fun k ↦ P_f k 0) atTop (𝓝 0) := hP_f.2.1 0 le_rfl
  have hq_lim : Tendsto (fun k ↦ (((θ k / 2) * ‖yBar‖ ^ 2 : ℝ) : EReal)) atTop (𝓝 0) :=
    (continuous_coe_real_ereal.tendsto 0).comp (by simpa using (hθ_lim.div_const 2).mul_const _)
  have hs4 : Tendsto
      (fun k ↦ (F (x, yBar) : EReal) + (∑ j : Fin J, P_H k (H j (x, yBar))) +
        (∑ j' : Fin J', P_h k (h j' (x, yBar))) + P_f k 0 +
        (((θ k / 2) * ‖yBar‖ ^ 2 : ℝ) : EReal))
      atTop (𝓝 (F (x, yBar) : EReal)) :=
    tendsto_ereal_add_zero
      (tendsto_ereal_add_zero
        (tendsto_ereal_add_zero (tendsto_ereal_add_zero tendsto_const_nhds hH_lim) hh_lim) hf_lim)
      hq_lim
  exact (limsup_le_limsup (Eventually.of_forall hobj_le)).trans_eq hs4.limsup_eq

end LiminfAndLimsupBounds

end Papers.arxiv_2110_04974
