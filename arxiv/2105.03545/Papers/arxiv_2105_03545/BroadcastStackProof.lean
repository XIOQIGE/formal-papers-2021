module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales Ponce, "The Pony Express Communication Problem", arXiv:2105.03545,
   https://arxiv.org/abs/2105.03545. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03545.BroadcastStack

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 Tier-Grouped Monotone-Stack Soundness and Completeness

This module proves the inductive tier-by-tier soundness and completeness of `hbFrontStackM`
defined in `BroadcastStack.lean`.

## Main results

- `hbFrontStackM_map_fst`: exact ordered membership of right-side robots in the output of
  `hbFrontStackM`.
- `hbFrontStackM_sound`: every returned `(w, (tW, mW))` is realized either directly at `mW = 0` or
  by a nonempty `Nodup` `ValidPlan` using strictly slower robots in `ord` with exact
  `L.x1 = p - v * L.t1` on `R_+`.
- `hbFrontStackM_complete`: `(tW, mW)` dominates every valid strictly-slower relay plan in `ord`
  that reaches `w`'s leftward cone with `m ≥ 0`.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-- Split a nonempty `ValidPlan` at its last leg (`legs = pre ++ [L]`). -/
private theorem validPlan_split_last {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ x₁ t₁ : ℝ} (h : ValidPlan r legs x₀ t₀ x₁ t₁) (hne : legs ≠ []) :
    ∃ (pre : List (RelayLeg n)) (L : RelayLeg n),
      legs = pre ++ [L] ∧ ValidPlan r pre x₀ t₀ L.x1 L.t1 ∧
      ValidLeg r L ∧ L.x2 = x₁ ∧ L.t2 = t₁ := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | @cons L rest x₀ t₀ x₁ t₁ hx ht hleg hrest ih =>
    cases rest with
    | nil =>
      cases hrest with
      | nil hx' ht' _ =>
        exact ⟨[], L, rfl, .nil hx.symm ht.symm (ht ▸ (validLeg_iff.mp hleg).1), hleg, hx', ht'⟩
    | cons L2 rest2 =>
      obtain ⟨pre, Llast, heq, hpre, hLlast, hx2, ht2⟩ := ih (List.cons_ne_nil _ _)
      exact ⟨L :: pre, Llast, by rw [heq]; rfl, .cons hx ht hleg hpre, hLlast, hx2, ht2⟩

/-- Core tier-step invariant preservation for `processTierM`. -/
private theorem processTierM_inv {n : ℕ} {r : Fin n → Robot} {v : ℝ}
    {S tier tierR tierL : List (Fin n)} {st : List HBSeg}
    (hv_pos : 0 < v)
    (hch : HBChainInv st) (hsnd : HBStackSound r S st) (hdom : HBStackDom r S st)
    (hS_v : ∀ i ∈ S, (r i).speed < v) (hst_v : ∀ s ∈ st, s.vel < v)
    (htier_R : ∀ w ∈ tierR, w ∈ tier ∧ (r w).speed = v ∧ 0 ≤ (r w).pos)
    (htier_L : ∀ l ∈ tierL, l ∈ tier ∧ (r l).speed = v ∧ (r l).pos < 0)
    (htier_cov : ∀ i ∈ tier, (0 ≤ (r i).pos → i ∈ tierR) ∧ ((r i).pos < 0 → i ∈ tierL))
    (hsortR : tierR.Pairwise (fun a b ↦ (r b).pos ≤ (r a).pos))
    (hsortL : tierL.Pairwise (fun a b ↦ (r b).pos ≤ (r a).pos)) :
    let out := (processTierM r v tierR tierL st).ret
    HBChainInv out.1 ∧
    HBStackSound r (S ++ tier) out.1 ∧
    HBStackDom r (S ++ tier) out.1 ∧
    (∀ s ∈ out.1, s.vel ≤ v) ∧
    out.2.map Prod.fst = tierR ∧
    (∀ p ∈ out.2,
      let stP := (popRightM (r p.1).pos v st).ret
      p.2.1 = meetRight (r p.1).pos v stP ∧ p.2.2 = stackChain stP) := by
  have hRM := processTierRM_spec (r := r) (v := v) (st := st)
    (fun w hw ↦ (htier_R w hw).2.1) (fun w hw ↦ (htier_R w hw).2.2) hsortR
  have htier_leg_dom : ∀ (bMax : ℝ),
      (∀ w ∈ tierR, (meetRight (r w).pos v (popRightM (r w).pos v st).ret).2 -
        v * (meetRight (r w).pos v (popRightM (r w).pos v st).ret).1 ≤ bMax) →
      (∀ l ∈ tierL, (r l).pos ≤ bMax) →
      ∀ (legs : List (RelayLeg n)) (t₀ m t : ℝ),
        ValidPlan r legs 0 t₀ m t → legs ≠ [] → 0 ≤ m →
        (∀ L ∈ legs, L.rob ∈ S ++ tier) →
        (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) →
        (∃ L ∈ legs, L.rob ∈ tier) →
        m - v * t ≤ bMax := by
    intro bMax hbR hbL legs t₀ m t hplan hne _ hmem hstrict ⟨L0, hL0, hL0_tier⟩
    obtain ⟨pre, Llast, heq, hpre, hLlast, hx2, ht2⟩ := validPlan_split_last hplan hne
    have hlast_tier : Llast.rob ∈ tier := by
      rcases List.mem_append.mp (hmem Llast (heq ▸ List.mem_append_right _ List.mem_cons_self)) with
        hS | hT
      · exfalso
        have hlt_last : (r Llast.rob).speed < v := hS_v _ hS
        have hL0_v : (r L0.rob).speed = v := by
          rcases le_or_gt 0 (r L0.rob).pos with hp | hp
          · exact (htier_R _ ((htier_cov _ hL0_tier).1 hp)).2.1
          · exact (htier_L _ ((htier_cov _ hL0_tier).2 hp)).2.1
        rw [heq] at hL0 hstrict
        rcases List.mem_append.mp hL0 with hL0_pre | hL0_last
        · rw [List.map_append, List.pairwise_append] at hstrict
          have hlt := hstrict.2.2 _ (List.mem_map.mpr ⟨L0, hL0_pre, rfl⟩)
            _ (List.mem_singleton.mpr rfl)
          linarith
        · rw [List.mem_singleton.mp hL0_last] at hL0_v; linarith
      · exact hT
    have hpre_S : ∀ M ∈ pre, M.rob ∈ S := by
      intro M hM
      rcases List.mem_append.mp (hmem M (heq ▸ List.mem_append_left _ hM)) with hS | hT
      · exact hS
      · exfalso
        have hMv : (r M.rob).speed = v := by
          rcases le_or_gt 0 (r M.rob).pos with hp | hp
          · exact (htier_R _ ((htier_cov _ hT).1 hp)).2.1
          · exact (htier_L _ ((htier_cov _ hT).2 hp)).2.1
        have hLv : (r Llast.rob).speed = v := by
          rcases le_or_gt 0 (r Llast.rob).pos with hp | hp
          · exact (htier_R _ ((htier_cov _ hlast_tier).1 hp)).2.1
          · exact (htier_L _ ((htier_cov _ hlast_tier).2 hp)).2.1
        rw [heq, List.map_append, List.pairwise_append] at hstrict
        have hlt := hstrict.2.2 _ (List.mem_map.mpr ⟨M, hM, rfl⟩)
          _ (List.mem_singleton.mpr rfl)
        linarith
    have hpre_strict : (pre.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) := by
      rw [heq, List.map_append, List.pairwise_append] at hstrict; exact hstrict.1
    have hLlast' := validLeg_iff.mp hLlast
    rcases le_or_gt 0 (r Llast.rob).pos with hp | hp
    · have hwR : Llast.rob ∈ tierR := (htier_cov _ hlast_tier).1 hp
      have hvL : (r Llast.rob).speed = v := (htier_R _ hwR).2.1
      have hmove : m - Llast.x1 ≤ v * (t - Llast.t1) := by
        have h1 := (abs_le.mp hLlast'.2.2.2).2
        rw [hx2, ht2, hvL] at h1; exact h1
      have hinit_lo : (r Llast.rob).pos - v * Llast.t1 ≤ Llast.x1 := by
        have h1 := (abs_le.mp hLlast'.2.2.1).1
        rw [hvL] at h1; linarith
      have hms := meetRight_spec hp hv_pos hch hst_v
      have htriv : -(r Llast.rob).pos ≤
          (meetRight (r Llast.rob).pos v (popRightM (r Llast.rob).pos v st).ret).2 -
            v * (meetRight (r Llast.rob).pos v (popRightM (r Llast.rob).pos v st).ret).1 := by
        linarith [hms.2.1, hms.2.2.1]
      have hbound_w := hbR Llast.rob hwR
      cases hpre_case : pre with
      | nil =>
        cases (hpre_case ▸ hpre) with
        | nil hx0 _ _ => have hx1 : Llast.x1 = 0 := hx0.symm; linarith
      | cons M0 Mrest =>
        by_cases hx1_nn : 0 ≤ Llast.x1
        · obtain ⟨s, hs, hdom_s⟩ := (hbStackDom_iff.mp hdom) pre t₀ Llast.x1 Llast.t1 hpre
            (by rw [hpre_case]; exact List.cons_ne_nil _ _) hx1_nn hpre_S hpre_strict
          have hq := hms.2.2.2.2.1 s hs Llast.t1 (le_trans hx1_nn hdom_s) (le_trans hinit_lo hdom_s)
          linarith
        · have hx1_neg : Llast.x1 < 0 := not_le.mp hx1_nn
          linarith
    · have hlL : Llast.rob ∈ tierL := (htier_cov _ hlast_tier).2 hp
      have hvL : (r Llast.rob).speed = v := (htier_L _ hlL).2.1
      have h1 := (abs_le.mp hLlast'.2.2.1).2
      have h2 := (abs_le.mp hLlast'.2.2.2).2
      rw [hx2, ht2, hvL] at h2; rw [hvL] at h1
      have hbl := hbL Llast.rob hlL
      linarith
  have hwLast_dom_R : ∀ (wLast : Fin n), tierR.getLast? = some wLast →
      ∀ w ∈ tierR,
        (meetRight (r w).pos v (popRightM (r w).pos v st).ret).2 -
          v * (meetRight (r w).pos v (popRightM (r w).pos v st).ret).1 ≤
        (meetRight (r wLast).pos v (popRightM (r wLast).pos v st).ret).2 -
          v * (meetRight (r wLast).pos v (popRightM (r wLast).pos v st).ret).1 := by
    intro wLast hlast w hw
    have hwL_mem : wLast ∈ tierR := List.mem_of_getLast? hlast
    have hpos_le : (r wLast).pos ≤ (r w).pos := by
      have hne : tierR ≠ [] := List.ne_nil_of_mem hw
      have heq := List.dropLast_append_getLast hne
      have hgl : tierR.getLast hne = wLast :=
        Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne, hlast])
      rw [hgl] at heq
      rw [← heq] at hw hsortR
      rcases List.mem_append.mp hw with hdl | hlst
      · exact (List.pairwise_append.mp hsortR).2.2 w hdl wLast List.mem_cons_self
      · rw [List.mem_singleton.mp hlst]
    have hmsW := meetRight_spec (htier_R w hw).2.2 hv_pos hch hst_v
    have hmsL := meetRight_spec (htier_R wLast hwL_mem).2.2 hv_pos hch hst_v
    set stW := (popRightM (r w).pos v st).ret
    set stL := (popRightM (r wLast).pos v st).ret
    cases hstW : stW with
    | nil =>
      have hW0 : (meetRight (r w).pos v []).2 - v * (meetRight (r w).pos v []).1 =
          -(r w).pos := by
        simp only [meetRight_nil]; field_simp [hv_pos.ne']; ring
      have htriv : -(r wLast).pos ≤ (meetRight (r wLast).pos v stL).2 -
          v * (meetRight (r wLast).pos v stL).1 := by
        linarith [hmsL.2.1, hmsL.2.2.1]
      linarith
    | cons topW tlW =>
      obtain ⟨popW, hspW, _, _⟩ := popRightM_split (r w).pos v st
      have htopW_st : topW ∈ st := by
        rw [hspW]
        exact List.mem_append_right _ (by
          rw [show (popRightM (r w).pos v st).ret = stW from rfl, hstW]
          exact List.mem_cons_self)
      have heval : evalHBSeg topW (meetRight (r w).pos v (topW :: tlW)).1 =
          (meetRight (r w).pos v (topW :: tlW)).2 := (meetRight_cons_snd _ _ _ _).symm
      have hmsW1 : 0 ≤ (meetRight (r w).pos v (topW :: tlW)).2 := by
        simpa [stW, hstW] using hmsW.2.1
      have hmsW2 : (r w).pos - v * (meetRight (r w).pos v (topW :: tlW)).1 =
          (meetRight (r w).pos v (topW :: tlW)).2 := by
        simpa [stW, hstW] using hmsW.2.2.1
      have hq := hmsL.2.2.2.2.1 topW htopW_st (meetRight (r w).pos v (topW :: tlW)).1
        (by rw [heval]; exact hmsW1) (by rw [heval]; linarith)
      rw [heval] at hq
      exact hq.2
  have hS_dom_right : ∀ (wLast : Fin n), wLast ∈ tierR →
      let stR := (popRightM (r wLast).pos v st).ret
      let ptR := meetRight (r wLast).pos v stR
      ∀ s ∈ st, ∀ t : ℝ, 0 ≤ evalHBSeg s t →
        evalHBSeg s t ≤ evalHBSeg { tS := ptR.1, mS := ptR.2, vel := v } t ∨
        ∃ s' ∈ stR, evalHBSeg s t ≤ evalHBSeg s' t := by
    intro wLast hwL stR ptR s hs t hev
    have hms := meetRight_spec (htier_R wLast hwL).2.2 hv_pos hch hst_v
    rcases le_or_gt ptR.1 t with hge | hlt
    · left
      have h1 := hms.2.2.2.2.2 s hs t hge
      rw [evalHBSeg_eq { tS := ptR.1, mS := ptR.2, vel := v } t]
      dsimp only [ptR, stR]
      linarith
    · right
      obtain ⟨popR, hspR, hpopR, _⟩ := popRightM_split (r wLast).pos v st
      cases hstR_c : stR with
      | nil =>
        exfalso
        have hne : st ≠ [] := List.ne_nil_of_mem hs
        have hbot_mem : st.getLast hne ∈ popR := by
          have hm : st.getLast hne ∈ popR ++ stR := by rw [← hspR]; exact List.getLast_mem hne
          rw [hstR_c, List.append_nil] at hm; exact hm
        have hbot_pop := hpopR _ hbot_mem
        have hbot_m0 : (st.getLast hne).mS = 0 := hch.last_mS_eq_zero hne
        have hpt_eq : ptR.1 = (r wLast).pos / v := by simp [ptR, hstR_c, meetRight_nil]
        have hpt_le_bot : ptR.1 ≤ (st.getLast hne).tS := by
          rw [hpt_eq, div_le_iff₀ hv_pos]; linarith
        have hbot_le_t : (st.getLast hne).tS ≤ t := by
          by_contra hlt2
          linarith [hch.eval_neg_of_lt_bot hne (not_le.mp hlt2) s hs]
        linarith
      | cons topR tlR =>
        rw [hspR, show (popRightM (r wLast).pos v st).ret = stR from rfl, hstR_c] at hs
        rcases List.mem_append.mp hs with hsp | hsr
        · refine ⟨topR, List.mem_cons_self, ?_⟩
          have hpop_ge : ∀ x ∈ popR, ptR.1 ≤ x.tS := by
            have h1 := HBChainInv.popped_right_tS_ge
              (by
                rw [← hstR_c, show stR = (popRightM (r wLast).pos v st).ret from rfl, ← hspR]
                exact hch)
              hv_pos hpopR
            simpa [ptR, hstR_c] using h1
          exact HBChainInv.popped_le_head
            (by
              rw [← hstR_c, show stR = (popRightM (r wLast).pos v st).ret from rfl, ← hspR]
              exact hch)
            (fun x hx ↦ le_trans hlt.le (hpop_ge x hx)) s hsp
        · exact ⟨s, hsr, le_rfl⟩
  dsimp only
  rw [processTierM_ret]
  cases hL_case : tierL with
  | nil =>
    cases hlast : tierR.getLast? with
    | none =>
      have hR_nil : tierR = [] := by
        cases tierR with | nil => rfl | cons _ _ => simp at hlast
      have hRM' := hRM.2.2; rw [hlast] at hRM'
      have htier_nil : tier = [] := by
        cases tier with
        | nil => rfl
        | cons a _ =>
          rcases le_or_gt 0 (r a).pos with hp | hp
          · have hm := (htier_cov a List.mem_cons_self).1 hp
            rw [hR_nil] at hm; cases hm
          · have hm := (htier_cov a List.mem_cons_self).2 hp
            rw [hL_case] at hm; cases hm
      simp only [hRM'.1, hRM'.2, htier_nil, List.append_nil]
      exact ⟨hch, hsnd, hdom, (fun s hs ↦ (hst_v s hs).le), hRM.1, hRM.2.1⟩
    | some wLast =>
      have hRM' := hRM.2.2; rw [hlast] at hRM'
      have hwL_mem : wLast ∈ tierR := List.mem_of_getLast? hlast
      have hms := meetRight_spec (htier_R wLast hwL_mem).2.2 hv_pos hch hst_v
      dsimp only
      rw [hRM'.2, hRM'.1]
      refine ⟨hms.2.2.2.1.replace_chain _,
        stackSound_push_right hsnd hch hS_v hst_v (htier_R wLast hwL_mem).1
          (htier_R wLast hwL_mem).2.2 (htier_R wLast hwL_mem).2.1 rfl,
        ?_, ?_, hRM.1, hRM.2.1⟩
      · rw [hbStackDom_iff]
        intro legs t₀ m t hplan hne hm hmem hstrict
        by_cases hhit : ∃ L ∈ legs, L.rob ∈ tier
        · have hb := htier_leg_dom
            ((meetRight (r wLast).pos v (popRightM (r wLast).pos v st).ret).2 -
              v * (meetRight (r wLast).pos v (popRightM (r wLast).pos v st).ret).1)
            (hwLast_dom_R wLast hlast) (fun l hl ↦ by rw [hL_case] at hl; cases hl)
            legs t₀ m t hplan hne hm hmem hstrict hhit
          refine ⟨_, List.mem_cons_self, ?_⟩
          rw [evalHBSeg_eq]; linarith
        · have hS_all : ∀ L ∈ legs, L.rob ∈ S := fun L hL ↦ by
            rcases List.mem_append.mp (hmem L hL) with h1 | h2
            · exact h1
            · exact False.elim (hhit ⟨L, hL, h2⟩)
          obtain ⟨s, hs, hle_s⟩ := (hbStackDom_iff.mp hdom) legs t₀ m t hplan hne hm hS_all hstrict
          rcases hS_dom_right wLast hwL_mem s hs t (le_trans hm hle_s) with h1 | ⟨s', hs', h2⟩
          · exact ⟨_, List.mem_cons_self, by
              simp only [evalHBSeg_eq] at h1 hle_s ⊢; exact le_trans hle_s h1⟩
          · exact ⟨s', List.mem_cons_of_mem _ hs', le_trans hle_s h2⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact le_rfl
        · obtain ⟨popR, hspR, _, _⟩ := popRightM_split (r wLast).pos v st
          exact (hst_v s (by rw [hspR]; exact List.mem_append_right _ hs')).le
  | cons l ls =>
    have hl_mem : l ∈ tierL := hL_case ▸ List.mem_cons_self
    have hl_max : ∀ l' ∈ tierL, (r l').pos ≤ (r l).pos := by
      intro l' hl'
      rw [hL_case] at hl' hsortL
      rcases List.mem_cons.mp hl' with rfl | hl''
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsortL).1 l' hl''
    cases hlast : tierR.getLast? with
    | none =>
      have hR_nil : tierR = [] := by
        cases tierR with | nil => rfl | cons _ _ => simp at hlast
      have hRM' := hRM.2.2; rw [hlast] at hRM'
      have hml := meetLeft_spec (htier_L l hl_mem).2.2 hv_pos hch hst_v
      dsimp only
      rw [hRM'.2, hRM'.1]
      refine ⟨hml.2.2.2.1.replace_chain _,
        stackSound_push_left hsnd hch hS_v hst_v (htier_L l hl_mem).1
          (htier_L l hl_mem).2.2 (htier_L l hl_mem).2.1 rfl,
        ?_, ?_, hRM.1, hRM.2.1⟩
      · rw [hbStackDom_iff]
        intro legs t₀ m t hplan hne hm hmem hstrict
        by_cases hhit : ∃ L ∈ legs, L.rob ∈ tier
        · have hb := htier_leg_dom (r l).pos
            (fun w hw ↦ by rw [hR_nil] at hw; cases hw) hl_max
            legs t₀ m t hplan hne hm hmem hstrict hhit
          refine ⟨_, List.mem_cons_self, ?_⟩
          rw [evalHBSeg_eq]; linarith [hml.2.2.1]
        · have hS_all : ∀ L ∈ legs, L.rob ∈ S := fun L hL ↦ by
            rcases List.mem_append.mp (hmem L hL) with h1 | h2
            · exact h1
            · exact False.elim (hhit ⟨L, hL, h2⟩)
          obtain ⟨s, hs, hle_s⟩ := (hbStackDom_iff.mp hdom) legs t₀ m t hplan hne hm hS_all hstrict
          rcases hml.2.2.2.2 s hs t (le_trans hm hle_s) with h1 | ⟨s', hs', h2⟩
          · exact ⟨_, List.mem_cons_self, by
              simp only [evalHBSeg_eq] at h1 hle_s ⊢; exact le_trans hle_s h1⟩
          · exact ⟨s', List.mem_cons_of_mem _ hs', le_trans hle_s h2⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact le_rfl
        · obtain ⟨popL, hspL, _, _⟩ := popLeftM_split (r l).pos v st
          exact (hst_v s (by rw [hspL]; exact List.mem_append_right _ hs')).le
    | some wLast =>
      have hRM' := hRM.2.2; rw [hlast] at hRM'
      have hwL_mem : wLast ∈ tierR := List.mem_of_getLast? hlast
      have hms := meetRight_spec (htier_R wLast hwL_mem).2.2 hv_pos hch hst_v
      dsimp only
      rw [hRM'.2, hRM'.1]
      set stR := (popRightM (r wLast).pos v st).ret
      set ptR := meetRight (r wLast).pos v stR
      by_cases hcmp : (r l).pos ≤ ptR.2 - v * ptR.1
      · simp only [hcmp, ↓reduceIte]
        refine ⟨hms.2.2.2.1.replace_chain _,
          stackSound_push_right hsnd hch hS_v hst_v (htier_R wLast hwL_mem).1
            (htier_R wLast hwL_mem).2.2 (htier_R wLast hwL_mem).2.1 rfl,
          ?_, ?_, hRM.1, hRM.2.1⟩
        · rw [hbStackDom_iff]
          intro legs t₀ m t hplan hne hm hmem hstrict
          by_cases hhit : ∃ L ∈ legs, L.rob ∈ tier
          · have hb := htier_leg_dom (ptR.2 - v * ptR.1)
              (hwLast_dom_R wLast hlast) (fun l' hl' ↦ le_trans (hl_max l' hl') hcmp)
              legs t₀ m t hplan hne hm hmem hstrict hhit
            refine ⟨_, List.mem_cons_self, ?_⟩
            rw [evalHBSeg_eq]; linarith
          · have hS_all : ∀ L ∈ legs, L.rob ∈ S := fun L hL ↦ by
              rcases List.mem_append.mp (hmem L hL) with h1 | h2
              · exact h1
              · exact False.elim (hhit ⟨L, hL, h2⟩)
            obtain ⟨s, hs, hle_s⟩ :=
              (hbStackDom_iff.mp hdom) legs t₀ m t hplan hne hm hS_all hstrict
            rcases hS_dom_right wLast hwL_mem s hs t (le_trans hm hle_s) with h1 | ⟨s', hs', h2⟩
            · exact ⟨_, List.mem_cons_self, by
              simp only [evalHBSeg_eq] at h1 hle_s ⊢; exact le_trans hle_s h1⟩
            · exact ⟨s', List.mem_cons_of_mem _ hs', le_trans hle_s h2⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact le_rfl
          · obtain ⟨popR, hspR, _, _⟩ := popRightM_split (r wLast).pos v st
            exact (hst_v s (by rw [hspR]; exact List.mem_append_right _ hs')).le
      · have hlt_RL : ptR.2 - v * ptR.1 < (r l).pos := not_le.mp hcmp
        have hpop_same : (popLeftM (r l).pos v stR).ret = (popLeftM (r l).pos v st).ret := by
          obtain ⟨popR, hspR, hpopR, _⟩ := popRightM_split (r wLast).pos v st
          rw [hspR, show (popRightM (r wLast).pos v st).ret = stR from rfl]
          symm
          rw [popLeftM_append]
          intro s hs_pop
          have hs_st : s ∈ st := by rw [hspR]; exact List.mem_append_left _ hs_pop
          cases hstR_c : stR with
          | nil =>
            have hne : st ≠ [] := List.ne_nil_of_mem hs_st
            have hbot_mem : st.getLast hne ∈ popR := by
              have hm : st.getLast hne ∈ popR ++ stR := by rw [← hspR]; exact List.getLast_mem hne
              rw [hstR_c, List.append_nil] at hm; exact hm
            have hbot_pop := hpopR _ hbot_mem
            have hbot_m0 : (st.getLast hne).mS = 0 := hch.last_mS_eq_zero hne
            have hint := hch.intercept_le_bot hne hst_v s hs_st
            have hpt_eq : ptR.2 - v * ptR.1 = -(r wLast).pos := by
              simp only [ptR, hstR_c, meetRight_nil]; field_simp [hv_pos.ne']; ring
            linarith
          | cons topR tlR =>
            have hpop_t_ge : ptR.1 ≤ s.tS := by
              have h1 := HBChainInv.popped_right_tS_ge
                (by
                  rw [← hstR_c, show stR = (popRightM (r wLast).pos v st).ret from rfl, ← hspR]
                  exact hch)
                hv_pos hpopR s hs_pop
              simpa [ptR, hstR_c] using h1
            have hle_pt := hms.2.2.2.2.2 s hs_st s.tS hpop_t_ge
            rw [evalHBSeg_eq, sub_self, mul_zero, add_zero] at hle_pt
            linarith
        have hml := meetLeft_spec (htier_L l hl_mem).2.2 hv_pos hch hst_v
        simp only [hcmp, ↓reduceIte, hpop_same]
        refine ⟨hml.2.2.2.1.replace_chain _,
          stackSound_push_left hsnd hch hS_v hst_v (htier_L l hl_mem).1
            (htier_L l hl_mem).2.2 (htier_L l hl_mem).2.1 rfl,
          ?_, ?_, hRM.1, hRM.2.1⟩
        · rw [hbStackDom_iff]
          intro legs t₀ m t hplan hne hm hmem hstrict
          by_cases hhit : ∃ L ∈ legs, L.rob ∈ tier
          · have hb := htier_leg_dom (r l).pos
              (fun w hw ↦ le_trans (hwLast_dom_R wLast hlast w hw) hlt_RL.le) hl_max
              legs t₀ m t hplan hne hm hmem hstrict hhit
            refine ⟨_, List.mem_cons_self, ?_⟩
            rw [evalHBSeg_eq]; linarith [hml.2.2.1]
          · have hS_all : ∀ L ∈ legs, L.rob ∈ S := fun L hL ↦ by
              rcases List.mem_append.mp (hmem L hL) with h1 | h2
              · exact h1
              · exact False.elim (hhit ⟨L, hL, h2⟩)
            obtain ⟨s, hs, hle_s⟩ :=
              (hbStackDom_iff.mp hdom) legs t₀ m t hplan hne hm hS_all hstrict
            rcases hml.2.2.2.2 s hs t (le_trans hm hle_s) with h1 | ⟨s', hs', h2⟩
            · exact ⟨_, List.mem_cons_self, by
              simp only [evalHBSeg_eq] at h1 hle_s ⊢; exact le_trans hle_s h1⟩
            · exact ⟨s', List.mem_cons_of_mem _ hs', le_trans hle_s h2⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact le_rfl
          · obtain ⟨popL, hspL, _, _⟩ := popLeftM_split (r l).pos v st
            exact (hst_v s (by rw [hspL]; exact List.mem_append_right _ hs')).le

private theorem takeTierM_spec {n : ℕ} {r : Fin n → Robot} {v : ℝ} {ord : List (Fin n)}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true))
    (hge : ∀ x ∈ ord, v ≤ (r x).speed) :
    let res := (takeTierM r v ord).ret
    ∃ tier : List (Fin n),
      ord = tier ++ res.2.2 ∧
      res.1 = tier.filter (fun i ↦ decide (0 ≤ (r i).pos)) ∧
      res.2.1 = tier.filter (fun i ↦ decide ((r i).pos < 0)) ∧
      (∀ x ∈ tier, (r x).speed = v) ∧
      (∀ x ∈ res.2.2, v < (r x).speed) ∧
      res.1.Pairwise (fun a b ↦ (r b).pos ≤ (r a).pos) ∧
      res.2.1.Pairwise (fun a b ↦ (r b).pos ≤ (r a).pos) := by
  induction ord with
  | nil =>
    dsimp only
    rw [takeTierM_ret_nil]
    exact ⟨[], rfl, rfl, rfl, (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
      List.Pairwise.nil, List.Pairwise.nil⟩
  | cons i rest ih =>
    have hsort_c := List.pairwise_cons.mp hsort
    dsimp only
    rw [takeTierM_ret_cons]
    by_cases hv : (r i).speed = v
    · obtain ⟨tier, heq, hR, hL, htv, hremv, hsR, hsL⟩ :=
        ih hsort_c.2 (fun x hx ↦ hge x (List.mem_cons_of_mem _ hx))
      have hi_pos_ge : ∀ x ∈ tier, (r x).pos ≤ (r i).pos := by
        intro x hx
        have hx_rest : x ∈ rest := by rw [heq]; exact List.mem_append_left _ hx
        have ho := (hbOrder_eq_true r i x).mp (hsort_c.1 x hx_rest)
        rcases ho with hlt | ⟨_, hp⟩
        · linarith [htv x hx]
        · exact hp
      simp only [hv, ↓reduceIte]
      by_cases hp : 0 ≤ (r i).pos
      · have hnot : ¬((r i).pos < 0) := not_lt.mpr hp
        simp only [hp, ↓reduceIte]
        refine ⟨i :: tier, by rw [List.cons_append, ← heq], by simp [hR, hp], by simp [hL, hnot],
          ?_, hremv, ?_, hsL⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hv
          · exact htv x hx'
        · rw [List.pairwise_cons]
          refine ⟨fun x hx ↦ hi_pos_ge x (by rw [hR] at hx; exact (List.mem_filter.mp hx).1), hsR⟩
      · have hlt : (r i).pos < 0 := not_le.mp hp
        simp only [hp, ↓reduceIte]
        refine ⟨i :: tier, by rw [List.cons_append, ← heq], by simp [hR, hp], by simp [hL, hlt],
          ?_, hremv, hsR, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hv
          · exact htv x hx'
        · rw [List.pairwise_cons]
          refine ⟨fun x hx ↦ hi_pos_ge x (by rw [hL] at hx; exact (List.mem_filter.mp hx).1), hsL⟩
    · simp only [hv, ↓reduceIte]
      refine ⟨[], rfl, rfl, rfl, (fun _ h ↦ nomatch h), ?_, List.Pairwise.nil, List.Pairwise.nil⟩
      intro x hx
      have hi_gt : v < (r i).speed := lt_of_le_of_ne (hge i List.mem_cons_self) (Ne.symm hv)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hi_gt
      · have ho := (hbOrder_eq_true r i x).mp (hsort_c.1 x hx')
        rcases ho with hlt | ⟨heq, _⟩
        · exact lt_trans hi_gt hlt
        · exact heq ▸ hi_gt

private theorem hbFrontLoopM_spec {n : ℕ} {r : Fin n → Robot} {S ord : List (Fin n)}
    {st : List HBSeg}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true))
    (hch : HBChainInv st) (hsnd : HBStackSound r S st) (hdom : HBStackDom r S st)
    (hS_lt : ∀ i ∈ S, ∀ j ∈ ord, (r i).speed < (r j).speed)
    (hst_lt : ∀ s ∈ st, ∀ j ∈ ord, s.vel < (r j).speed) :
    let res := (hbFrontLoopM r ord st).ret.2
    res.map Prod.fst = ord.filter (fun i ↦ decide (0 ≤ (r i).pos)) ∧
    ∀ p ∈ res,
      p.1 ∈ ord ∧ 0 ≤ (r p.1).pos ∧ 0 ≤ p.2.1.1 ∧ 0 ≤ p.2.1.2 ∧
      (r p.1).pos - (r p.1).speed * p.2.1.1 = p.2.1.2 ∧
      p.2.2.Nodup ∧ (∀ k ∈ p.2.2, ∃ i ∈ S ++ ord, i.val = k) ∧
      ((p.2.1.2 = 0 ∧ p.2.2 = []) ∨
        ∃ (legs : List (RelayLeg n)) (t₀ : ℝ),
          ValidPlan r legs 0 t₀ p.2.1.2 p.2.1.1 ∧ legs ≠ [] ∧
          (∀ L ∈ legs, L.rob ∈ S ++ ord ∧ (r L.rob).speed < (r p.1).speed ∧
            (0 ≤ (r L.rob).pos → L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1)) ∧
          (legs.map (·.rob)).Nodup ∧
          (∀ u : Fin n, u.val ∈ p.2.2 ↔ ∃ L ∈ legs, L.rob = u)) ∧
      (∀ (legs : List (RelayLeg n)) (t₀ m t : ℝ),
        ValidPlan r legs 0 t₀ m t → legs ≠ [] → 0 ≤ m →
        (∀ L ∈ legs, L.rob ∈ S ++ ord ∧ (r L.rob).speed < (r p.1).speed) →
        (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) →
        (r p.1).pos - (r p.1).speed * t ≤ m →
        p.2.1.1 ≤ t ∧ m - (r p.1).speed * t ≤ p.2.1.2 - (r p.1).speed * p.2.1.1) := by
  induction hlen : ord.length using Nat.strong_induction_on generalizing S ord st with
  | ind k ih =>
    cases ord with
    | nil =>
      simp only [hbFrontLoopM_nil, TimeM.ret_pure, List.map_nil, List.filter_nil, List.not_mem_nil,
        false_implies, implies_true, and_self]
    | cons i rest =>
      have hsort_c := List.pairwise_cons.mp hsort
      set v := (r i).speed
      have hge_rest : ∀ x ∈ rest, v ≤ (r x).speed := by
        intro x hx
        have ho := (hbOrder_eq_true r i x).mp (hsort_c.1 x hx)
        rcases ho with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      obtain ⟨tier0, heq0, hR0, hL0, htv0, hremv, hsR0, hsL0⟩ := takeTierM_spec hsort_c.2 hge_rest
      set tt := (takeTierM r v rest).ret
      set tier := i :: tier0
      set tierR := if 0 ≤ (r i).pos then i :: tt.1 else tt.1
      set tierL := if 0 ≤ (r i).pos then tt.2.1 else i :: tt.2.1
      have hord_eq : i :: rest = tier ++ tt.2.2 := by simp [tier, heq0]
      have htierR_eq : tierR = tier.filter (fun j ↦ decide (0 ≤ (r j).pos)) := by
        by_cases hp : 0 ≤ (r i).pos <;> simp [tierR, tier, hR0, hp]
      have htierL_eq : tierL = tier.filter (fun j ↦ decide ((r j).pos < 0)) := by
        by_cases hp : 0 ≤ (r i).pos
        · have hnot : ¬((r i).pos < 0) := not_lt.mpr hp
          simp [tierL, tier, hL0, hp, hnot]
        · have hlt : (r i).pos < 0 := not_le.mp hp
          simp [tierL, tier, hL0, hp, hlt]
      have htier_v : ∀ x ∈ tier, (r x).speed = v := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exact htv0 x hx'
      have hi_pos_ge : ∀ x ∈ tier0, (r x).pos ≤ (r i).pos := by
        intro x hx
        have hx_rest : x ∈ rest := by rw [heq0]; exact List.mem_append_left _ hx
        have ho := (hbOrder_eq_true r i x).mp (hsort_c.1 x hx_rest)
        rcases ho with hlt | ⟨_, hp⟩
        · linarith [htv0 x hx]
        · exact hp
      have hsortR : tierR.Pairwise (fun a b ↦ (r b).pos ≤ (r a).pos) := by
        by_cases hp : 0 ≤ (r i).pos
        · simp only [tierR, hp, ↓reduceIte, List.pairwise_cons]
          exact ⟨fun x hx ↦ hi_pos_ge x (by rw [hR0] at hx; exact (List.mem_filter.mp hx).1), hsR0⟩
        · simp only [tierR, hp, ↓reduceIte]; exact hsR0
      have hsortL : tierL.Pairwise (fun a b ↦ (r b).pos ≤ (r a).pos) := by
        by_cases hp : 0 ≤ (r i).pos
        · simp only [tierL, hp, ↓reduceIte]; exact hsL0
        · simp only [tierL, hp, ↓reduceIte, List.pairwise_cons]
          exact ⟨fun x hx ↦ hi_pos_ge x (by rw [hL0] at hx; exact (List.mem_filter.mp hx).1), hsL0⟩
      have hP := processTierM_inv (r := r) (v := v) (S := S) (tier := tier)
        (tierR := tierR) (tierL := tierL) (st := st)
        (r i).speed_pos hch hsnd hdom
        (fun x hx ↦ hS_lt x hx i List.mem_cons_self)
        (fun s hs ↦ hst_lt s hs i List.mem_cons_self)
        (fun w hw ↦ by
          rw [htierR_eq] at hw
          have hf := List.mem_filter.mp hw
          exact ⟨hf.1, htier_v w hf.1, of_decide_eq_true hf.2⟩)
        (fun l hl ↦ by
          rw [htierL_eq] at hl
          have hf := List.mem_filter.mp hl
          exact ⟨hf.1, htier_v l hf.1, of_decide_eq_true hf.2⟩)
        (fun x hx ↦ ⟨fun hp ↦ by rw [htierR_eq]; exact List.mem_filter.mpr ⟨hx, decide_eq_true hp⟩,
          fun hn ↦ by rw [htierL_eq]; exact List.mem_filter.mpr ⟨hx, decide_eq_true hn⟩⟩)
        hsortR hsortL
      obtain ⟨hch', hsnd', hdom', hst'_le, hmap1, hres1⟩ := hP
      have hrem_sort : tt.2.2.Pairwise (fun a b ↦ hbOrder r a b = true) := by
        rw [heq0] at hsort_c; exact (List.pairwise_append.mp hsort_c.2).2.1
      have hrem_lt : tt.2.2.length < k := by
        have hlen' := (takeTierM_length r v rest).1
        simp only [List.length_cons] at hlen
        dsimp only [tt]
        omega
      have hS'_lt : ∀ x ∈ S ++ tier, ∀ j ∈ tt.2.2, (r x).speed < (r j).speed := by
        intro x hx j hj
        rcases List.mem_append.mp hx with h1 | h2
        · exact hS_lt x h1 j (by rw [hord_eq]; exact List.mem_append_right _ hj)
        · rw [htier_v x h2]; exact hremv j hj
      have hst'_lt : ∀ s ∈ (processTierM r v tierR tierL st).ret.1, ∀ j ∈ tt.2.2,
          s.vel < (r j).speed := fun s hs j hj ↦ lt_of_le_of_lt (hst'_le s hs) (hremv j hj)
      have hRec := ih tt.2.2.length hrem_lt hrem_sort hch' hsnd' hdom' hS'_lt hst'_lt rfl
      dsimp only
      rw [hbFrontLoopM_cons]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨?_, ?_⟩
      · rw [List.map_append, hmap1, hRec.1, htierR_eq, hord_eq, List.filter_append]
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · have hp_in_tierR : p.1 ∈ tierR := by
            have := List.mem_map_of_mem (f := Prod.fst) hp1
            rwa [hmap1] at this
          rw [htierR_eq] at hp_in_tierR
          have hpf := List.mem_filter.mp hp_in_tierR
          have hp_ord : p.1 ∈ i :: rest := by rw [hord_eq]; exact List.mem_append_left _ hpf.1
          have hp_pos : 0 ≤ (r p.1).pos := of_decide_eq_true hpf.2
          have hp_v : (r p.1).speed = v := htier_v p.1 hpf.1
          have hp_eq : p.2.1 = meetRight (r p.1).pos v (popRightM (r p.1).pos v st).ret :=
            (hres1 p hp1).1
          have hch_eq : p.2.2 = stackChain (popRightM (r p.1).pos v st).ret :=
            (hres1 p hp1).2
          have hms := meetRight_spec hp_pos (r i).speed_pos hch
            (fun s hs ↦ hst_lt s hs i List.mem_cons_self)
          refine ⟨hp_ord, hp_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hp_eq]; exact hms.1
          · rw [hp_eq]; exact hms.2.1
          · rw [hp_eq, hp_v]; exact hms.2.2.1
          · rw [hch_eq]
            cases hpop_c : (popRightM (r p.1).pos v st).ret with
            | nil => simp
            | cons top tl =>
              simp only [stackChain_cons]
              obtain ⟨popped, hsp, _, _⟩ := popRightM_split (r p.1).pos v st
              have htop_st : top ∈ st := by
                rw [hsp, hpop_c]; exact List.mem_append_right _ List.mem_cons_self
              exact ((hbStackSound_iff.mp hsnd) top htop_st).1
          · rw [hch_eq]
            cases hpop_c : (popRightM (r p.1).pos v st).ret with
            | nil => simp
            | cons top tl =>
              simp only [stackChain_cons]
              obtain ⟨popped, hsp, _, _⟩ := popRightM_split (r p.1).pos v st
              have htop_st : top ∈ st := by
                rw [hsp, hpop_c]; exact List.mem_append_right _ List.mem_cons_self
              intro k hk
              obtain ⟨j, hjS, hjval⟩ := ((hbStackSound_iff.mp hsnd) top htop_st).2.1 k hk
              exact ⟨j, List.mem_append_left _ hjS, hjval⟩
          · rw [hp_eq, hch_eq]
            cases hpop_c : (popRightM (r p.1).pos v st).ret with
            | nil => left; simp [meetRight_nil]
            | cons top tl =>
              right
              simp only [stackChain_cons]
              obtain ⟨popped, hsp, _, _⟩ := popRightM_split (r p.1).pos v st
              have htop_st : top ∈ st := by
                rw [hsp, hpop_c]; exact List.mem_append_right _ List.mem_cons_self
              have hch_ext := hms.2.2.2.1
              rw [hpop_c] at hch_ext
              have htop_t_le : top.tS ≤ (meetRight (r p.1).pos v (top :: tl)).1 := by
                cases hch_ext with | cons _ _ _ _ _ ht0 _ => exact ht0
              obtain ⟨legsP, t₀, hplanP, hneP, hmemP, hndP, hchP⟩ :=
                ((hbStackSound_iff.mp hsnd) top htop_st).2.2
                  (meetRight (r p.1).pos v (top :: tl)).1 htop_t_le
              refine ⟨legsP, t₀, by rwa [meetRight_cons_snd], hneP, ?_, hndP, hchP⟩
              intro L hL
              have hm := hmemP L hL
              exact ⟨List.mem_append_left _ hm.1,
                lt_of_le_of_lt hm.2.1 (hp_v.symm ▸ hst_lt top htop_st i List.mem_cons_self), hm.2.2⟩
          · intro legs t₀ m t hplan hne hm hmem hstrict hray
            have hS_all : ∀ L ∈ legs, L.rob ∈ S := by
              intro L hL
              have hml := hmem L hL
              rcases List.mem_append.mp hml.1 with h1 | h2
              · exact h1
              · exfalso
                rw [hord_eq] at h2
                rcases List.mem_append.mp h2 with ht | hr
                · linarith [htier_v L.rob ht, hml.2, hp_v]
                · linarith [hremv L.rob hr, hml.2, hp_v]
            obtain ⟨s, hs, hdom_s⟩ :=
              (hbStackDom_iff.mp hdom) legs t₀ m t hplan hne hm hS_all hstrict
            have hq := hms.2.2.2.2.1 s hs t (le_trans hm hdom_s)
              (le_trans (by rw [← show v = (r i).speed from rfl, ← hp_v]; exact hray) hdom_s)
            rw [hp_eq, hp_v]
            exact ⟨hq.1, by linarith [hq.2]⟩
        · have hr := hRec.2 p hp2
          have hassoc : S ++ i :: rest = (S ++ tier) ++ tt.2.2 := by rw [hord_eq, List.append_assoc]
          refine ⟨by rw [hord_eq]; exact List.mem_append_right _ hr.1,
            hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
            fun k hk ↦ by
              obtain ⟨j, hj, hjval⟩ := hr.2.2.2.2.2.2.1 k hk
              exact ⟨j, by rw [hassoc]; exact hj, hjval⟩,
            ?_, ?_⟩
          · rcases hr.2.2.2.2.2.2.2.1 with h0 | ⟨legs, t₀, hplan, hne, hmem, hnd, hchP⟩
            · exact Or.inl h0
            · exact Or.inr ⟨legs, t₀, hplan, hne,
                fun L hL ↦ by rw [hassoc]; exact hmem L hL, hnd, hchP⟩
          · intro legs t₀ m t hplan hne hm hmem hstrict hray
            exact hr.2.2.2.2.2.2.2.2 legs t₀ m t hplan hne hm
              (fun L hL ↦ by rw [← hassoc]; exact hmem L hL) hstrict hray

/-- `hbFrontStackChainsM` outputs one entry `(w, (tW, mW), ch)` for every right-side robot
`w ∈ ord` (`0 ≤ (r w).pos`), in the exact order they appear in `ord`. -/
theorem hbFrontStackChainsM_map_fst {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true)) :
    (hbFrontStackChainsM r ord).ret.map Prod.fst =
      ord.filter (fun i ↦ decide (0 ≤ (r i).pos)) := by
  have h := hbFrontLoopM_spec (S := []) (st := []) hsort .nil
    (hbStackSound_nil r) (hbStackDom_nil r) (fun _ hm ↦ nomatch hm) (fun _ hm ↦ nomatch hm)
  rw [hbFrontStackChainsM_ret]; exact h.1

/-- Soundness of `hbFrontStackChainsM`: every returned `(w, (tW, mW), ch)` satisfies exact
geometry and `ch` lists the exact `Fin.val` robot indices of the achieving Half-Broadcast chain. -/
theorem hbFrontStackChainsM_sound {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true))
    {w : Fin n} {tW mW : ℝ} {ch : List ℕ}
    (hmem : (w, (tW, mW), ch) ∈ (hbFrontStackChainsM r ord).ret) :
    w ∈ ord ∧ 0 ≤ (r w).pos ∧ 0 ≤ tW ∧ 0 ≤ mW ∧ (r w).pos - (r w).speed * tW = mW ∧
    ch.Nodup ∧ (∀ k ∈ ch, ∃ i ∈ ord, i.val = k) ∧
    ((mW = 0 ∧ ch = []) ∨
      ∃ (legs : List (RelayLeg n)) (t₀ : ℝ),
        ValidPlan r legs 0 t₀ mW tW ∧ legs ≠ [] ∧
        (∀ L ∈ legs, L.rob ∈ ord ∧ (r L.rob).speed < (r w).speed ∧
          (0 ≤ (r L.rob).pos → L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1)) ∧
        (legs.map (·.rob)).Nodup ∧
        (∀ u : Fin n, u.val ∈ ch ↔ ∃ L ∈ legs, L.rob = u)) := by
  have h := hbFrontLoopM_spec (S := []) (st := []) hsort .nil
    (hbStackSound_nil r) (hbStackDom_nil r) (fun _ hm ↦ nomatch hm) (fun _ hm ↦ nomatch hm)
  rw [hbFrontStackChainsM_ret] at hmem
  have hr := h.2 (w, (tW, mW), ch) hmem
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
    by simpa only [List.nil_append] using hr.2.2.2.2.2.2.1, ?_⟩
  simpa only [List.nil_append] using hr.2.2.2.2.2.2.2.1

/-- Completeness of `hbFrontStackChainsM`. -/
theorem hbFrontStackChainsM_complete {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true))
    {w : Fin n} {tW mW : ℝ} {ch : List ℕ}
    (hmem : (w, (tW, mW), ch) ∈ (hbFrontStackChainsM r ord).ret)
    {legs : List (RelayLeg n)} {t₀ m t : ℝ}
    (hplan : ValidPlan r legs 0 t₀ m t) (hne : legs ≠ []) (hm : 0 ≤ m)
    (hlegs_mem : ∀ L ∈ legs, L.rob ∈ ord ∧ (r L.rob).speed < (r w).speed)
    (hray : (r w).pos - (r w).speed * t ≤ m) :
    tW ≤ t ∧ m - (r w).speed * t ≤ mW - (r w).speed * tW := by
  have h := hbFrontLoopM_spec (S := []) (st := []) hsort .nil
    (hbStackSound_nil r) (hbStackDom_nil r) (fun _ hm ↦ nomatch hm) (fun _ hm ↦ nomatch hm)
  rw [hbFrontStackChainsM_ret] at hmem
  have hr := (h.2 (w, (tW, mW), ch) hmem).2.2.2.2.2.2.2.2
  obtain ⟨legs', hplan', hsub, hstrict⟩ := validPlan_strict_speeds hplan
  cases hlegs'_c : legs' with
  | nil =>
    cases (hlegs'_c ▸ hplan') with
    | nil hx0 ht0 _ =>
      cases legs with
      | nil => exact False.elim (hne rfl)
      | cons L0 _ =>
        cases hplan with
        | cons hxL htL hlegL _ =>
          have hL0 := validLeg_iff.mp hlegL
          have ht_nn : 0 ≤ t := by rw [← ht0, ← htL]; exact hL0.1
          let L1 : RelayLeg n := { rob := L0.rob, t1 := t, t2 := t, x1 := 0, x2 := 0 }
          have hL1 : ValidLeg r L1 := by
            rw [validLeg_iff]
            refine ⟨ht_nn, le_rfl, ?_, by simp [L1]⟩
            simpa [L1, ← hxL, ← htL, ← ht0] using hL0.2.2.1
          have hplan1 : ValidPlan r [L1] 0 t m t :=
            .cons rfl rfl hL1 (.nil hx0 rfl ht_nn)
          exact hr [L1] t m t hplan1 (List.cons_ne_nil _ _) hm
            (fun M hM ↦ by
              rw [List.mem_singleton.mp hM]; simpa [L1] using hlegs_mem L0 List.mem_cons_self)
            (by simp) hray
  | cons L' rest' =>
    have hmem' : ∀ L ∈ legs', L.rob ∈ [] ++ ord ∧ (r L.rob).speed < (r w).speed := by
      intro L hL
      obtain ⟨M, hM, hEq⟩ := hsub L hL
      simpa [hEq] using hlegs_mem M hM
    exact hr legs' t₀ m t hplan' (by rw [hlegs'_c]; exact List.cons_ne_nil _ _) hm hmem'
      hstrict hray

/-- `hbFrontStackM` outputs one entry `(w, (tW, mW))` for every right-side robot `w ∈ ord`
(`0 ≤ (r w).pos`), in the exact order they appear in `ord`. -/
theorem hbFrontStackM_map_fst {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true)) :
    (hbFrontStackM r ord).ret.map Prod.fst = ord.filter (fun i ↦ decide (0 ≤ (r i).pos)) := by
  rw [hbFrontStackM_ret, List.map_map]
  exact hbFrontStackChainsM_map_fst hsort

/-- Soundness of `hbFrontStackM`: every returned `(w, (tW, mW))` satisfies `0 ≤ tW`, `0 ≤ mW`,
`(r w).pos - (r w).speed * tW = mW`, and either `mW = 0` or there is a nonempty `Nodup` `ValidPlan`
from `0` to `(mW, tW)` using strictly slower robots in `ord` with exact `L.x1 = p - v * L.t1` on
`R_+`. -/
theorem hbFrontStackM_sound {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true))
    {w : Fin n} {tW mW : ℝ} (hmem : (w, (tW, mW)) ∈ (hbFrontStackM r ord).ret) :
    w ∈ ord ∧ 0 ≤ (r w).pos ∧ 0 ≤ tW ∧ 0 ≤ mW ∧ (r w).pos - (r w).speed * tW = mW ∧
    (mW = 0 ∨
      ∃ (legs : List (RelayLeg n)) (t₀ : ℝ),
        ValidPlan r legs 0 t₀ mW tW ∧ legs ≠ [] ∧
        (∀ L ∈ legs, L.rob ∈ ord ∧ (r L.rob).speed < (r w).speed ∧
          (0 ≤ (r L.rob).pos → L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1)) ∧
        (legs.map (·.rob)).Nodup) := by
  rw [hbFrontStackM_ret] at hmem
  obtain ⟨⟨w', pt', ch⟩, hmem', heq⟩ := List.mem_map.mp hmem
  have hw : w' = w := congrArg Prod.fst heq
  have hpt : pt' = (tW, mW) := congrArg Prod.snd heq
  subst hw; subst hpt
  have hr := hbFrontStackChainsM_sound hsort hmem'
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, ?_⟩
  rcases hr.2.2.2.2.2.2.2 with ⟨h0, _⟩ | ⟨legs, t₀, h1, h2, h3, h4, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨legs, t₀, h1, h2, h3, h4⟩

/-- Completeness of `hbFrontStackM`: for every `(w, (tW, mW))` returned by `hbFrontStackM`, any
nonempty `ValidPlan` from `0` to `(m, t)` with `0 ≤ m` using strictly slower robots in `ord` that
`w` can reach (`(r w).pos - (r w).speed * t ≤ m`) is dominated by `(tW, mW)`: `tW ≤ t` and
`m - (r w).speed * t ≤ mW - (r w).speed * tW`. -/
theorem hbFrontStackM_complete {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    (hsort : ord.Pairwise (fun a b ↦ hbOrder r a b = true))
    {w : Fin n} {tW mW : ℝ} (hmem : (w, (tW, mW)) ∈ (hbFrontStackM r ord).ret)
    {legs : List (RelayLeg n)} {t₀ m t : ℝ}
    (hplan : ValidPlan r legs 0 t₀ m t) (hne : legs ≠ []) (hm : 0 ≤ m)
    (hlegs_mem : ∀ L ∈ legs, L.rob ∈ ord ∧ (r L.rob).speed < (r w).speed)
    (hray : (r w).pos - (r w).speed * t ≤ m) :
    tW ≤ t ∧ m - (r w).speed * t ≤ mW - (r w).speed * tW := by
  rw [hbFrontStackM_ret] at hmem
  obtain ⟨⟨w', pt', ch⟩, hmem', heq⟩ := List.mem_map.mp hmem
  have hw : w' = w := congrArg Prod.fst heq
  have hpt : pt' = (tW, mW) := congrArg Prod.snd heq
  subst hw; subst hpt
  exact hbFrontStackChainsM_complete hsort hmem' hplan hne hm hlegs_mem hray

end Papers.arxiv_2105_03545
