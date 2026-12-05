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

public import Papers.arxiv_2105_03545.HalfBroadcast

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 3.2: Offline Half-Broadcast

This module formalizes Section 3.2 of *The Pony Express Communication Problem* (`arXiv:2105.03545`,
`main.tex:627-697`): Lemma 3.4 (`lemma:hb_deliver`), Lemma 3.5
(`lemma:hb_helper`), and Theorem 3.6 (`thm:hb_offline`, exact `O(n^2 log n)` offline algorithm in
`Cslib.Algorithms.Lean.TimeM`), together with a concrete witness for the filtering typo at
`main.tex:691`.

## Main definitions

- `hbHelperIdxList`, `hbHelperRobots`: Pony Express sub-instance
  `{|l|} ∪ {j ∈ R \ L | v(l) ≤ v(j)}`.
- `hbRightOfflineLoop`, `hbRightOfflineAlg`, `hbOfflineAlg`: exact `O(n^2 log n)` offline
  Half-Broadcast algorithm in `TimeM ℕ`.

## Main results

- `thm_hb_offline_time`: `(hbOfflineAlg r).time ≤ 11 * (n + 2) ^ 2 * (Nat.clog 2 (n + 2) + 1)`.
- `thm_hb_offline_correct`: `(hbOfflineAlg r).ret = optHalfBroadcast r` and optimal schedule
  attainment.
- `thm_hb_offline`: combined correctness and `O(n^2 log n)` complexity (`thm:hb_offline`).
- `lemma_hb_helper`: existence of an optimal schedule with at most one cross-origin helper.
- `lemma_hb_deliver`: existence of an optimal schedule delivered by a fastest half-interval robot.
- `thm_hb_offline_line691_discrepancy`: concrete witness for the `r ∈ R` vs `r ∈ R \ L` typo at
  `main.tex:691`.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-! ### Helper Sub-Instances and Message Path Rerouting -/

/-- For a candidate helper `l` with `(r l).pos < 0`, build the index list
`{j ∈ R \ L | v(l) ≤ v(j)}` on `[0, 1]`. -/
noncomputable def hbHelperIdxList {n : ℕ} (r : Fin n → Robot) (l : Fin n) : List (Fin n) := by
  classical
  exact (rightIdxList r).filter (fun j ↦ (r l).speed ≤ (r j).speed)

/-- Robot family `{|l|} ∪ {j ∈ R \ L | v(l) ≤ v(j)}` (index `0` is `|l|`). -/
noncomputable def hbHelperRobots {n : ℕ} (r : Fin n → Robot) (l : Fin n) :
    Fin ((hbHelperIdxList r l).length + 1) → Robot :=
  fun k ↦ if h0 : k.val = 0 then (r l).reflect
          else r ((hbHelperIdxList r l).get ⟨k.val - 1, by omega⟩)

private theorem hbHelperRobots_zero {n : ℕ} (r : Fin n → Robot) (l : Fin n) :
    hbHelperRobots r l 0 = (r l).reflect := rfl

private theorem hbHelperRobots_succ {n : ℕ} (r : Fin n → Robot) (l : Fin n)
    (j : Fin (hbHelperIdxList r l).length) :
    hbHelperRobots r l ⟨j.val + 1, by omega⟩ = r ((hbHelperIdxList r l).get j) := by
  simp [hbHelperRobots]

private theorem hbHelperRobots_onUnit {n : ℕ} {r : Fin n → Robot} (hi : OnSymmInterval r)
    {l : Fin n} (hl : (r l).pos < 0) : OnUnitInterval (hbHelperRobots r l) := by
  rw [onUnitInterval_iff]; intro k
  unfold hbHelperRobots
  split_ifs with h0
  · simp only [Robot.reflect_pos]
    exact ⟨by linarith, by linarith [(onSymmInterval_iff.mp hi l).1]⟩
  · have hmem : (hbHelperIdxList r l).get ⟨k.val - 1, by omega⟩ ∈ rightIdxList r := by
      classical
      exact (List.mem_filter.mp (List.get_mem ..)).1
    exact ⟨(mem_rightIdxList_iff r _).mp hmem, (onSymmInterval_iff.mp hi _).2⟩

/-- Piecewise continuous message trajectory induced by a `RelayChain` up to leg `k`. -/
private noncomputable def msgPathAux {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    (c : RelayChain s) : (k : ℕ) → k ≤ c.len → ℝ → ℝ
  | 0, _, t => if t ≤ c.tStart 0 then 0 else s.traj (c.rob 0) t
  | k + 1, hk, t =>
      if t ≤ c.tEnd ⟨k, by omega⟩ then msgPathAux c k (by omega) t
      else s.traj (c.rob ⟨k + 1, by omega⟩) t

private theorem msgPathAux_congr {n : ℕ} {r : Fin n → Robot} {s : Schedule r} (c : RelayChain s)
    {k₁ k₂ : ℕ} (h1 : k₁ ≤ c.len) (h2 : k₂ ≤ c.len) (heq : k₁ = k₂) (t : ℝ) :
    msgPathAux c k₁ h1 t = msgPathAux c k₂ h2 t := by
  subst heq; rfl

private theorem msgPathAux_at_end {n : ℕ} {r : Fin n → Robot} {s : Schedule r} (c : RelayChain s) :
    ∀ (k : ℕ) (hk : k ≤ c.len),
      msgPathAux c k hk (c.tEnd ⟨k, by omega⟩) =
        s.traj (c.rob ⟨k, by omega⟩) (c.tEnd ⟨k, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [msgPathAux]
    by_cases hle : c.tEnd ⟨0, by omega⟩ ≤ c.tStart 0
    · have heq : c.tEnd ⟨0, by omega⟩ = c.tStart 0 := le_antisymm hle (c.leg_le 0)
      simp only [hle, ↓reduceIte]; rw [heq]
      exact c.start_at_zero.symm
    · simp only [hle, ↓reduceIte]; rfl
  | succ k ih =>
    intro hk
    simp only [msgPathAux]
    by_cases hle : c.tEnd ⟨k + 1, by omega⟩ ≤ c.tEnd ⟨k, by omega⟩
    · have hlink : c.tEnd ⟨k, by omega⟩ = c.tStart ⟨k + 1, by omega⟩ := c.time_link ⟨k, by omega⟩
      have hge : c.tEnd ⟨k, by omega⟩ ≤ c.tEnd ⟨k + 1, by omega⟩ := by
        rw [hlink]; exact c.leg_le ⟨k + 1, by omega⟩
      have heq : c.tEnd ⟨k + 1, by omega⟩ = c.tEnd ⟨k, by omega⟩ := le_antisymm hle hge
      simp only [hle, ↓reduceIte]; rw [heq, ih (by omega)]
      have hpos := c.pos_link ⟨k, by omega⟩
      have hidx1 : (⟨k, by omega⟩ : Fin c.len).castSucc = ⟨k, by omega⟩ := rfl
      have hidx2 : (⟨k, by omega⟩ : Fin c.len).succ = ⟨k + 1, by omega⟩ := rfl
      rw [hidx1, hidx2, ← hlink] at hpos
      exact hpos
    · simp only [hle, ↓reduceIte]

private theorem msgPathAux_at_start0 {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    (c : RelayChain s) : ∀ (k : ℕ) (hk : k ≤ c.len), msgPathAux c k hk (c.tStart 0) = 0 := by
  intro k
  induction k with
  | zero => intro _; simp [msgPathAux]
  | succ k ih =>
    intro hk
    have hle : c.tStart 0 ≤ c.tEnd ⟨k, by omega⟩ :=
      le_trans (c.tStart_mono (Fin.zero_le _)) (c.leg_le _)
    simp only [msgPathAux, hle, ↓reduceIte, ih (by omega)]

private theorem msgPathAux_lip {n : ℕ} {r : Fin n → Robot} {s : Schedule r} (c : RelayChain s)
    {K : NNReal} :
    ∀ (k : ℕ) (hk : k ≤ c.len),
      (∀ j : Fin (c.len + 1), j.val ≤ k → (r (c.rob j)).speed ≤ (K : ℝ)) →
      LipschitzWith K (msgPathAux c k hk) := by
  intro k
  induction k with
  | zero =>
    intro _ hK
    apply lipschitzWith_ite_le (c.tStart 0) (lipschitzWith_const_real 0)
    · exact (s.speed_bound (c.rob 0)).weaken (NNReal.coe_le_coe.mp (hK 0 (Nat.zero_le _)))
    · exact c.start_at_zero.symm
  | succ k ih =>
    intro hk hK
    apply lipschitzWith_ite_le (c.tEnd ⟨k, by omega⟩)
      (ih (by omega) (fun j hj ↦ hK j (by omega)))
      ((s.speed_bound (c.rob ⟨k + 1, by omega⟩)).weaken
        (NNReal.coe_le_coe.mp (hK ⟨k + 1, by omega⟩ le_rfl)))
    rw [msgPathAux_at_end c k (by omega)]
    have hlink : c.tEnd ⟨k, by omega⟩ = c.tStart ⟨k + 1, by omega⟩ := c.time_link ⟨k, by omega⟩
    have hpos := c.pos_link ⟨k, by omega⟩
    have hidx1 : (⟨k, by omega⟩ : Fin c.len).castSucc = ⟨k, by omega⟩ := rfl
    have hidx2 : (⟨k, by omega⟩ : Fin c.len).succ = ⟨k + 1, by omega⟩ := rfl
    rw [hidx1, hidx2, ← hlink] at hpos
    exact hpos

private theorem relayChain_hasMessage_atStart {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    (c : RelayChain s) (k : Fin (c.len + 1)) : HasMessage s (c.rob k) (c.tStart k) := by
  induction k using Fin.induction with
  | zero => exact .source (c.rob 0) (c.tStart 0) c.start_nonneg c.start_at_zero
  | succ k _ =>
    have h1 : HasMessage s (c.rob k.castSucc) (c.tStart k.succ) := by
      rw [← c.time_link k]; exact c.hasMessage_at k.castSucc
    have hpos := c.pos_link k
    rw [c.time_link k] at hpos
    exact .relay h1 hpos

private theorem msgPathAux_carrier {n : ℕ} {r : Fin n → Robot} {s : Schedule r} (c : RelayChain s) :
    ∀ (k : ℕ) (hk : k ≤ c.len) (t : ℝ), c.tStart 0 ≤ t → t ≤ c.tEnd ⟨k, by omega⟩ →
      ∃ j : Fin (c.len + 1), j.val ≤ k ∧
        s.traj (c.rob j) t = msgPathAux c k hk t ∧ HasMessage s (c.rob j) t := by
  intro k
  induction k with
  | zero =>
    intro _ t ht1 _
    refine ⟨0, le_rfl, ?_, .wait (c.rob 0) ht1 (relayChain_hasMessage_atStart c 0)⟩
    simp only [msgPathAux]
    by_cases hle : t ≤ c.tStart 0
    · have heq : t = c.tStart 0 := le_antisymm hle ht1
      simp only [hle, ↓reduceIte]; rw [heq, c.start_at_zero]
    · simp only [hle, ↓reduceIte]
  | succ k ih =>
    intro hk t ht1 _
    by_cases hle : t ≤ c.tEnd ⟨k, by omega⟩
    · obtain ⟨j, hj, htr, hm⟩ := ih (by omega) t ht1 hle
      exact ⟨j, by omega, by simp only [msgPathAux, hle, ↓reduceIte]; exact htr, hm⟩
    · have hgt : c.tStart ⟨k + 1, by omega⟩ ≤ t := by
        have hlink : c.tEnd ⟨k, by omega⟩ = c.tStart ⟨k + 1, by omega⟩ := c.time_link ⟨k, by omega⟩
        rw [← hlink]; exact (not_le.mp hle).le
      refine ⟨⟨k + 1, by omega⟩, le_rfl, ?_,
        .wait (c.rob ⟨k + 1, by omega⟩) hgt (relayChain_hasMessage_atStart c ⟨k + 1, by omega⟩)⟩
      simp only [msgPathAux, hle, ↓reduceIte]

/-- Embed the optimal Pony Express schedule of `hbHelperRobots r l` into a valid `Schedule r`
delivering to `+1` in the exact same time `ponyTime (hbHelperRobots r l)`. -/
private theorem hbHelper_sound {n : ℕ} (r : Fin n → Robot) (hi : OnSymmInterval r)
    {l : Fin n} (hl : (r l).pos < 0) :
    ∃ s : Schedule r,
      Delivered s 1 (ponyTime (hbHelperRobots r l) (Nat.succ_pos _)) := by
  classical
  set fam := hbHelperRobots r l
  have hfam_pos : ∀ k, 0 ≤ (fam k).pos := (hbHelperRobots_onUnit hi hl).nonneg
  set sSub := ponyOnlineSchedule fam (Nat.succ_pos _) hfam_pos
  have hsol := ponyOnlineSchedule_solves fam (Nat.succ_pos _) hfam_pos
  obtain ⟨c, hcpos, hcend, hinj, _, _, _⟩ :=
    exists_minimal_relayChain (solvesPonyExpress_iff.mp hsol).2
  have hnodup_H : (hbHelperIdxList r l).Nodup := (rightIdxList_nodup r).filter _
  have hmin_sp : ∀ k : Fin ((hbHelperIdxList r l).length + 1), (fam 0).speed ≤ (fam k).speed := by
    intro k
    by_cases hk0 : k.val = 0
    · have : k = 0 := Fin.ext hk0; rw [this]
    · have h0 : fam 0 = (r l).reflect := hbHelperRobots_zero r l
      have hk_eq : k = ⟨(k.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hsucc : fam ⟨(k.val - 1) + 1, by omega⟩ =
          r ((hbHelperIdxList r l).get ⟨k.val - 1, by omega⟩) :=
        hbHelperRobots_succ r l ⟨k.val - 1, by omega⟩
      rw [h0, hk_eq, hsucc]
      simp only [Robot.reflect_speed]
      exact of_decide_eq_true
        (List.mem_filter.mp (List.get_mem (hbHelperIdxList r l) ⟨k.val - 1, by omega⟩)).2
  let idxOf : Fin ((hbHelperIdxList r l).length + 1) → Fin n :=
    fun k ↦ if h0 : k.val = 0 then l else (hbHelperIdxList r l).get ⟨k.val - 1, by omega⟩
  have hne_l : ∀ j : Fin (hbHelperIdxList r l).length, (hbHelperIdxList r l).get j ≠ l := by
    intro j heq
    have hmem_f : (hbHelperIdxList r l).get j ∈ hbHelperIdxList r l := List.get_mem _ j
    have hmem_R : (hbHelperIdxList r l).get j ∈ rightIdxList r :=
      (List.mem_filter.mp hmem_f).1
    have hpos := (mem_rightIdxList_iff r ((hbHelperIdxList r l).get j)).mp hmem_R
    rw [heq] at hpos; linarith
  by_cases h0_head : c.rob 0 = 0
  · have ht0_ge : -(r l).pos / (r l).speed ≤ c.tStart 0 := by
      rw [div_le_iff₀ (r l).speed_pos]
      have h := sSub.abs_sub_init_le 0 c.start_nonneg
      have hz : sSub.traj 0 (c.tStart 0) = 0 := by rw [← h0_head]; exact c.start_at_zero
      rw [hz, zero_sub, abs_neg] at h
      have hfam0 : fam 0 = (r l).reflect := hbHelperRobots_zero r l
      rw [hfam0, Robot.reflect_pos, Robot.reflect_speed, abs_of_pos (by linarith)] at h
      linarith
    have ht0_pos : 0 < c.tStart 0 := lt_of_lt_of_le (div_pos (by linarith) (r l).speed_pos) ht0_ge
    let fl : ℝ → ℝ := fun t ↦
      if t ≤ 0 then (r l).pos
      else if t ≤ c.tStart 0 then (r l).pos * (1 - t / c.tStart 0)
      else sSub.traj 0 t
    have hfl_lip : LipschitzWith (r l).nnSpeed fl := by
      have hright : LipschitzWith (r l).nnSpeed
          (fun t ↦ if t ≤ c.tStart 0 then (r l).pos * (1 - t / c.tStart 0)
                   else sSub.traj 0 t) := by
        apply lipschitzWith_ite_le (c.tStart 0)
        · have hl' : LipschitzWith (r l).nnSpeed
              (fun t ↦ (-(r l).pos / c.tStart 0) * t + (r l).pos) := by
            apply lipschitzWith_affine
            rw [abs_of_pos (div_pos (by linarith) ht0_pos), div_le_iff₀ ht0_pos]
            rw [div_le_iff₀ (r l).speed_pos] at ht0_ge
            simp only [Robot.coe_nnSpeed]; linarith
          convert hl' using 1; ext t; ring
        · have hsp0 : (fam 0).nnSpeed = (r l).nnSpeed := by
            ext; simp [fam, hbHelperRobots_zero]
          rw [← hsp0]; exact sSub.speed_bound 0
        · rw [div_self ht0_pos.ne', sub_self, mul_zero, ← h0_head, c.start_at_zero]
      apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) hright
      simp [ht0_pos.le]
    let s : Schedule r := {
      traj := fun i t ↦
        if i = l then fl t
        else if hmem : i ∈ hbHelperIdxList r l then
          sSub.traj ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ t
        else (r i).pos
      init := fun i ↦ by
        by_cases hil : i = l
        · subst hil; simp [fl]
        · simp only [hil, ↓reduceIte]
          by_cases hmem : i ∈ hbHelperIdxList r l
          · simp only [hmem, ↓reduceDIte]
            have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
            have hinit := sSub.init
              ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩
            rw [show fam ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ =
              r i by dsimp only [fam]; rw [hbHelperRobots_succ, hspec]] at hinit
            exact hinit
          · simp [hmem]
      speed_bound := fun i ↦ by
        by_cases hil : i = l
        · subst hil; simpa using hfl_lip
        · simp only [hil, ↓reduceIte]
          by_cases hmem : i ∈ hbHelperIdxList r l
          · simp only [hmem, ↓reduceDIte]
            have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
            have hlip := sSub.speed_bound
              ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩
            rw [show fam ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ =
              r i by dsimp only [fam]; rw [hbHelperRobots_succ, hspec]] at hlip
            exact hlip
          · simp only [hmem, ↓reduceDIte]; exact lipschitzWith_const_real _ }
    have hagree : ∀ (k : Fin (c.len + 1)) (t : ℝ), c.tStart k ≤ t →
        s.traj (idxOf (c.rob k)) t = sSub.traj (c.rob k) t := by
      intro k t ht
      by_cases hrob0 : (c.rob k).val = 0
      · have hreq : c.rob k = 0 := Fin.ext hrob0
        have hk0 : k = 0 := hinj (hreq.trans h0_head.symm)
        subst hk0
        have hnot0 : ¬(t ≤ 0) := not_le.mpr (lt_of_lt_of_le ht0_pos ht)
        have hidx0 : idxOf (c.rob 0) = l := by simp [idxOf, hreq]
        rw [hidx0, hreq]
        simp only [s, ↓reduceIte, fl, hnot0]
        by_cases hle : t ≤ c.tStart 0
        · have heq : t = c.tStart 0 := le_antisymm hle ht
          subst heq
          simp only [le_rfl, ↓reduceIte, div_self ht0_pos.ne', sub_self, mul_zero]
          exact (by rw [← h0_head]; exact c.start_at_zero : sSub.traj 0 (c.tStart 0) = 0).symm
        · simp only [hle, ↓reduceIte]
      · simp only [idxOf, hrob0, ↓reduceDIte]
        set j : Fin (hbHelperIdxList r l).length := ⟨(c.rob k).val - 1, by omega⟩
        have hmem : (hbHelperIdxList r l).get j ∈ hbHelperIdxList r l := List.get_mem ..
        simp only [s, hne_l j, hmem, ↓reduceIte, ↓reduceDIte]
        have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
        have hjeq := List.nodup_iff_injective_get.mp hnodup_H hspec
        congr 1; exact Fin.ext (by simp [j, hjeq]; omega)
    let c' : RelayChain s := {
      len := c.len, rob := fun k ↦ idxOf (c.rob k), tStart := c.tStart, tEnd := c.tEnd
      start_nonneg := c.start_nonneg
      start_at_zero := by rw [hagree 0 (c.tStart 0) le_rfl]; exact c.start_at_zero
      leg_le := c.leg_le, time_link := c.time_link
      pos_link := fun k ↦ by
        rw [hagree k.castSucc (c.tEnd k.castSucc) (c.leg_le _),
          hagree k.succ (c.tStart k.succ) le_rfl]
        exact c.pos_link k }
    refine ⟨s, delivered_iff.mpr ⟨c'.lastRobot, ?_, ?_⟩⟩
    · rw [← hcend]; exact c'.hasMessage
    · rw [← hcend]
      exact (hagree (Fin.last c.len) c.endTime (c.leg_le (Fin.last c.len))).trans hcpos
  · by_cases h0_ex : ∃ k₀ : Fin (c.len + 1), c.rob k₀ = 0
    · obtain ⟨k₀, hk₀_eq⟩ := h0_ex
      have hk₀_pos : 0 < k₀.val := by
        by_contra h0
        have hk00 : k₀ = 0 := Fin.ext (by dsimp; omega)
        exact h0_head (hk00 ▸ hk₀_eq)
      let prevIdx : Fin (c.len + 1) := ⟨k₀.val - 1, by omega⟩
      let prev := c.rob prevIdx
      have hprev_ne0 : prev ≠ 0 := fun h ↦ by
        have := hinj (h.trans hk₀_eq.symm)
        have : prevIdx.val = k₀.val := congrArg Fin.val this
        dsimp [prevIdx] at this; omega
      have hprev_sp : (fam 0).speed ≤ (fam prev).speed := hmin_sp prev
      let fprev : ℝ → ℝ := fun t ↦
        if t ≤ c.tStart k₀ then sSub.traj prev t else sSub.traj 0 t
      have hfprev_lip : LipschitzWith (fam prev).nnSpeed fprev := by
        apply lipschitzWith_ite_le (c.tStart k₀) (sSub.speed_bound prev)
          ((sSub.speed_bound 0).weaken (NNReal.coe_le_coe.mp hprev_sp))
        have hlink := c.time_link ⟨k₀.val - 1, by omega⟩
        have hpos := c.pos_link ⟨k₀.val - 1, by omega⟩
        have hi1 : (⟨k₀.val - 1, by omega⟩ : Fin c.len).castSucc = prevIdx := rfl
        have hi2 : (⟨k₀.val - 1, by omega⟩ : Fin c.len).succ = k₀ := Fin.ext (by simp; omega)
        rw [hi1, hi2] at hlink hpos
        rw [← hlink, ← hk₀_eq]; simpa [prev, hlink] using hpos
      let prevN := idxOf prev
      have hprev_rob : r prevN = fam prev := by
        have hne : prev.val ≠ 0 := Fin.val_ne_of_ne hprev_ne0
        have hpeq : prev = ⟨(prev.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only [fam]
        rw [hpeq, hbHelperRobots_succ r l ⟨prev.val - 1, by omega⟩]
        simp [prevN, idxOf, hprev_ne0]
      let s : Schedule r := {
        traj := fun i t ↦
          if i = prevN then fprev t
          else if hmem : i ∈ hbHelperIdxList r l then
            sSub.traj ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ t
          else (r i).pos
        init := fun i ↦ by
          by_cases hip : i = prevN
          · subst hip
            have ht0 : 0 ≤ c.tStart k₀ := c.tStart_nonneg k₀
            simp only [↓reduceIte, fprev, ht0, sSub.init prev, hprev_rob]
          · simp only [hip, ↓reduceIte]
            by_cases hmem : i ∈ hbHelperIdxList r l
            · simp only [hmem, ↓reduceDIte]
              have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
              have hinit := sSub.init
                ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩
              rw [show fam ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ =
                r i by dsimp only [fam]; rw [hbHelperRobots_succ, hspec]] at hinit
              exact hinit
            · simp [hmem]
        speed_bound := fun i ↦ by
          by_cases hip : i = prevN
          · subst hip; simpa [hprev_rob] using hfprev_lip
          · simp only [hip, ↓reduceIte]
            by_cases hmem : i ∈ hbHelperIdxList r l
            · simp only [hmem, ↓reduceDIte]
              have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
              have hlip := sSub.speed_bound
                ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩
              rw [show fam ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ =
                r i by dsimp only [fam]; rw [hbHelperRobots_succ, hspec]] at hlip
              exact hlip
            · simp only [hmem, ↓reduceDIte]; exact lipschitzWith_const_real _ }
      let rob' : Fin (c.len + 1) → Fin n := fun k ↦ if k = k₀ then prevN else idxOf (c.rob k)
      have hagree : ∀ (k : Fin (c.len + 1)) (t : ℝ), c.tStart k ≤ t → t ≤ c.tEnd k →
          s.traj (rob' k) t = sSub.traj (c.rob k) t := by
        intro k t ht1 ht2
        by_cases hkk0 : k = k₀
        · subst hkk0
          simp only [rob', ↓reduceIte, s, fprev, hk₀_eq]
          by_cases hle : t ≤ c.tStart k
          · have heq : t = c.tStart k := le_antisymm hle ht1
            subst heq
            have hlink := c.time_link ⟨k.val - 1, by omega⟩
            have hpos := c.pos_link ⟨k.val - 1, by omega⟩
            have hi1 : (⟨k.val - 1, by omega⟩ : Fin c.len).castSucc = prevIdx := rfl
            have hi2 : (⟨k.val - 1, by omega⟩ : Fin c.len).succ = k := Fin.ext (by simp; omega)
            rw [hi1, hi2] at hlink hpos
            simp only [le_rfl, ↓reduceIte, ← hlink, prev]
            rw [hpos, hlink, hk₀_eq]
          · simp only [hle, ↓reduceIte]
        · simp only [rob', hkk0, ↓reduceIte]
          have hrob_ne0 : c.rob k ≠ 0 := fun h ↦ hkk0 (hinj (h.trans hk₀_eq.symm))
          have hrob_val : (c.rob k).val ≠ 0 := fun h ↦ hrob_ne0 (Fin.ext h)
          by_cases hkprev : k = prevIdx
          · subst hkprev
            have hle : t ≤ c.tStart k₀ := by
              have hlink := c.time_link ⟨k₀.val - 1, by omega⟩
              have hi1 : (⟨k₀.val - 1, by omega⟩ : Fin c.len).castSucc = prevIdx := rfl
              have hi2 : (⟨k₀.val - 1, by omega⟩ : Fin c.len).succ = k₀ := Fin.ext (by simp; omega)
              rw [hi1, hi2] at hlink; linarith
            simp only [s, show idxOf (c.rob prevIdx) = prevN from rfl, ↓reduceIte, fprev, hle, prev]
          · have hne_prevN : idxOf (c.rob k) ≠ prevN := by
              have hpv : prev.val ≠ 0 := fun h ↦ hprev_ne0 (Fin.ext h)
              simp only [idxOf, prevN, hrob_val, hpv, ↓reduceDIte]
              intro heq
              have hjeq := List.nodup_iff_injective_get.mp hnodup_H heq
              have hre : c.rob k = prev := Fin.ext (by
                have := congrArg Fin.val hjeq; dsimp at this; omega)
              exact hkprev (hinj hre)
            simp only [idxOf, hrob_val, ↓reduceDIte] at hne_prevN ⊢
            set j : Fin (hbHelperIdxList r l).length := ⟨(c.rob k).val - 1, by omega⟩
            have hmem : (hbHelperIdxList r l).get j ∈ hbHelperIdxList r l := List.get_mem ..
            simp only [s, hne_prevN, hmem, ↓reduceIte, ↓reduceDIte]
            have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
            have hjeq := List.nodup_iff_injective_get.mp hnodup_H hspec
            congr 1; exact Fin.ext (by simp [j, hjeq]; omega)
      let c' : RelayChain s := {
        len := c.len, rob := rob', tStart := c.tStart, tEnd := c.tEnd
        start_nonneg := c.start_nonneg
        start_at_zero := by rw [hagree 0 (c.tStart 0) le_rfl (c.leg_le 0)]; exact c.start_at_zero
        leg_le := c.leg_le, time_link := c.time_link
        pos_link := fun k ↦ by
          rw [hagree k.castSucc (c.tEnd k.castSucc) (c.leg_le _) le_rfl,
            hagree k.succ (c.tStart k.succ) le_rfl (c.leg_le _)]
          exact c.pos_link k }
      refine ⟨s, delivered_iff.mpr ⟨c'.lastRobot, ?_, ?_⟩⟩
      · rw [← hcend]; exact c'.hasMessage
      · rw [← hcend]
        exact (hagree (Fin.last c.len) c.endTime (c.leg_le (Fin.last c.len)) le_rfl).trans hcpos
    · let s : Schedule r := {
        traj := fun i t ↦
          if hmem : i ∈ hbHelperIdxList r l then
            sSub.traj ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ t
          else (r i).pos
        init := fun i ↦ by
          by_cases hmem : i ∈ hbHelperIdxList r l
          · simp only [hmem, ↓reduceDIte]
            have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
            have hinit := sSub.init
              ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩
            rw [show fam ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ =
              r i by dsimp only [fam]; rw [hbHelperRobots_succ, hspec]] at hinit
            exact hinit
          · simp [hmem]
        speed_bound := fun i ↦ by
          by_cases hmem : i ∈ hbHelperIdxList r l
          · simp only [hmem, ↓reduceDIte]
            have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
            have hlip := sSub.speed_bound
              ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩
            rw [show fam ⟨(Classical.choose (List.mem_iff_get.mp hmem)).val + 1, by omega⟩ =
              r i by dsimp only [fam]; rw [hbHelperRobots_succ, hspec]] at hlip
            exact hlip
          · simp only [hmem, ↓reduceDIte]; exact lipschitzWith_const_real _ }
      have hagree : ∀ (k : Fin (c.len + 1)) (t : ℝ),
          s.traj (idxOf (c.rob k)) t = sSub.traj (c.rob k) t := by
        intro k t
        have hrob_val : (c.rob k).val ≠ 0 := fun h ↦ h0_ex ⟨k, Fin.ext h⟩
        simp only [idxOf, hrob_val, ↓reduceDIte]
        set j : Fin (hbHelperIdxList r l).length := ⟨(c.rob k).val - 1, by omega⟩
        have hmem : (hbHelperIdxList r l).get j ∈ hbHelperIdxList r l := List.get_mem ..
        simp only [s, hmem, ↓reduceDIte]
        have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
        have hjeq := List.nodup_iff_injective_get.mp hnodup_H hspec
        congr 1; exact Fin.ext (by simp [j, hjeq]; omega)
      let c' : RelayChain s := {
        len := c.len, rob := fun k ↦ idxOf (c.rob k), tStart := c.tStart, tEnd := c.tEnd
        start_nonneg := c.start_nonneg
        start_at_zero := by rw [hagree]; exact c.start_at_zero
        leg_le := c.leg_le, time_link := c.time_link
        pos_link := fun k ↦ by rw [hagree, hagree]; exact c.pos_link k }
      refine ⟨s, delivered_iff.mpr ⟨c'.lastRobot, ?_, ?_⟩⟩
      · rw [← hcend]; exact c'.hasMessage
      · rw [← hcend]
        exact (hagree (Fin.last c.len) c.endTime).trans hcpos

/-! ### Exact `O(n^2 log n)` Offline Algorithm (`thm:hb_offline`, `main.tex:673`) -/

/-- Inner loop of the offline Half-Broadcast algorithm over candidate helpers `l ∈ L`. -/
noncomputable def hbRightOfflineLoop {n : ℕ} (r : Fin n → Robot) :
    List (Fin n) → WithTop ℝ → TimeM ℕ (WithTop ℝ)
  | [], acc => pure acc
  | l :: ls, acc =>
      TimeM.tick (n + 1) >>= fun _ ↦
      ponyOfflineAlg (hbHelperRobots r l) >>= fun t ↦
      hbRightOfflineLoop r ls (min acc (t : WithTop ℝ))

/-- Exact offline computation of the optimal delivery time to `+1` (`WithTop ℝ`). -/
noncomputable def hbRightOfflineAlg {n : ℕ} (r : Fin n → Robot) : TimeM ℕ (WithTop ℝ) :=
  TimeM.tick (n + 1) >>= fun _ ↦
  if (rightIdxList r).length = 0 then
    hbRightOfflineLoop r (leftIdxList r) ⊤
  else
    ponyOfflineAlg (hbRightRobots r) >>= fun tR ↦
    hbRightOfflineLoop r (leftIdxList r) (tR : WithTop ℝ)

/-- **Offline Half-Broadcast Algorithm (`thm:hb_offline`, `main.tex:673`)**: computes
`optHalfBroadcast r` in `O(n^2 log n)` operations by invoking `ponyOfflineAlg` on `R \ L` and on
`{|l|} ∪ {j ∈ R \ L | v(l) ≤ v(j)}` for each `l ∈ L`, and taking the minimum with the reflected
`-1` direction. -/
noncomputable def hbOfflineAlg {n : ℕ} (r : Fin n → Robot) : TimeM ℕ ℝ :=
  hbRightOfflineAlg r >>= fun tR ↦
  hbRightOfflineAlg (reflectRobots r) >>= fun tL ↦
  pure ((min tR tL).untopD 0)

private theorem hbRightOfflineLoop_time_le {n : ℕ} (r : Fin n → Robot) :
    ∀ (ls : List (Fin n)) (acc : WithTop ℝ),
      (∀ l ∈ ls, (r l).pos < 0) →
      (hbRightOfflineLoop r ls acc).time ≤
        ls.length * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) := by
  intro ls
  induction ls with
  | nil => intro acc _; simp [hbRightOfflineLoop]
  | cons l ls ih =>
    intro acc hls
    simp only [hbRightOfflineLoop, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hl : (r l).pos < 0 := hls l (List.mem_cons_self ..)
    have hlen_le : (hbHelperIdxList r l).length + 1 ≤ n := by
      have hcard_R := rightIdxList_length_add_leftIdxList_length r
      have hL_pos : 1 ≤ (leftIdxList r).length :=
        List.length_pos_of_mem ((mem_leftIdxList_iff r l).mpr hl)
      have hflt : (hbHelperIdxList r l).length ≤ (rightIdxList r).length := by
        classical exact List.length_filter_le ..
      omega
    have hpony := thm_pony_offline_time (hbHelperRobots r l)
    have hclog := Nat.clog_monotone 2 (show (hbHelperIdxList r l).length + 1 + 2 ≤ n + 2 by omega)
    have hpony' : (ponyOfflineAlg (hbHelperRobots r l)).time ≤
        10 * (n + 2) * (Nat.clog 2 (n + 2) + 1) :=
      le_trans hpony (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega))
    have hrec := ih (min acc ((ponyOfflineAlg (hbHelperRobots r l)).ret : WithTop ℝ))
      (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx))
    have h1 : n + 1 ≤ (n + 2) * (Nat.clog 2 (n + 2) + 1) := by
      have : 1 ≤ Nat.clog 2 (n + 2) + 1 := by omega
      calc n + 1 ≤ (n + 2) * 1 := by omega
        _ ≤ (n + 2) * (Nat.clog 2 (n + 2) + 1) := Nat.mul_le_mul_left _ this
    have hsplit : (ls.length + 1) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) =
        (n + 2) * (Nat.clog 2 (n + 2) + 1) + 10 * (n + 2) * (Nat.clog 2 (n + 2) + 1) +
          ls.length * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) := by ring
    omega

/-- Time complexity of `hbOfflineAlg`: `O(n^2 log n)` operations in `TimeM ℕ`. -/
theorem thm_hb_offline_time {n : ℕ} (r : Fin n → Robot) :
    (hbOfflineAlg r).time ≤ 11 * (n + 2) ^ 2 * (Nat.clog 2 (n + 2) + 1) := by
  have hdir : ∀ r' : Fin n → Robot, (hbRightOfflineAlg r').time ≤
      ((leftIdxList r').length + 1) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) := by
    intro r'
    unfold hbRightOfflineAlg
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hloop := hbRightOfflineLoop_time_le r' (leftIdxList r')
    have h1 : n + 1 ≤ (n + 2) * (Nat.clog 2 (n + 2) + 1) := by
      have : 1 ≤ Nat.clog 2 (n + 2) + 1 := by omega
      calc n + 1 ≤ (n + 2) * 1 := by omega
        _ ≤ (n + 2) * (Nat.clog 2 (n + 2) + 1) := Nat.mul_le_mul_left _ this
    split_ifs with h0
    · have hrec := hloop ⊤ (fun l hl ↦ (mem_leftIdxList_iff r' l).mp hl)
      have h11 : (n + 2) * (Nat.clog 2 (n + 2) + 1) ≤ 11 * (n + 2) * (Nat.clog 2 (n + 2) + 1) := by
        nlinarith
      have hsplit : ((leftIdxList r').length + 1) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) =
          11 * (n + 2) * (Nat.clog 2 (n + 2) + 1) +
            (leftIdxList r').length * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) := by ring
      omega
    · simp only [TimeM.time_bind]
      have hrec := hloop ((ponyOfflineAlg (hbRightRobots r')).ret : WithTop ℝ)
        (fun l hl ↦ (mem_leftIdxList_iff r' l).mp hl)
      have hlen_R : (rightIdxList r').length ≤ n := by
        have := rightIdxList_length_add_leftIdxList_length r'; omega
      have hpony := thm_pony_offline_time (hbRightRobots r')
      have hclog := Nat.clog_monotone 2 (show (rightIdxList r').length + 2 ≤ n + 2 by omega)
      have hpony' : (ponyOfflineAlg (hbRightRobots r')).time ≤
          10 * (n + 2) * (Nat.clog 2 (n + 2) + 1) :=
        le_trans hpony (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega))
      have hsplit : ((leftIdxList r').length + 1) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) =
          (n + 2) * (Nat.clog 2 (n + 2) + 1) + 10 * (n + 2) * (Nat.clog 2 (n + 2) + 1) +
            (leftIdxList r').length * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) := by ring
      omega
  have hsum_len : (leftIdxList r).length + (leftIdxList (reflectRobots r)).length ≤ n := by
    classical
    have hdisj : ∀ x, x ∈ leftIdxList r → x ∉ leftIdxList (reflectRobots r) := by
      intro x hx1 hx2
      have h1 := (mem_leftIdxList_iff r x).mp hx1
      have h2 := (mem_leftIdxList_iff (reflectRobots r) x).mp hx2
      simp [reflectRobots_apply] at h2; linarith
    have hnd : (leftIdxList r ++ leftIdxList (reflectRobots r)).Nodup :=
      List.nodup_append.mpr ⟨leftIdxList_nodup r, leftIdxList_nodup _, fun a ha b hb heq ↦
        hdisj a ha (heq ▸ hb)⟩
    have hle : (leftIdxList r ++ leftIdxList (reflectRobots r)).length =
        (leftIdxList r ++ leftIdxList (reflectRobots r)).toFinset.card :=
      (List.toFinset_card_of_nodup hnd).symm
    have hcard : (leftIdxList r ++ leftIdxList (reflectRobots r)).toFinset.card ≤ n := by
      simpa using Finset.card_le_univ (leftIdxList r ++ leftIdxList (reflectRobots r)).toFinset
    rw [← List.length_append, hle]
    exact hcard
  unfold hbOfflineAlg
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have h1 := hdir r
  have h2 := hdir (reflectRobots r)
  have hcomb : ((leftIdxList r).length + 1) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) +
      ((leftIdxList (reflectRobots r)).length + 1) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) ≤
      (n + 2) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsq : (n + 2) * (11 * (n + 2) * (Nat.clog 2 (n + 2) + 1)) =
      11 * (n + 2) ^ 2 * (Nat.clog 2 (n + 2) + 1) := by ring
  omega

private theorem hbRightOfflineLoop_ret_le_init {n : ℕ} (r : Fin n → Robot) :
    ∀ (ls : List (Fin n)) (acc : WithTop ℝ), (hbRightOfflineLoop r ls acc).ret ≤ acc := by
  intro ls
  induction ls with
  | nil => intro acc; exact le_rfl
  | cons l ls ih =>
    intro acc
    simp only [hbRightOfflineLoop, TimeM.ret_bind]
    exact le_trans (ih _) (min_le_left _ _)

private theorem hbRightOfflineLoop_ret_le_mem {n : ℕ} (r : Fin n → Robot) :
    ∀ (ls : List (Fin n)) (acc : WithTop ℝ) {l : Fin n}, l ∈ ls →
      (hbRightOfflineLoop r ls acc).ret ≤
        ((ponyOfflineAlg (hbHelperRobots r l)).ret : WithTop ℝ) := by
  intro ls
  induction ls with
  | nil => intro _ _ h; simp at h
  | cons a ls ih =>
    intro acc l hl
    simp only [hbRightOfflineLoop, TimeM.ret_bind]
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact le_trans (hbRightOfflineLoop_ret_le_init r ls _) (min_le_right _ _)
    · exact ih _ hmem

private theorem hbRightOfflineLoop_sound {n : ℕ} (r : Fin n → Robot) (hi : OnSymmInterval r) :
    ∀ (ls : List (Fin n)) (acc : WithTop ℝ),
      (∀ l ∈ ls, (r l).pos < 0) →
      (∀ t : ℝ, acc = (t : WithTop ℝ) → ∃ s : Schedule r, Delivered s 1 t) →
      ∀ t : ℝ, (hbRightOfflineLoop r ls acc).ret = (t : WithTop ℝ) →
        ∃ s : Schedule r, Delivered s 1 t := by
  intro ls
  induction ls with
  | nil => intro acc _ hacc t ht; exact hacc t ht
  | cons l ls ih =>
    intro acc hls hacc t ht
    simp only [hbRightOfflineLoop, TimeM.ret_bind] at ht
    apply ih (min acc ((ponyOfflineAlg (hbHelperRobots r l)).ret : WithTop ℝ))
      (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)) _ t ht
    intro t' hmin
    have hl : (r l).pos < 0 := hls l (List.mem_cons_self ..)
    have hcorr : (ponyOfflineAlg (hbHelperRobots r l)).ret =
        ponyTime (hbHelperRobots r l) (Nat.succ_pos _) := by
      rw [thm_pony_offline_correct _ (Nat.succ_pos _) (hbHelperRobots_onUnit hi hl),
        ← thm_pony_online _ (Nat.succ_pos _) (hbHelperRobots_onUnit hi hl).nonneg]
    cases acc with
    | top =>
      rw [min_eq_right le_top, WithTop.coe_eq_coe] at hmin
      rw [← hmin, hcorr]; exact hbHelper_sound r hi hl
    | coe a =>
      simp only [← WithTop.coe_min, WithTop.coe_eq_coe] at hmin
      rcases le_total a (ponyOfflineAlg (hbHelperRobots r l)).ret with hle | hle
      · rw [min_eq_left hle] at hmin; exact hacc t' (by rw [hmin])
      · rw [min_eq_right hle] at hmin; rw [← hmin, hcorr]; exact hbHelper_sound r hi hl

private theorem hbRightOfflineAlg_sound {n : ℕ} (r : Fin n → Robot) (hi : OnSymmInterval r) :
    ∀ t : ℝ, (hbRightOfflineAlg r).ret = (t : WithTop ℝ) →
      ∃ s : Schedule r, Delivered s 1 t := by
  intro t ht
  unfold hbRightOfflineAlg at ht
  simp only [TimeM.ret_bind] at ht
  split_ifs at ht with h0
  · exact hbRightOfflineLoop_sound r hi (leftIdxList r) ⊤
      (fun l hl ↦ (mem_leftIdxList_iff r l).mp hl)
      (fun _ h ↦ False.elim (WithTop.top_ne_coe h)) t ht
  · simp only [TimeM.ret_bind] at ht
    have hR : 0 < (rightIdxList r).length := Nat.pos_of_ne_zero h0
    apply hbRightOfflineLoop_sound r hi (leftIdxList r)
      ((ponyOfflineAlg (hbRightRobots r)).ret : WithTop ℝ)
      (fun l hl ↦ (mem_leftIdxList_iff r l).mp hl) _ t ht
    intro t' heq
    have hteq : t' = ponyTime (hbRightRobots r) hR := by
      have h1 := WithTop.coe_inj.mp heq.symm
      have hiR : OnUnitInterval (hbRightRobots r) := by
        rw [onUnitInterval_iff]; intro k
        exact ⟨hbRightRobots_nonneg r k, (onSymmInterval_iff.mp hi _).2⟩
      rw [thm_pony_offline_correct (hbRightRobots r) hR hiR,
        ← thm_pony_online (hbRightRobots r) hR (hbRightRobots_nonneg r)] at h1
      exact h1
    subst hteq
    have hs := ponyOnlineSchedule_solves (hbRightRobots r) hR (hbRightRobots_nonneg r)
    rcases delivered_iff.mp (solvesPonyExpress_iff.mp hs).2 with ⟨k, hm, hx⟩
    have hn : 0 < n := by
      have := List.length_pos_iff.mp hR
      obtain ⟨i, _⟩ := List.exists_mem_of_ne_nil _ this
      exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact ⟨hbOnlineSchedule r hn, delivered_iff.mpr ⟨(rightIdxList r).get k,
      embed_hasMessage_pos (hbOnlineSchedule_traj_right r hn hR) hm,
      by rw [hbOnlineSchedule_traj_right r hn hR]; exact hx⟩⟩

private theorem hbRightOfflineAlg_complete {n : ℕ} (r : Fin n → Robot) (hi : OnSymmInterval r)
    {s : Schedule r} {T : ℝ} (hd : Delivered s 1 T) :
    (hbRightOfflineAlg r).ret ≤ (T : WithTop ℝ) := by
  obtain ⟨c, hcpos, hcend, _, _, _, hinit_pos⟩ := exists_minimal_relayChain hd
  by_cases h0pos : 0 ≤ (r (c.rob 0)).pos
  · have hmem0 : c.rob 0 ∈ rightIdxList r := (mem_rightIdxList_iff r _).mpr h0pos
    have hR : 0 < (rightIdxList r).length := List.length_pos_of_mem hmem0
    have hRne : (rightIdxList r).length ≠ 0 := Nat.ne_of_gt hR
    have hle_R : (hbRightOfflineAlg r).ret ≤
        ((ponyOfflineAlg (hbRightRobots r)).ret : WithTop ℝ) := by
      unfold hbRightOfflineAlg
      simp only [TimeM.ret_bind, hRne, ↓reduceIte]
      exact hbRightOfflineLoop_ret_le_init r (leftIdxList r) _
    have hiR : OnUnitInterval (hbRightRobots r) := by
      rw [onUnitInterval_iff]; intro k
      exact ⟨hbRightRobots_nonneg r k, (onSymmInterval_iff.mp hi _).2⟩
    rw [thm_pony_offline_correct (hbRightRobots r) hR hiR] at hle_R
    apply le_trans hle_R
    rw [WithTop.coe_le_coe]
    let sR : Schedule (hbRightRobots r) := {
      traj := fun k t ↦ s.traj ((rightIdxList r).get k) t
      init := fun k ↦ s.init _
      speed_bound := fun k ↦ s.speed_bound _ }
    have hall_mem : ∀ k : Fin (c.len + 1), c.rob k ∈ rightIdxList r := fun k ↦ by
      by_cases hk0 : k.val = 0
      · have : k = 0 := Fin.ext hk0; rw [this]; exact hmem0
      · exact (mem_rightIdxList_iff r _).mpr (hinit_pos k (Nat.pos_of_ne_zero hk0)).le
    let cR : RelayChain sR := {
      len := c.len
      rob := fun k ↦ Classical.choose (List.mem_iff_get.mp (hall_mem k))
      tStart := c.tStart, tEnd := c.tEnd, start_nonneg := c.start_nonneg
      start_at_zero := by
        have hspec := Classical.choose_spec (List.mem_iff_get.mp (hall_mem 0))
        change s.traj ((rightIdxList r).get _) (c.tStart 0) = 0
        rw [hspec]; exact c.start_at_zero
      leg_le := c.leg_le, time_link := c.time_link
      pos_link := fun k ↦ by
        have hs1 := Classical.choose_spec (List.mem_iff_get.mp (hall_mem k.castSucc))
        have hs2 := Classical.choose_spec (List.mem_iff_get.mp (hall_mem k.succ))
        change s.traj ((rightIdxList r).get _) (c.tEnd k.castSucc) =
          s.traj ((rightIdxList r).get _) (c.tStart k.succ)
        rw [hs1, hs2]; exact c.pos_link k }
    have hdelR : Delivered sR 1 T := by
      refine delivered_iff.mpr
        ⟨cR.lastRobot, by rw [← hcend]; exact cR.hasMessage, ?_⟩
      have hspec := Classical.choose_spec (List.mem_iff_get.mp (hall_mem (Fin.last c.len)))
      rw [← hcend]
      change s.traj ((rightIdxList r).get (Classical.choose (List.mem_iff_get.mp
        (hall_mem (Fin.last c.len))))) (c.tEnd (Fin.last c.len)) = 1
      rw [hspec]; exact hcpos
    exact optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hd.nonneg_time, hdelR⟩)
  · set l := c.rob 0
    have hl : (r l).pos < 0 := not_le.mp h0pos
    have hl_mem : l ∈ leftIdxList r := (mem_leftIdxList_iff r l).mpr hl
    have hle_l : (hbRightOfflineAlg r).ret ≤
        ((ponyOfflineAlg (hbHelperRobots r l)).ret : WithTop ℝ) := by
      unfold hbRightOfflineAlg
      simp only [TimeM.ret_bind]
      split_ifs
      · exact hbRightOfflineLoop_ret_le_mem r (leftIdxList r) ⊤ hl_mem
      · simp only [TimeM.ret_bind]
        exact hbRightOfflineLoop_ret_le_mem r (leftIdxList r) _ hl_mem
    set fam := hbHelperRobots r l
    have hfam_pos : ∀ k, 0 ≤ (fam k).pos := (hbHelperRobots_onUnit hi hl).nonneg
    rw [thm_pony_offline_correct fam (Nat.succ_pos _) (hbHelperRobots_onUnit hi hl),
      ← thm_pony_online fam (Nat.succ_pos _) hfam_pos] at hle_l
    apply le_trans hle_l
    rw [WithTop.coe_le_coe]
    have ht0_ge : -(r l).pos ≤ (r l).speed * c.tStart 0 := by
      have h := s.abs_sub_init_le l c.start_nonneg
      rw [c.start_at_zero, zero_sub, abs_neg, abs_of_neg hl] at h
      exact h
    have hind : ∀ (k : ℕ) (hk : k ≤ c.len),
        s.traj (c.rob ⟨k, by omega⟩) (c.tEnd ⟨k, by omega⟩) ≤
          ponyFront fam (Nat.succ_pos _) (c.tEnd ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hmeet0 : (fam 0).pos - (fam 0).speed * c.tStart 0 ≤
            ponyFront fam (Nat.succ_pos _) (c.tStart 0) := by
          have hnn := ponyFront_nonneg fam (Nat.succ_pos _) hfam_pos (c.tStart 0)
          have h0 : fam 0 = (r l).reflect := hbHelperRobots_zero r l
          rw [h0, Robot.reflect_pos, Robot.reflect_speed]
          linarith
        have hsl := ponyFront_slope fam (Nat.succ_pos _) hfam_pos 0 (c.leg_le 0) hmeet0
        have hsub := s.sub_le_mul l (c.leg_le 0)
        rw [c.start_at_zero, sub_zero] at hsub
        have hnn := ponyFront_nonneg fam (Nat.succ_pos _) hfam_pos (c.tStart 0)
        have h0 : fam 0 = (r l).reflect := hbHelperRobots_zero r l
        rw [h0, Robot.reflect_speed] at hsl
        change s.traj l (c.tEnd 0) ≤ ponyFront fam (Nat.succ_pos _) (c.tEnd 0)
        linarith
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlink := c.time_link ⟨k, by omega⟩
        have hpos := c.pos_link ⟨k, by omega⟩
        have hi1 : (⟨k, by omega⟩ : Fin c.len).castSucc = ⟨k, by omega⟩ := rfl
        have hi2 : (⟨k, by omega⟩ : Fin c.len).succ = ⟨k + 1, by omega⟩ := rfl
        rw [hi1, hi2] at hlink hpos
        set j := c.rob ⟨k + 1, by omega⟩
        set t₁ := c.tStart ⟨k + 1, by omega⟩
        set t₂ := c.tEnd ⟨k + 1, by omega⟩
        have hstart_le : s.traj j t₁ ≤ ponyFront fam (Nat.succ_pos _) t₁ := by
          rw [← hpos, ← hlink]; exact hprev
        have ht12 : t₁ ≤ t₂ := c.leg_le ⟨k + 1, by omega⟩
        have hsub := s.sub_le_mul j ht12
        by_cases hv : (r l).speed ≤ (r j).speed
        · have hj_pos : 0 ≤ (r j).pos :=
            (hinit_pos ⟨k + 1, by omega⟩ (Nat.succ_pos k)).le
          have hj_mem : j ∈ hbHelperIdxList r l := by
            classical
            exact List.mem_filter.mpr
              ⟨(mem_rightIdxList_iff r j).mpr hj_pos, decide_eq_true_eq.mpr hv⟩
          obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hj_mem
          let idx' : Fin ((hbHelperIdxList r l).length + 1) := ⟨idx.val + 1, by omega⟩
          have hfam_idx : fam idx' = r j := by
            rw [show fam idx' = r ((hbHelperIdxList r l).get idx) from hbHelperRobots_succ r l idx,
              hidx_eq]
          have hmeet : (fam idx').pos - (fam idx').speed * t₁ ≤
              ponyFront fam (Nat.succ_pos _) t₁ := by
            rw [hfam_idx]
            exact le_trans (s.init_sub_le_traj j (c.tStart_nonneg _)) hstart_le
          have hsl := ponyFront_slope fam (Nat.succ_pos _) hfam_pos idx' ht12 hmeet
          rw [hfam_idx] at hsl
          linarith
        · have hvlt : (r j).speed < (r l).speed := not_le.mp hv
          have ht0_le_t1 : c.tStart 0 ≤ t₁ := c.tStart_mono (Fin.zero_le _)
          have hmeet0 : (fam 0).pos - (fam 0).speed * t₁ ≤
              ponyFront fam (Nat.succ_pos _) t₁ := by
            have hnn := ponyFront_nonneg fam (Nat.succ_pos _) hfam_pos t₁
            have h0 : fam 0 = (r l).reflect := hbHelperRobots_zero r l
            rw [h0, Robot.reflect_pos, Robot.reflect_speed]
            nlinarith [(r l).speed_pos]
          have hsl := ponyFront_slope fam (Nat.succ_pos _) hfam_pos 0 ht12 hmeet0
          have h0 : fam 0 = (r l).reflect := hbHelperRobots_zero r l
          rw [h0, Robot.reflect_speed] at hsl
          nlinarith
    have hlast := hind c.len le_rfl
    have h1 : (1 : ℝ) ≤ ponyFront fam (Nat.succ_pos _) T := by
      have hidx : (⟨c.len, by omega⟩ : Fin (c.len + 1)) = Fin.last c.len := rfl
      rw [hidx] at hlast
      change s.traj c.lastRobot c.endTime ≤ ponyFront fam (Nat.succ_pos _) c.endTime at hlast
      rw [hcpos, hcend] at hlast
      exact hlast
    by_contra hlt
    have hlt1 :=
      ponyFront_lt_one_of_lt fam (Nat.succ_pos _) hfam_pos hd.nonneg_time (not_le.mp hlt)
    linarith

/-- Exact correctness of `hbOfflineAlg`, together with attainment of `optHalfBroadcast r`. -/
theorem thm_hb_offline_correct {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r) :
    (hbOfflineAlg r).ret = optHalfBroadcast r ∧
    ∃ s : Schedule r, SolvesHalfBroadcast s (optHalfBroadcast r) := by
  obtain ⟨s0, hd0⟩ := exists_solo_delivery r ⟨0, hn⟩ 1
  have hle_R : (hbRightOfflineAlg r).ret ≤
      ((|(r ⟨0, hn⟩).pos| + 1) / (r ⟨0, hn⟩).speed : WithTop ℝ) :=
    hbRightOfflineAlg_complete r hi (by simpa [abs_one] using hd0)
  have hne_top : min (hbRightOfflineAlg r).ret (hbRightOfflineAlg (reflectRobots r)).ret ≠ ⊤ := by
    intro htop
    have h1 := le_trans
      (min_le_left (hbRightOfflineAlg r).ret (hbRightOfflineAlg (reflectRobots r)).ret) hle_R
    rw [htop] at h1
    exact WithTop.coe_ne_top (top_le_iff.mp h1)
  obtain ⟨tStar, htStar_eq⟩ : ∃ tStar : ℝ,
      min (hbRightOfflineAlg r).ret (hbRightOfflineAlg (reflectRobots r)).ret =
        (tStar : WithTop ℝ) :=
    WithTop.ne_top_iff_exists.mp hne_top |> fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩
  have hret_eq : (hbOfflineAlg r).ret = tStar := by
    unfold hbOfflineAlg; simp only [TimeM.ret_bind, TimeM.ret_pure, htStar_eq]; rfl
  have hex_sol : ∃ s : Schedule r, SolvesHalfBroadcast s tStar := by
    rcases le_total (hbRightOfflineAlg r).ret (hbRightOfflineAlg (reflectRobots r)).ret with h | h
    · rw [min_eq_left h] at htStar_eq
      obtain ⟨s, hd1⟩ := hbRightOfflineAlg_sound r hi tStar htStar_eq
      exact ⟨s, solvesHalfBroadcast_iff.mpr ⟨hd1.nonneg_time, Or.inl hd1⟩⟩
    · rw [min_eq_right h] at htStar_eq
      obtain ⟨s', hd1⟩ := hbRightOfflineAlg_sound (reflectRobots r) hi.reflect tStar htStar_eq
      exact ⟨s'.unreflect, solvesHalfBroadcast_iff.mpr
        ⟨hd1.nonneg_time, Or.inr (by simpa using hd1.unreflect)⟩⟩
  have hopt_eq : tStar = optHalfBroadcast r := by
    apply le_antisymm
    · apply le_optHalfBroadcast hn
      intro s T hs
      have hmin_le : (tStar : WithTop ℝ) ≤ (T : WithTop ℝ) := by
        rw [← htStar_eq]
        rcases (solvesHalfBroadcast_iff.mp hs).2 with h1 | hm1
        · exact le_trans (min_le_left _ _) (hbRightOfflineAlg_complete r hi h1)
        · exact le_trans (min_le_right _ _)
            (hbRightOfflineAlg_complete (reflectRobots r) hi.reflect (by simpa using hm1.reflect))
      exact WithTop.coe_le_coe.mp hmin_le
    · obtain ⟨s, hs⟩ := hex_sol
      exact optHalfBroadcast_le hs
  rw [hret_eq, hopt_eq]
  exact ⟨rfl, hopt_eq ▸ hex_sol⟩

/-- **Theorem 3.6 (`thm:hb_offline`, `main.tex:673`)**: `hbOfflineAlg` computes the exact optimal
Half-Broadcast delivery time `optHalfBroadcast r` in `O(n^2 log n)` operations. -/
theorem thm_hb_offline {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r) :
    (hbOfflineAlg r).ret = optHalfBroadcast r ∧
    (hbOfflineAlg r).time ≤ 11 * (n + 2) ^ 2 * (Nat.clog 2 (n + 2) + 1) :=
  ⟨(thm_hb_offline_correct r hn hi).1, thm_hb_offline_time r⟩

/-! ### Lemma 3.5 (`lemma:hb_helper`) and Lemma 3.4 (`lemma:hb_deliver`) -/

/-- **Lemma 3.5 (`lemma:hb_helper`, `main.tex:653`)**: There exists an optimal Half-Broadcast
schedule and causal `RelayChain` delivering at `optHalfBroadcast r` in which at most one robot
(namely `c.rob 0`) starts in the half-interval opposite the delivered endpoint. -/
theorem lemma_hb_helper {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r) :
    ∃ (s : Schedule r) (c : RelayChain s),
      c.endTime = optHalfBroadcast r ∧
      ((s.traj c.lastRobot c.endTime = 1 ∧
        ∀ k : Fin (c.len + 1), 0 < k.val → 0 < (r (c.rob k)).pos) ∨
       (s.traj c.lastRobot c.endTime = -1 ∧
        ∀ k : Fin (c.len + 1), 0 < k.val → (r (c.rob k)).pos < 0)) := by
  obtain ⟨s, hs⟩ := (thm_hb_offline_correct r hn hi).2
  rcases (solvesHalfBroadcast_iff.mp hs).2 with h1 | hm1
  · obtain ⟨c, hcpos, hcend, _, _, _, hinit⟩ := exists_minimal_relayChain h1
    exact ⟨s, c, hcend, Or.inl ⟨hcpos, hinit⟩⟩
  · obtain ⟨c, hcpos, hcend, _, _, _, hinit⟩ :=
      exists_minimal_relayChain (by simpa using hm1.reflect)
    let c' : RelayChain s := {
      len := c.len, rob := c.rob, tStart := c.tStart, tEnd := c.tEnd
      start_nonneg := c.start_nonneg
      start_at_zero := by
        have h := c.start_at_zero; simp only [Schedule.reflect_traj, neg_eq_zero] at h; exact h
      leg_le := c.leg_le, time_link := c.time_link
      pos_link := fun k ↦ by
        have h := c.pos_link k; simp only [Schedule.reflect_traj, neg_inj] at h; exact h }
    refine ⟨s, c', hcend, Or.inr ⟨?_, fun k hk ↦ ?_⟩⟩
    · simp only [Schedule.reflect_traj] at hcpos
      simpa [c', RelayChain.lastRobot_eq_rob_last, RelayChain.endTime_eq_tEnd_last] using
        (by linarith : s.traj c.lastRobot c.endTime = -1)
    · have h := hinit k hk
      simp only [reflectRobots_apply, Robot.reflect_pos] at h; linarith

/-- Reroute a fastest robot `w` with `p(w) ∈ [0, 1]` and `v(w) ≥ max_k v(c.rob k)` along
`msgPathAux c` so that `w` delivers to `+1` at `c.endTime`. -/
private theorem reroute_fastest_deliver {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    (c : RelayChain s) (hcpos : s.traj c.lastRobot c.endTime = 1) (hinj : Function.Injective c.rob)
    (w : Fin n) (hw0 : 0 ≤ (r w).pos) (hw1 : (r w).pos ≤ 1)
    (hw_fast : ∀ k : Fin (c.len + 1), (r (c.rob k)).speed ≤ (r w).speed) :
    ∃ s' : Schedule r, HasMessage s' w c.endTime ∧ s'.traj w c.endTime = 1 := by
  classical
  set path : ℝ → ℝ := msgPathAux c c.len le_rfl
  have hpath_lip : LipschitzWith (r w).nnSpeed path :=
    msgPathAux_lip c c.len le_rfl (fun j _ ↦ hw_fast j)
  have hpath_end : path c.endTime = 1 := by
    have h1 := msgPathAux_at_end c c.len le_rfl
    have hidx : (⟨c.len, by omega⟩ : Fin (c.len + 1)) = Fin.last c.len := rfl
    rw [hidx] at h1
    exact h1.trans hcpos
  have hpath_start : path (c.tStart 0) = 0 := msgPathAux_at_start0 c c.len le_rfl
  by_cases hmem : ∃ k₀ : Fin (c.len + 1), c.rob k₀ = w
  · obtain ⟨k₀, hk₀⟩ := hmem
    let fw : ℝ → ℝ := fun t ↦ if t ≤ c.tEnd k₀ then s.traj w t else path t
    have hfw_eq : s.traj w (c.tEnd k₀) = path (c.tEnd k₀) := by
      have h1 := msgPathAux_at_end c k₀.val (by omega)
      have h2 : path (c.tEnd k₀) = msgPathAux c k₀.val (by omega) (c.tEnd k₀) := by
        have haux : ∀ (m : ℕ) (hm : m ≤ c.len), k₀.val ≤ m →
            msgPathAux c m hm (c.tEnd k₀) = msgPathAux c k₀.val (by omega) (c.tEnd k₀) := by
          intro m
          induction m with
          | zero =>
            intro hm hle
            exact msgPathAux_congr c hm (by omega) (by omega) _
          | succ m ih =>
            intro hm hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact msgPathAux_congr c hm (by omega) heq.symm _
            · have htle : c.tEnd k₀ ≤ c.tEnd ⟨m, by omega⟩ :=
                c.tEnd_mono (by simp [Fin.le_def]; omega)
              simp only [msgPathAux, htle, ↓reduceIte]
              exact ih (by omega) (by omega)
        exact haux c.len le_rfl (by omega)
      rw [h2, ← hk₀]; exact h1.symm
    have hfw_lip : LipschitzWith (r w).nnSpeed fw :=
      lipschitzWith_ite_le (c.tEnd k₀) (s.speed_bound w) hpath_lip hfw_eq
    let s' : Schedule r := {
      traj := fun i t ↦ if i = w then fw t else s.traj i t
      init := fun i ↦ by
        by_cases hiw : i = w
        · subst hiw; simp [fw, c.tEnd_nonneg k₀, s.init i]
        · simp [hiw, s.init i]
      speed_bound := fun i ↦ by
        by_cases hiw : i = w
        · subst hiw; simpa using hfw_lip
        · simp only [hiw, ↓reduceIte]; exact s.speed_bound i }
    have hmsg_k0 : HasMessage s' w (c.tEnd k₀) := by
      have hprefix : ∀ (j : ℕ) (hj : j ≤ k₀.val),
          HasMessage s' (c.rob ⟨j, by omega⟩) (c.tEnd ⟨j, by omega⟩) := by
        intro j
        induction j with
        | zero =>
          intro _
          have h0 : s'.traj (c.rob 0) (c.tStart 0) = 0 := by
            by_cases hw0' : c.rob 0 = w
            · have hk00 : k₀ = 0 := hinj (hk₀.trans hw0'.symm)
              have hle0 : c.tStart 0 ≤ c.tEnd k₀ := by rw [hk00]; exact c.leg_le 0
              simp only [s', hw0', ↓reduceIte, fw, hle0]
              rw [← hw0']; exact c.start_at_zero
            · simp only [s', hw0', ↓reduceIte]; exact c.start_at_zero
          exact .wait (c.rob 0) (c.leg_le 0) (.source _ _ c.start_nonneg h0)
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hlink := c.time_link ⟨j, by omega⟩
          have hpos := c.pos_link ⟨j, by omega⟩
          have hi1 : (⟨j, by omega⟩ : Fin c.len).castSucc = ⟨j, by omega⟩ := rfl
          have hi2 : (⟨j, by omega⟩ : Fin c.len).succ = ⟨j + 1, by omega⟩ := rfl
          rw [hi1, hi2] at hlink hpos
          have hprev' : HasMessage s' (c.rob ⟨j, by omega⟩) (c.tStart ⟨j + 1, by omega⟩) := by
            rwa [← hlink]
          have hle1 : c.tStart ⟨j + 1, by omega⟩ ≤ c.tEnd k₀ := by
            rw [← hlink]; exact c.tEnd_mono (by simp [Fin.le_def]; omega)
          have hmeet : s'.traj (c.rob ⟨j, by omega⟩) (c.tStart ⟨j + 1, by omega⟩) =
              s'.traj (c.rob ⟨j + 1, by omega⟩) (c.tStart ⟨j + 1, by omega⟩) := by
            have ha : s'.traj (c.rob ⟨j, by omega⟩) (c.tStart ⟨j + 1, by omega⟩) =
                s.traj (c.rob ⟨j, by omega⟩) (c.tStart ⟨j + 1, by omega⟩) := by
              by_cases hw' : c.rob ⟨j, by omega⟩ = w
              · simp only [s', hw', ↓reduceIte, fw, hle1]
              · simp only [s', hw', ↓reduceIte]
            have hb : s'.traj (c.rob ⟨j + 1, by omega⟩) (c.tStart ⟨j + 1, by omega⟩) =
                s.traj (c.rob ⟨j + 1, by omega⟩) (c.tStart ⟨j + 1, by omega⟩) := by
              by_cases hw' : c.rob ⟨j + 1, by omega⟩ = w
              · simp only [s', hw', ↓reduceIte, fw, hle1]
              · simp only [s', hw', ↓reduceIte]
            rw [ha, hb]; rw [hlink] at hpos; exact hpos
          exact .wait _ (c.leg_le _) (.relay hprev' hmeet)
      simpa [hk₀] using hprefix k₀.val le_rfl
    have hle_end : c.tEnd k₀ ≤ c.endTime := c.tEnd_mono (Fin.le_last k₀)
    refine ⟨s', .wait w hle_end hmsg_k0, ?_⟩
    simp only [s', ↓reduceIte, fw]
    by_cases hle : c.endTime ≤ c.tEnd k₀
    · have heq : c.endTime = c.tEnd k₀ := le_antisymm hle hle_end
      simp only [hle, ↓reduceIte]; rw [heq, hfw_eq, ← heq, hpath_end]
    · simp only [hle, ↓reduceIte, hpath_end]
  · have hcont : ContinuousOn path (Set.Icc (c.tStart 0) c.endTime) :=
      hpath_lip.continuous.continuousOn
    have ht_le : c.tStart 0 ≤ c.endTime :=
      le_trans (c.tStart_mono (Fin.zero_le _)) (c.leg_le (Fin.last c.len))
    have hmem_val : (r w).pos ∈ Set.Icc (path (c.tStart 0)) (path c.endTime) := by
      rw [hpath_start, hpath_end]; exact ⟨hw0, hw1⟩
    obtain ⟨tw, htw_mem, htw_eq⟩ := intermediate_value_Icc ht_le hcont hmem_val
    let fw : ℝ → ℝ := fun t ↦ if t ≤ tw then (r w).pos else path t
    have hfw_lip : LipschitzWith (r w).nnSpeed fw :=
      lipschitzWith_ite_le tw (lipschitzWith_const_real _) hpath_lip htw_eq.symm
    let s' : Schedule r := {
      traj := fun i t ↦ if i = w then fw t else s.traj i t
      init := fun i ↦ by
        by_cases hiw : i = w
        · subst hiw; simp [fw, le_trans c.start_nonneg htw_mem.1]
        · simp [hiw, s.init i]
      speed_bound := fun i ↦ by
        by_cases hiw : i = w
        · subst hiw; simpa using hfw_lip
        · simp only [hiw, ↓reduceIte]; exact s.speed_bound i }
    let c' : RelayChain s' := {
      len := c.len, rob := c.rob, tStart := c.tStart, tEnd := c.tEnd
      start_nonneg := c.start_nonneg
      start_at_zero := by
        have hne : c.rob 0 ≠ w := fun h ↦ hmem ⟨0, h⟩
        simp [s', hne, c.start_at_zero]
      leg_le := c.leg_le, time_link := c.time_link
      pos_link := fun k ↦ by
        have h1 : c.rob k.castSucc ≠ w := fun h ↦ hmem ⟨k.castSucc, h⟩
        have h2 : c.rob k.succ ≠ w := fun h ↦ hmem ⟨k.succ, h⟩
        simp [s', h1, h2, c.pos_link k] }
    have hpath_eq : ∀ k (hk : k ≤ c.len) t, msgPathAux c' k hk t = msgPathAux c k hk t := by
      intro k
      induction k with
      | zero =>
        intro _ t
        have hne : c.rob 0 ≠ w := fun h ↦ hmem ⟨0, h⟩
        simp only [msgPathAux, c', s', hne, ↓reduceIte]
      | succ k ih =>
        intro hk t
        have hne : c.rob ⟨k + 1, by omega⟩ ≠ w := fun h ↦ hmem ⟨_, h⟩
        simp only [msgPathAux, c', s', hne, ↓reduceIte, ih (by omega) t]
    obtain ⟨j', _, hj'_tr, hj'_msg⟩ := msgPathAux_carrier c' c.len le_rfl tw htw_mem.1 htw_mem.2
    have hmeet : s'.traj (c'.rob j') tw = s'.traj w tw := by
      rw [hj'_tr, hpath_eq c.len le_rfl tw]
      change path tw = s'.traj w tw
      rw [htw_eq]; simp [s', fw]
    have hw_tw : HasMessage s' w tw := .relay hj'_msg hmeet
    refine ⟨s', .wait w htw_mem.2 hw_tw, ?_⟩
    simp only [s', ↓reduceIte, fw]
    by_cases hle : c.endTime ≤ tw
    · have heq : c.endTime = tw := le_antisymm hle htw_mem.2
      simp only [hle, ↓reduceIte]; rw [← htw_eq, ← heq, hpath_end]
    · simp only [hle, ↓reduceIte, hpath_end]

/-- If `u, j` both start in `[-1, 0]` with `v(u) < v(j)`, then `u` and `j` together beat `u`'s
solo delivery time `(|p(u)| + 1) / v(u)` strictly. -/
private theorem two_robot_beats_solo {n : ℕ} {r : Fin n → Robot} (hi : OnSymmInterval r)
    {u j : Fin n} (hu : (r u).pos ≤ 0) (hj : (r j).pos ≤ 0) (hv : (r u).speed < (r j).speed) :
    optHalfBroadcast r < (|(r u).pos| + 1) / (r u).speed := by
  classical
  have huj : u ≠ j := fun h ↦ by rw [h] at hv; exact lt_irrefl _ hv
  set a : ℝ := -(r u).pos
  set b : ℝ := -(r j).pos
  set vu : ℝ := (r u).speed
  set vj : ℝ := (r j).speed
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : b ≤ 1 := by linarith [(onSymmInterval_iff.mp hi j).1]
  have hvu : 0 < vu := (r u).speed_pos
  have hvj : 0 < vj := (r j).speed_pos
  have habs_u : |(r u).pos| = a := by rw [abs_of_nonpos hu]
  rw [habs_u]
  by_cases hcmp : b / vj ≤ a / vu
  · obtain ⟨s0, hd0⟩ := exists_solo_delivery r j (-1)
    have hopt := optHalfBroadcast_le (solvesHalfBroadcast_iff.mpr ⟨hd0.nonneg_time, Or.inr hd0⟩)
    have habs_j : |(r j).pos| = b := by rw [abs_of_nonpos hj]
    rw [habs_j, abs_neg, abs_one, add_div] at hopt
    have hinv : 1 / vj < 1 / vu := one_div_lt_one_div_of_lt hvu hv
    rw [add_div]
    linarith
  · have hlt : a / vu < b / vj := not_le.mp hcmp
    set tu : ℝ := a / vu
    set tm : ℝ := (a + b) / (vu + vj)
    set m : ℝ := (vu * b - vj * a) / (vu + vj)
    set T2 : ℝ := tm + (1 - m) / vj
    have hsum_pos : 0 < vu + vj := by linarith
    have htu_nn : 0 ≤ tu := div_nonneg ha0 hvu.le
    have htu_lt_tm : tu < tm := by
      have h1 : a * vj < b * vu := by
        rw [div_lt_div_iff₀ hvu hvj] at hlt; linarith
      rw [div_lt_div_iff₀ hvu hsum_pos]; nlinarith
    have hm_pos : 0 < m := by
      have h1 : a * vj < b * vu := by
        rw [div_lt_div_iff₀ hvu hvj] at hlt; linarith
      exact div_pos (by linarith) hsum_pos
    have hm_lt1 : m < 1 := by
      rw [div_lt_one hsum_pos]; nlinarith
    have hm_eq_u : vu * (tm - tu) = m := by
      simp only [tm, tu, m]; field_simp [hvu.ne', hsum_pos.ne']; ring
    have hm_eq_j : -b + vj * tm = -m := by
      simp only [tm, m]; field_simp [hsum_pos.ne']; ring
    have htm_le_T2 : tm ≤ T2 := le_add_of_nonneg_right (div_nonneg (by linarith) hvj.le)
    let fu : ℝ → ℝ := fun t ↦
      if t ≤ 0 then -a
      else if t ≤ tu then -a + vu * t
      else if t ≤ tm then -vu * (t - tu)
      else -m
    let fj : ℝ → ℝ := fun t ↦
      if t ≤ 0 then -b
      else if t ≤ tm then -b + vj * t
      else if t ≤ T2 then -m - vj * (t - tm)
      else -1
    have hfu_lip : LipschitzWith (r u).nnSpeed fu := by
      have h3 : LipschitzWith (r u).nnSpeed (fun t ↦ if t ≤ tm then -vu * (t - tu) else -m) := by
        apply lipschitzWith_ite_le tm
        · have hl : LipschitzWith (r u).nnSpeed (fun t ↦ (-vu) * t + vu * tu) :=
            lipschitzWith_affine (by simp [vu, abs_of_pos hvu])
          convert hl using 1; ext t; ring
        · exact lipschitzWith_const_real _
        · linarith
      have h2 : LipschitzWith (r u).nnSpeed
          (fun t ↦ if t ≤ tu then -a + vu * t else if t ≤ tm then -vu * (t - tu) else -m) := by
        apply lipschitzWith_ite_le tu
        · have hl : LipschitzWith (r u).nnSpeed (fun t ↦ vu * t + (-a)) :=
            lipschitzWith_affine (by simp [vu, abs_of_pos hvu])
          convert hl using 1; ext t; ring
        · exact h3
        · simp only [htu_lt_tm.le, ↓reduceIte, sub_self, mul_zero, tu]
          field_simp [hvu.ne']; ring
      apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h2
      simp [htu_nn]
    have hfj_lip : LipschitzWith (r j).nnSpeed fj := by
      have h3 : LipschitzWith (r j).nnSpeed
          (fun t ↦ if t ≤ T2 then -m - vj * (t - tm) else -1) := by
        apply lipschitzWith_ite_le T2
        · have hl : LipschitzWith (r j).nnSpeed (fun t ↦ (-vj) * t + (vj * tm - m)) :=
            lipschitzWith_affine (by simp [vj, abs_of_pos hvj])
          convert hl using 1; ext t; ring
        · exact lipschitzWith_const_real _
        · simp only [T2]; field_simp [hvj.ne']; ring
      have h2 : LipschitzWith (r j).nnSpeed
          (fun t ↦ if t ≤ tm then -b + vj * t else if t ≤ T2 then -m - vj * (t - tm) else -1) := by
        apply lipschitzWith_ite_le tm
        · have hl : LipschitzWith (r j).nnSpeed (fun t ↦ vj * t + (-b)) :=
            lipschitzWith_affine (by simp [vj, abs_of_pos hvj])
          convert hl using 1; ext t; ring
        · exact h3
        · simp only [htm_le_T2, ↓reduceIte, sub_self, mul_zero, sub_zero]; exact hm_eq_j
      apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h2
      simp [le_trans htu_nn htu_lt_tm.le]
    let s2 : Schedule r := {
      traj := fun i t ↦ if i = u then fu t else if i = j then fj t else (r i).pos
      init := fun i ↦ by
        by_cases hiu : i = u
        · subst hiu; simp [fu, a]
        · by_cases hij : i = j
          · subst hij; simp [hiu, fj, b]
          · simp [hiu, hij]
      speed_bound := fun i ↦ by
        by_cases hiu : i = u
        · subst hiu; simpa using hfu_lip
        · by_cases hij : i = j
          · subst hij; simp only [hiu, ↓reduceIte]; exact hfj_lip
          · simp only [hiu, hij, ↓reduceIte]; exact lipschitzWith_const_real _ }
    have hmu : HasMessage s2 u tm := by
      refine .wait u htu_lt_tm.le (.source u tu htu_nn ?_)
      simp only [s2, ↓reduceIte, fu]
      by_cases h0 : tu ≤ 0
      · have ha_eq : a = 0 := by
          have : a / vu = 0 := le_antisymm h0 htu_nn
          exact (div_eq_zero_iff.mp this).resolve_right hvu.ne'
        simp [h0, ha_eq]
      · simp only [h0, le_rfl, ↓reduceIte, tu]; field_simp [hvu.ne']; ring
    have hmeet : s2.traj u tm = s2.traj j tm := by
      have hnot0 : ¬(tm ≤ 0) := not_le.mpr (lt_of_le_of_lt htu_nn htu_lt_tm)
      have hnotu : ¬(tm ≤ tu) := not_le.mpr htu_lt_tm
      simp only [s2, ↓reduceIte, huj.symm, fu, fj, hnot0, hnotu, le_rfl]
      linarith
    have hmj : HasMessage s2 j T2 := .wait j htm_le_T2 (.relay hmu hmeet)
    have hdel : Delivered s2 (-1) T2 := by
      refine delivered_iff.mpr ⟨j, hmj, ?_⟩
      have hnot0 : ¬(T2 ≤ 0) :=
        not_le.mpr (lt_of_lt_of_le (lt_of_le_of_lt htu_nn htu_lt_tm) htm_le_T2)
      have hnotm : ¬(T2 ≤ tm) := not_le.mpr (lt_add_of_pos_right tm (div_pos (by linarith) hvj))
      simp only [s2, huj.symm, ↓reduceIte, fj, hnot0, hnotm, le_rfl, T2]
      field_simp [hvj.ne']; ring
    have hopt_le : optHalfBroadcast r ≤ T2 :=
      optHalfBroadcast_le (solvesHalfBroadcast_iff.mpr ⟨hdel.nonneg_time, Or.inr hdel⟩)
    have hT2_lt : T2 < (a + 1) / vu := by
      have htm_eq : tm = (a + m) / vu := by
        simp only [tm, m]; field_simp [hvu.ne', hsum_pos.ne']; ring
      have hdiv_lt : (1 - m) / vj < (1 - m) / vu :=
        div_lt_div_of_pos_left (by linarith) hvu hv
      calc T2 = (a + m) / vu + (1 - m) / vj := by rw [← htm_eq]
        _ < (a + m) / vu + (1 - m) / vu := by linarith
        _ = (a + 1) / vu := by ring
    exact lt_of_le_of_lt hopt_le hT2_lt

/-- Direction-specific core of Lemma 3.4: if an optimal schedule delivers to `+1`, then either a
fastest robot in `(0, 1]` delivers to `+1`, or a robot in `[-1, 0]` faster than all robots in
`[-1, 1]` delivers to `+1`. -/
private theorem hb_deliver_right {n : ℕ} (r : Fin n → Robot) (hi : OnSymmInterval r)
    {s : Schedule r} (hd1 : Delivered s 1 (optHalfBroadcast r)) :
    ∃ (s' : Schedule r) (i : Fin n),
      HasMessage s' i (optHalfBroadcast r) ∧
      s'.traj i (optHalfBroadcast r) = 1 ∧
      (((r i).pos ≤ 0 ∧ ∀ j : Fin n, (r j).speed ≤ (r i).speed) ∨
       (0 < (r i).pos ∧ ∀ j : Fin n, 0 < (r j).pos → (r j).speed ≤ (r i).speed ∧
        ∀ k : Fin n, (r k).pos = 0 → (r k).speed ≤ (r i).speed)) := by
  classical
  obtain ⟨c, hcpos, hcend, hinj, _, _, hinit⟩ := exists_minimal_relayChain hd1
  have hne_c : (Finset.univ : Finset (Fin (c.len + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨kmax, _, hkmax_eq⟩ := Finset.exists_mem_eq_sup' hne_c (fun k ↦ (r (c.rob k)).speed)
  set V : ℝ := (r (c.rob kmax)).speed
  have hle_V : ∀ k : Fin (c.len + 1), (r (c.rob k)).speed ≤ V := fun k ↦ by
    rw [← hkmax_eq]; exact Finset.le_sup' (fun j ↦ (r (c.rob j)).speed) (Finset.mem_univ k)
  have hV_pos : 0 < V := (r (c.rob kmax)).speed_pos
  have hchain_dist : 1 ≤ V * (c.endTime - c.tStart 0) := by
    have hind : ∀ (k : ℕ) (hk : k ≤ c.len),
        s.traj (c.rob ⟨k, by omega⟩) (c.tEnd ⟨k, by omega⟩) ≤
          V * (c.tEnd ⟨k, by omega⟩ - c.tStart 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hsub := s.sub_le_mul (c.rob 0) (c.leg_le 0)
        rw [c.start_at_zero, sub_zero] at hsub
        have hv0 := hle_V 0
        have hnn : 0 ≤ c.tEnd 0 - c.tStart 0 := sub_nonneg.mpr (c.leg_le 0)
        change s.traj (c.rob 0) (c.tEnd 0) ≤ V * (c.tEnd 0 - c.tStart 0)
        nlinarith
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlink := c.time_link ⟨k, by omega⟩
        have hpos := c.pos_link ⟨k, by omega⟩
        have hi1 : (⟨k, by omega⟩ : Fin c.len).castSucc = ⟨k, by omega⟩ := rfl
        have hi2 : (⟨k, by omega⟩ : Fin c.len).succ = ⟨k + 1, by omega⟩ := rfl
        rw [hi1, hi2] at hlink hpos
        have hsub := s.sub_le_mul (c.rob ⟨k + 1, by omega⟩) (c.leg_le ⟨k + 1, by omega⟩)
        have hvk := hle_V ⟨k + 1, by omega⟩
        have hnn : 0 ≤ c.tEnd ⟨k + 1, by omega⟩ - c.tStart ⟨k + 1, by omega⟩ :=
          sub_nonneg.mpr (c.leg_le _)
        nlinarith
    have hlast := hind c.len le_rfl
    have hidx : (⟨c.len, by omega⟩ : Fin (c.len + 1)) = Fin.last c.len := rfl
    rw [hidx] at hlast
    change s.traj c.lastRobot c.endTime ≤ V * (c.endTime - c.tStart 0) at hlast
    rw [hcpos] at hlast
    exact hlast
  by_cases hex_pos : ∃ w : Fin n, 0 < (r w).pos ∧ V ≤ (r w).speed
  · let Spos : Finset (Fin n) := Finset.univ.filter (fun j ↦ 0 < (r j).pos)
    have hSne : Spos.Nonempty := by
      rcases hex_pos with ⟨w, hw, _⟩; exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
    obtain ⟨wStar, hwStar_mem, hwStar_eq⟩ := Finset.exists_mem_eq_sup' hSne (fun j ↦ (r j).speed)
    have hwStar_pos : 0 < (r wStar).pos := (Finset.mem_filter.mp hwStar_mem).2
    have hwStar_max : ∀ j : Fin n, 0 < (r j).pos → (r j).speed ≤ (r wStar).speed := fun j hj ↦ by
      rw [← hwStar_eq]
      exact Finset.le_sup' (fun x ↦ (r x).speed) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hV_le_wStar : V ≤ (r wStar).speed := by
      rcases hex_pos with ⟨w, hw, hVw⟩; exact le_trans hVw (hwStar_max w hw)
    obtain ⟨s', hm', hx'⟩ := reroute_fastest_deliver c hcpos hinj wStar hwStar_pos.le
      (hi.le_one wStar) (fun k ↦ le_trans (hle_V k) hV_le_wStar)
    rw [hcend] at hm' hx'
    refine ⟨s', wStar, hm', hx', Or.inr ⟨hwStar_pos, fun j hj ↦ ⟨hwStar_max j hj, fun z hz ↦ ?_⟩⟩⟩
    by_contra hlt
    have hgt : (r wStar).speed < (r z).speed := not_le.mp hlt
    obtain ⟨sz, hdz⟩ := exists_solo_delivery r z 1
    have hopt_z := optHalfBroadcast_le (solvesHalfBroadcast_iff.mpr ⟨hdz.nonneg_time, Or.inl hdz⟩)
    rw [hz, abs_zero, zero_add, abs_one] at hopt_z
    have hopt_lb : 1 / V ≤ optHalfBroadcast r := by
      rw [div_le_iff₀ hV_pos, ← hcend]
      have hnn := c.start_nonneg
      nlinarith
    have h1 : 1 / (r z).speed < 1 / (r wStar).speed :=
      one_div_lt_one_div_of_lt (r wStar).speed_pos hgt
    have h2 : 1 / (r wStar).speed ≤ 1 / V :=
      one_div_le_one_div_of_le hV_pos hV_le_wStar
    linarith
  · have hpos_lt_V : ∀ w : Fin n, 0 < (r w).pos → (r w).speed < V := fun w hw ↦ by
      by_contra hge; exact hex_pos ⟨w, hw, not_lt.mp hge⟩
    have hkmax0 : kmax = 0 := by
      by_contra hne
      have hpos : 0 < (r (c.rob kmax)).pos := hinit kmax (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
      exact lt_irrefl V (hpos_lt_V (c.rob kmax) hpos)
    set u := c.rob 0
    have hu_sp : (r u).speed = V := by
      change (r (c.rob 0)).speed = (r (c.rob kmax)).speed
      rw [hkmax0]
    have hu_le0 : (r u).pos ≤ 0 := by
      by_contra hgt; exact lt_irrefl V (hu_sp ▸ hpos_lt_V u (not_le.mp hgt))
    have hsolo_le_opt : (|(r u).pos| + 1) / (r u).speed ≤ optHalfBroadcast r := by
      rw [div_le_iff₀ (r u).speed_pos, ← hcend, hu_sp]
      have hinit_u := s.abs_sub_init_le u c.start_nonneg
      rw [c.start_at_zero, zero_sub, abs_neg, hu_sp] at hinit_u
      linarith
    have hall_le_u : ∀ j : Fin n, (r j).speed ≤ (r u).speed := by
      intro j
      by_cases hj : 0 < (r j).pos
      · exact (hu_sp ▸ hpos_lt_V j hj).le
      · by_contra hlt
        have hbeat := two_robot_beats_solo hi hu_le0 (not_lt.mp hj) (not_le.mp hlt)
        linarith
    obtain ⟨su, hdu⟩ := exists_solo_delivery r u 1
    rw [abs_one] at hdu
    have hopt_le_solo : optHalfBroadcast r ≤ (|(r u).pos| + 1) / (r u).speed :=
      optHalfBroadcast_le (solvesHalfBroadcast_iff.mpr ⟨hdu.nonneg_time, Or.inl hdu⟩)
    have heq : (|(r u).pos| + 1) / (r u).speed = optHalfBroadcast r :=
      le_antisymm hsolo_le_opt hopt_le_solo
    let sSolo := Schedule.singleActive r u (soloDeliverTraj (r u) 1)
      (soloDeliverTraj_init (r u) 1) (soloDeliverTraj_lip (r u) 1)
    have hmu : HasMessage sSolo u (optHalfBroadcast r) := by
      rw [← heq]
      have hvu := (r u).speed_pos
      have ht0 : 0 ≤ |(r u).pos| / (r u).speed := div_nonneg (abs_nonneg _) hvu.le
      have hle : |(r u).pos| / (r u).speed ≤ (|(r u).pos| + 1) / (r u).speed :=
        div_le_div_of_nonneg_right (by linarith) hvu.le
      refine .wait u hle (.source u _ ht0 ?_)
      rw [Schedule.singleActive_traj_self]; exact soloDeliverTraj_at_zero (r u) 1
    have hxu : sSolo.traj u (optHalfBroadcast r) = 1 := by
      rw [← heq, Schedule.singleActive_traj_self]
      simpa [abs_one] using soloDeliverTraj_at_dest (r u) 1
    exact ⟨sSolo, u, hmu, hxu, Or.inl ⟨hu_le0, hall_le_u⟩⟩

/-- **Lemma 3.4 (`lemma:hb_deliver`, `main.tex:634`)**: There exists an optimal Half-Broadcast
schedule achieving `optHalfBroadcast r` in which the delivering robot is either a fastest robot
in `[-1, 0]` or a fastest robot in `(0, 1]`. -/
theorem lemma_hb_deliver {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r) :
    ∃ (s : Schedule r) (i : Fin n),
      SolvesHalfBroadcast s (optHalfBroadcast r) ∧
      HasMessage s i (optHalfBroadcast r) ∧
      (s.traj i (optHalfBroadcast r) = 1 ∨ s.traj i (optHalfBroadcast r) = -1) ∧
      (((r i).pos ≤ 0 ∧ ∀ j : Fin n, (r j).pos ≤ 0 → (r j).speed ≤ (r i).speed) ∨
       (0 < (r i).pos ∧ ∀ j : Fin n, 0 < (r j).pos → (r j).speed ≤ (r i).speed)) := by
  obtain ⟨s, hs⟩ := (thm_hb_offline_correct r hn hi).2
  rcases (solvesHalfBroadcast_iff.mp hs).2 with h1 | hm1
  · obtain ⟨s', i, hm, hx, hfast⟩ := hb_deliver_right r hi h1
    refine ⟨s', i, solvesHalfBroadcast_iff.mpr
      ⟨hm.nonneg_time, Or.inl (delivered_iff.mpr ⟨i, hm, hx⟩)⟩, hm, Or.inl hx, ?_⟩
    rcases hfast with ⟨hle0, hall⟩ | ⟨hpos, hmax⟩
    · exact Or.inl ⟨hle0, fun j _ ↦ hall j⟩
    · exact Or.inr ⟨hpos, fun j hj ↦ (hmax j hj).1⟩
  · have hd1 : Delivered s.reflect 1 (optHalfBroadcast (reflectRobots r)) := by
      rw [optHalfBroadcast_reflect]; simpa using hm1.reflect
    obtain ⟨s', i, hm, hx, hfast⟩ := hb_deliver_right (reflectRobots r) hi.reflect hd1
    rw [optHalfBroadcast_reflect] at hm hx
    have hmu : HasMessage s'.unreflect i (optHalfBroadcast r) := hm.unreflect
    have hxu : s'.unreflect.traj i (optHalfBroadcast r) = -1 := by simp [hx]
    refine ⟨s'.unreflect, i, solvesHalfBroadcast_iff.mpr
      ⟨hmu.nonneg_time, Or.inr (delivered_iff.mpr ⟨i, hmu, hxu⟩)⟩, hmu, Or.inr hxu, ?_⟩
    rcases hfast with ⟨hle0, hall⟩ | ⟨hpos, hmax⟩
    · simp only [reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed] at hle0 hall
      by_cases hi0 : 0 < (r i).pos
      · exact Or.inr ⟨hi0, fun j _ ↦ hall j⟩
      · exact Or.inl ⟨not_lt.mp hi0, fun j _ ↦ hall j⟩
    · simp only [reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed] at hpos hmax
      refine Or.inl ⟨by linarith, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le hj with hlt | heq
      · exact (hmax j (by linarith)).1
      · exact (hmax i hpos).2 j (by linarith)

/-! ### Formalization Note Witness: Line 691 Filtering Typo -/

/-- Concrete 3-robot witness for the filtering typo at `main.tex:691`: `main.tex:691` writes
`{r ∈ R | v(r) ≥ v(l)}` instead of `{r ∈ R \ L | v(r) ≥ v(l)}`, which includes negative-position
robots in `L` inside the Pony Express sub-instance on `[0, 1]`. -/
theorem thm_hb_offline_line691_discrepancy :
    let r : Fin 3 → Robot :=
      ![⟨-1 / 2, 1, by norm_num⟩, ⟨-1 / 4, 2, by norm_num⟩, ⟨1, 1 / 2, by norm_num⟩]
    OnSymmInterval r ∧ DistinctPos r ∧
    (r 0).pos < 0 ∧ (r 1).pos < 0 ∧ (r 0).speed ≤ (r 1).speed ∧
    ¬ OnUnitInterval ![⟨1 / 2, 1, by norm_num⟩, r 1] := by
  intro r
  refine ⟨?_, ?_, by norm_num [r], by norm_num [r], by norm_num [r], ?_⟩
  · rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [r]
  · rw [distinctPos_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; norm_num [r] at hij)
  · intro h
    have h1 := (onUnitInterval_iff.mp h 1).1
    norm_num [r] at h1

end Papers.arxiv_2105_03545
