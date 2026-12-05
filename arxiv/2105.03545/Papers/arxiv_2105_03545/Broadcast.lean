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

public import Papers.arxiv_2105_03545.BroadcastLower

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.1 (Part 2): Online Broadcast Algorithm 4

This module formalizes the repaired Algorithm 4 (`alg:br_online`, `main.tex:784`) for the
Broadcast problem, proving both delivery soundness (`brOnlineSchedule_solves`) and face-to-face
online causality (`brOnlineAlg : OnlineBroadcastAlg`).

## Main definitions

- `brSoloTrajPos`, `brSoloTraj`: solo Broadcast trajectories on `[0, 1]` and `[-1, 1]`.
- `segInterval`, `brSideTraj`, `brSideSchedule`, `brSideRobotRevTime`, `brSideReverseTime`:
  per-side components of repaired Algorithm 4 built directly from `ponyChain`.
- `brPosTime`, `brNegTime`, `brOnlineTime`, `brOnlineSchedule`, `brOnlineAlg`: repaired
  Algorithm 4 (`alg:br_online`).

## Main results

- `brSideSchedule_solves`: single-side delivery to `+1` at `ponyTime` and to `-1` at
  `brSideReverseTime`.
- `brOnlineSchedule_solves`: soundness of repaired Algorithm 4 on `[-1, 1]`.
-/

public section

namespace Papers.arxiv_2105_03545

/-! ### Algorithm 4 (`alg:br_online`, `main.tex:784`, Repaired) -/

/-- Solo Broadcast trajectory of a robot starting in `[0, ∞)`: moves left to `0`, right to `+1`,
then left toward `-1`. -/
noncomputable def brSoloTrajPos (rb : Robot) (t : ℝ) : ℝ :=
  let t0 := max 0 (rb.pos / rb.speed)
  let t1 := t0 + 1 / rb.speed
  if t ≤ 0 then rb.pos
  else if t ≤ t0 then rb.pos - rb.speed * t
  else if t ≤ t1 then (rb.pos - rb.speed * t0) + rb.speed * (t - t0)
  else (rb.pos - rb.speed * t0) + 1 - rb.speed * (t - t1)

/-- Solo Broadcast trajectory of Algorithm 4 on `[-1, 1]`: uses `brSoloTrajPos` for `p ≥ 0` and
its reflection for `p < 0`. -/
noncomputable def brSoloTraj (rb : Robot) (t : ℝ) : ℝ :=
  if 0 ≤ rb.pos then brSoloTrajPos rb t else -brSoloTrajPos rb.reflect t

private theorem brSoloTrajPos_init (rb : Robot) : brSoloTrajPos rb 0 = rb.pos := by
  simp [brSoloTrajPos]

private theorem brSoloTrajPos_lip (rb : Robot) : LipschitzWith rb.nnSpeed (brSoloTrajPos rb) := by
  have hv := rb.speed_pos
  set t0 := max 0 (rb.pos / rb.speed)
  set t1 := t0 + 1 / rb.speed
  have ht0_nn : 0 ≤ t0 := le_max_left _ _
  have ht0_le_t1 : t0 ≤ t1 := le_add_of_nonneg_right (div_nonneg zero_le_one hv.le)
  have h3 : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ t1 then (rb.pos - rb.speed * t0) + rb.speed * (t - t0)
                   else (rb.pos - rb.speed * t0) + 1 - rb.speed * (t - t1)) := by
    apply lipschitzWith_ite_le t1
    · have hl : LipschitzWith rb.nnSpeed
          (fun t : ℝ ↦ rb.speed * t + (rb.pos - 2 * rb.speed * t0)) :=
        lipschitzWith_affine (by simp [abs_of_pos hv])
      convert hl using 1; ext t; ring
    · have hl : LipschitzWith rb.nnSpeed
          (fun t : ℝ ↦ (-rb.speed) * t + ((rb.pos - rb.speed * t0) + 1 + rb.speed * t1)) :=
        lipschitzWith_affine (by simp [abs_of_pos hv])
      convert hl using 1; ext t; ring
    · simp only [t1]; field_simp [hv.ne']; ring
  have h2 : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ t0 then rb.pos - rb.speed * t
                   else if t ≤ t1 then (rb.pos - rb.speed * t0) + rb.speed * (t - t0)
                   else (rb.pos - rb.speed * t0) + 1 - rb.speed * (t - t1)) := by
    apply lipschitzWith_ite_le t0
    · have hl : LipschitzWith rb.nnSpeed (fun t : ℝ ↦ (-rb.speed) * t + rb.pos) :=
        lipschitzWith_affine (by simp [abs_of_pos hv])
      convert hl using 1; ext t; ring
    · exact h3
    · simp [ht0_le_t1]
  apply lipschitzWith_ite_le 0 (lipschitzWith_const_real rb.pos) h2
  simp [ht0_nn]

/-- Active rightward interval `(tStart, tEnd)` of robot `i` along a `PonySegment` chain up to
reaching `+1`, or `none` if `i` is not an active carrier before `+1`. -/
noncomputable def segInterval {m : ℕ} (r : Fin m → Robot) :
    List (PonySegment m) → Fin m → Option (ℝ × ℝ)
  | [], _ => none
  | [seg], i =>
      if seg.rob = i then some (seg.tStart, seg.tStart + (1 - seg.mStart) / (r seg.rob).speed)
      else none
  | seg :: seg' :: rest, i =>
      if 1 ≤ seg'.mStart then
        if seg.rob = i then some (seg.tStart, seg.tStart + (1 - seg.mStart) / (r seg.rob).speed)
        else none
      else
        if seg.rob = i then some (seg.tStart, seg'.tStart)
        else segInterval r (seg' :: rest) i

/-- `segInterval` on a singleton chain. -/
theorem segInterval_singleton {m : ℕ} (r : Fin m → Robot) (seg : PonySegment m) (i : Fin m) :
    segInterval r [seg] i =
      if seg.rob = i then some (seg.tStart, seg.tStart + (1 - seg.mStart) / (r seg.rob).speed)
      else none := by
  rw [segInterval]

/-- `segInterval` on a chain with at least two segments. -/
theorem segInterval_cons_cons {m : ℕ} (r : Fin m → Robot) (seg seg' : PonySegment m)
    (rest : List (PonySegment m)) (i : Fin m) :
    segInterval r (seg :: seg' :: rest) i =
      if 1 ≤ seg'.mStart then
        if seg.rob = i then some (seg.tStart, seg.tStart + (1 - seg.mStart) / (r seg.rob).speed)
        else none
      else
        if seg.rob = i then some (seg.tStart, seg'.tStart)
        else segInterval r (seg' :: rest) i := by
  rw [segInterval]

/-- Trajectory of a single robot on `[0, 1]` under repaired Algorithm 4: left until `tTurn`, right
on `[tTurn, tRev]`, then left forever from `tRev`. When `tTurn = tRev = 0`, it moves left at
constant speed from `t = 0`. -/
noncomputable def brSideTraj (rb : Robot) (tTurn tRev : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then rb.pos
  else if t ≤ tTurn then rb.pos - rb.speed * t
  else if t ≤ tRev then (rb.pos - rb.speed * tTurn) + rb.speed * (t - tTurn)
  else (rb.pos - rb.speed * tTurn) + rb.speed * (tRev - tTurn) - rb.speed * (t - tRev)

private theorem brSideTraj_init (rb : Robot) (tTurn tRev : ℝ) :
    brSideTraj rb tTurn tRev 0 = rb.pos := by
  simp [brSideTraj]

private theorem brSideTraj_lip (rb : Robot) {tTurn tRev : ℝ}
    (ht0 : 0 ≤ tTurn) (ht1 : tTurn ≤ tRev) :
    LipschitzWith rb.nnSpeed (brSideTraj rb tTurn tRev) := by
  have hv := rb.speed_pos
  have h3 : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ tRev then (rb.pos - rb.speed * tTurn) + rb.speed * (t - tTurn)
                   else (rb.pos - rb.speed * tTurn) + rb.speed * (tRev - tTurn) -
                     rb.speed * (t - tRev)) := by
    apply lipschitzWith_ite_le tRev
    · have hl : LipschitzWith rb.nnSpeed
          (fun t : ℝ ↦ rb.speed * t + (rb.pos - 2 * rb.speed * tTurn)) :=
        lipschitzWith_affine (by simp [abs_of_pos hv])
      convert hl using 1; ext t; ring
    · have hl : LipschitzWith rb.nnSpeed
          (fun t : ℝ ↦ (-rb.speed) * t + (rb.pos + 2 * rb.speed * (tRev - tTurn))) :=
        lipschitzWith_affine (by simp [abs_of_pos hv])
      convert hl using 1; ext t; ring
    · ring
  have h2 : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ tTurn then rb.pos - rb.speed * t
                   else if t ≤ tRev then (rb.pos - rb.speed * tTurn) + rb.speed * (t - tTurn)
                   else (rb.pos - rb.speed * tTurn) + rb.speed * (tRev - tTurn) -
                     rb.speed * (t - tRev)) := by
    apply lipschitzWith_ite_le tTurn
    · have hl : LipschitzWith rb.nnSpeed (fun t : ℝ ↦ (-rb.speed) * t + rb.pos) :=
        lipschitzWith_affine (by simp [abs_of_pos hv])
      convert hl using 1; ext t; ring
    · exact h3
    · simp [ht1]
  apply lipschitzWith_ite_le 0 (lipschitzWith_const_real rb.pos) h2
  simp [ht0]

/-- Evaluation of `brSideTraj` on the rightward leg `[t1, t2]` when `0 ≤ t1` and
`rb.pos - rb.speed * t1 = m`. -/
private theorem brSideTraj_on_seg (rb : Robot) {t1 t2 m t : ℝ} (ht1 : 0 ≤ t1)
    (hpos : rb.pos - rb.speed * t1 = m) (htm : t ∈ Set.Icc t1 t2) :
    brSideTraj rb t1 t2 t = m + rb.speed * (t - t1) := by
  unfold brSideTraj
  by_cases ht0 : t ≤ 0
  · have hteq : t = 0 := le_antisymm ht0 (le_trans ht1 htm.1)
    have ht10 : t1 = 0 := le_antisymm (hteq ▸ htm.1) ht1
    rw [ht10] at hpos
    rw [hteq, ht10]
    simp only [le_rfl, ↓reduceIte, sub_self, mul_zero, add_zero]
    rw [mul_zero, sub_zero] at hpos; exact hpos
  · simp only [ht0, ↓reduceIte]
    by_cases hle : t ≤ t1
    · have hteq : t = t1 := le_antisymm hle htm.1
      rw [hteq]
      simp only [le_rfl, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact hpos
    · simp only [hle, htm.2, ↓reduceIte, hpos]

/-- Evaluation of `brSideTraj` at the start time `t1 ≥ 0` when `rb.pos - rb.speed * t1 = m`. -/
private theorem brSideTraj_at_turn (rb : Robot) {t1 t2 m : ℝ} (ht1 : 0 ≤ t1)
    (hpos : rb.pos - rb.speed * t1 = m) :
    brSideTraj rb t1 t2 t1 = m := by
  unfold brSideTraj
  by_cases ht0 : t1 ≤ 0
  · have ht10 : t1 = 0 := le_antisymm ht0 ht1
    rw [ht10] at hpos ⊢
    simp only [le_rfl, ↓reduceIte]
    rw [mul_zero, sub_zero] at hpos; exact hpos
  · simp only [ht0, le_rfl, ↓reduceIte, hpos]

private theorem segInterval_start_le {m : ℕ} (r : Fin m → Robot) :
    ∀ l, ChainValid r l →
      match l with
      | [] => True
      | s0 :: _ => ∀ j a b, segInterval r l j = some (a, b) → s0.tStart ≤ a := by
  intro l
  induction l with
  | nil => intro h; exact False.elim h
  | cons s0 tl0 ih0 =>
    cases tl0 with
    | nil =>
      intro _ j a b hE
      simp only [segInterval] at hE
      split_ifs at hE
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hE); exact le_rfl
    | cons s1 r1 =>
      intro ⟨_, _, _, hle0, _, _, _, _, ht0⟩ j a b hE
      simp only [segInterval] at hE
      by_cases hm1' : 1 ≤ s1.mStart
      · simp only [hm1', ↓reduceIte] at hE
        split_ifs at hE
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hE); exact le_rfl
      · simp only [hm1', ↓reduceIte] at hE
        by_cases hr0 : s0.rob = j
        · simp only [hr0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hE
          rw [← hE.1]
        · simp only [hr0, ↓reduceIte] at hE
          exact le_trans hle0 (ih0 ht0 j a b hE)

private theorem segInterval_ne_of_speed_lt {m : ℕ} (r : Fin m → Robot) (u : Fin m) :
    ∀ l, ChainValid r l →
      (∀ x ∈ l, (r u).speed < (r x.rob).speed) →
      ∀ a b, segInterval r l u ≠ some (a, b) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ h; simp [segInterval] at h
  | cons s0 tl0 ih0 =>
    cases tl0 with
    | nil =>
      intro _ hgt a b h
      have hne0 : s0.rob ≠ u := fun heq ↦ lt_irrefl _ (heq ▸ hgt s0 (List.mem_cons_self ..))
      simp [segInterval, hne0] at h
    | cons s1 r1 =>
      intro hval0 hgt a b h
      have hne0 : s0.rob ≠ u := fun heq ↦ lt_irrefl _ (heq ▸ hgt s0 (List.mem_cons_self ..))
      simp only [segInterval, hne0, ↓reduceIte] at h
      split_ifs at h
      exact ih0 hval0.2.2.2.2.2.2.2.2 (fun x hx ↦ hgt x (List.mem_cons_of_mem _ hx)) a b h

private theorem segInterval_head_some {m : ℕ} (r : Fin m → Robot)
    (seg : PonySegment m) (tl : List (PonySegment m)) :
    ∃ t2, segInterval r (seg :: tl) seg.rob = some (seg.tStart, t2) := by
  cases tl with
  | nil => exact ⟨seg.tStart + (1 - seg.mStart) / (r seg.rob).speed, by simp [segInterval]⟩
  | cons seg' rest =>
    by_cases h1 : 1 ≤ seg'.mStart
    · exact ⟨seg.tStart + (1 - seg.mStart) / (r seg.rob).speed, by simp [segInterval, h1]⟩
    · exact ⟨seg'.tStart, by simp [segInterval, h1]⟩

private theorem segInterval_bounds {m : ℕ} (r : Fin m → Robot) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ =>
        seg.mStart ≤ 1 →
        ∀ i t1 t2, segInterval r segs i = some (t1, t2) →
          0 ≤ t1 ∧ t1 ≤ t2 ∧ t2 ≤ evalDeliverTime r segs ∧
          (r i).pos - (r i).speed * t1 = evalFront r segs t1 := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro ⟨ht, _, hpos, _⟩ hm1 i t1 t2 hEq
      simp only [segInterval] at hEq
      split_ifs at hEq with hrob
      · subst hrob
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
        have h12 : seg.tStart ≤ seg.tStart + (1 - seg.mStart) / (r seg.rob).speed :=
          le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hm1) (r seg.rob).speed_pos.le)
        refine ⟨ht, h12, by rw [evalDeliverTime_singleton], ?_⟩
        rw [evalFront_singleton]; simp [hpos]
    | cons seg' rest =>
      intro ⟨ht, _, hpos, htle, hmeq, _, _, _, htail⟩ hm1 i t1 t2 hEq
      simp only [segInterval] at hEq
      by_cases hm'1 : 1 ≤ seg'.mStart
      · simp only [hm'1, ↓reduceIte] at hEq
        split_ifs at hEq with hrob
        · subst hrob
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
          have h12 : seg.tStart ≤ seg.tStart + (1 - seg.mStart) / (r seg.rob).speed :=
            le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hm1) (r seg.rob).speed_pos.le)
          refine ⟨ht, h12, by rw [evalDeliverTime_cons_cons]; simp [hm'1], ?_⟩
          rw [evalFront_cons_cons]; simp [htle, hpos]
      · simp only [hm'1, ↓reduceIte] at hEq
        by_cases hrob : seg.rob = i
        · subst hrob
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          have hdel := evalFront_at_deliverTime r (seg' :: rest) htail (not_le.mp hm'1).le
          refine ⟨ht, htle, ?_, ?_⟩
          · rw [evalDeliverTime_cons_cons]; simp only [hm'1, ↓reduceIte]; exact hdel.1
          · rw [evalFront_cons_cons]; simp [htle, hpos]
        · simp only [hrob, ↓reduceIte] at hEq
          obtain ⟨h1, h2, h3, h4⟩ := ih htail (not_le.mp hm'1).le i t1 t2 hEq
          refine ⟨h1, h2, ?_, ?_⟩
          · rw [evalDeliverTime_cons_cons]; simp only [hm'1, ↓reduceIte]; exact h3
          have hge : seg'.tStart ≤ t1 := segInterval_start_le r (seg' :: rest) htail i t1 t2 hEq
          have hnot_lt : ¬(t1 < seg.tStart) := not_lt.mpr (le_trans htle hge)
          by_cases heq : t1 ≤ seg'.tStart
          · have ht1eq : t1 = seg'.tStart := le_antisymm heq hge
            subst ht1eq
            rw [h4, evalFront_cons_cons]
            simp only [not_lt.mpr htle, le_rfl, ↓reduceIte, ← hmeq]
            exact evalFront_at_start r (seg' :: rest) htail
          · rw [evalFront_cons_cons]; simp only [hnot_lt, heq, ↓reduceIte]; exact h4

/-- Single-side repaired Algorithm 4 schedule on a nonneg sub-instance `r : Fin m → Robot`. -/
noncomputable def brSideSchedule {m : ℕ} (r : Fin m → Robot) (hm : 0 < m)
    (hpos : ∀ k, 0 ≤ (r k).pos) : Schedule r where
  traj k t :=
    match segInterval r (ponyChain r hm) k with
    | some (t1, t2) => brSideTraj (r k) t1 t2 t
    | none => brSideTraj (r k) 0 0 t
  init k := by
    cases segInterval r (ponyChain r hm) k with
    | none => exact brSideTraj_init (r k) 0 0
    | some p => exact brSideTraj_init (r k) p.1 p.2
  speed_bound k := by
    cases hEq : segInterval r (ponyChain r hm) k with
    | none => exact brSideTraj_lip (r k) le_rfl le_rfl
    | some p =>
      obtain ⟨rest, hch⟩ := ponyChain_head r hm
      have hval := ponyChain_valid r hm hpos
      rw [hch] at hval hEq
      obtain ⟨h1, h2, _, _⟩ := segInterval_bounds r _ hval (by norm_num) k p.1 p.2 hEq
      exact brSideTraj_lip (r k) h1 h2

/-- Reverse-side arrival time of robot `k` at `-1` under `brSideSchedule`. -/
noncomputable def brSideRobotRevTime {m : ℕ} (r : Fin m → Robot) (hm : 0 < m) (k : Fin m) : ℝ :=
  match segInterval r (ponyChain r hm) k with
  | some (t1, t2) => ((r k).pos + 1) / (r k).speed + 2 * (t2 - t1)
  | none => ((r k).pos + 1) / (r k).speed

/-- Earliest arrival time at `-1` by a reversing or passed robot from a nonneg sub-instance. -/
noncomputable def brSideReverseTime {m : ℕ} (r : Fin m → Robot) (hm : 0 < m) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (brSideRobotRevTime r hm)

/-- `brSideRobotRevTime` when robot `k` carries the message on `[t1, t2]`. -/
theorem brSideRobotRevTime_of_some {m : ℕ} (r : Fin m → Robot) (hm : 0 < m) (k : Fin m)
    {t1 t2 : ℝ} (h : segInterval r (ponyChain r hm) k = some (t1, t2)) :
    brSideRobotRevTime r hm k = ((r k).pos + 1) / (r k).speed + 2 * (t2 - t1) := by
  simp [brSideRobotRevTime, h]

/-- `brSideRobotRevTime` when robot `k` never turns right before `+1`. -/
theorem brSideRobotRevTime_of_none {m : ℕ} (r : Fin m → Robot) (hm : 0 < m) (k : Fin m)
    (h : segInterval r (ponyChain r hm) k = none) :
    brSideRobotRevTime r hm k = ((r k).pos + 1) / (r k).speed := by
  simp [brSideRobotRevTime, h]

/-- `brSideReverseTime` is bounded above by every robot's individual reverse time. -/
theorem brSideReverseTime_le {m : ℕ} (r : Fin m → Robot) (hm : 0 < m) (k : Fin m) :
    brSideReverseTime r hm ≤ brSideRobotRevTime r hm k :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Lower bound characterization for `brSideReverseTime`. -/
theorem le_brSideReverseTime {m : ℕ} (r : Fin m → Robot) (hm : 0 < m) {x : ℝ}
    (h : ∀ k : Fin m, x ≤ brSideRobotRevTime r hm k) : x ≤ brSideReverseTime r hm :=
  Finset.le_inf' _ _ (fun k _ ↦ h k)

private theorem brSideSchedule_chain_msg {m : ℕ} (r : Fin m → Robot) (hm : 0 < m)
    (hpos : ∀ k, 0 ≤ (r k).pos) :
    let s := brSideSchedule r hm hpos
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ =>
        seg.mStart ≤ 1 →
        (∀ i t1 t2, segInterval r segs i = some (t1, t2) →
          segInterval r (ponyChain r hm) i = some (t1, t2)) →
        HasMessage s seg.rob seg.tStart →
        (∀ t ∈ Set.Icc seg.tStart (evalDeliverTime r segs),
          ∃ i : Fin m, HasMessage s i t ∧ s.traj i t = evalFront r segs t) ∧
        Delivered s 1 (evalDeliverTime r segs) := by
  intro s segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro ⟨ht_s, _, hpos_s, _⟩ hm1 hsub hmsg0
      have hv := (r seg.rob).speed_pos
      set tEnd := seg.tStart + (1 - seg.mStart) / (r seg.rob).speed
      have h12 : seg.tStart ≤ tEnd := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hm1) hv.le)
      have hI : segInterval r (ponyChain r hm) seg.rob = some (seg.tStart, tEnd) :=
        hsub seg.rob seg.tStart tEnd (by simp [segInterval, tEnd])
      have htr : ∀ t ∈ Set.Icc seg.tStart tEnd,
          s.traj seg.rob t = seg.mStart + (r seg.rob).speed * (t - seg.tStart) := fun t htm ↦ by
        simp only [s, brSideSchedule, hI]
        exact brSideTraj_on_seg (r seg.rob) ht_s hpos_s htm
      have hdel_eq : evalDeliverTime r [seg] = tEnd := evalDeliverTime_singleton r seg
      refine ⟨fun t htm ↦ ?_, ?_⟩
      · rw [hdel_eq] at htm
        refine ⟨seg.rob, .wait seg.rob htm.1 hmsg0, ?_⟩
        rw [htr t htm, evalFront_singleton]
        simp [not_lt.mpr htm.1]
      · rw [hdel_eq]
        refine delivered_iff.mpr ⟨seg.rob, .wait seg.rob h12 hmsg0, ?_⟩
        rw [htr tEnd ⟨h12, le_rfl⟩]
        simp only [tEnd]; field_simp [hv.ne']; ring
    | cons seg' rest =>
      intro ⟨ht_s, hm0, hpos_s, htle, hmeq, hvlt, hmin, htie, htail⟩ hm1 hsub hmsg0
      have hv := (r seg.rob).speed_pos
      by_cases hm'1 : 1 ≤ seg'.mStart
      · set tEnd := seg.tStart + (1 - seg.mStart) / (r seg.rob).speed
        have h12 : seg.tStart ≤ tEnd :=
          le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hm1) hv.le)
        have hI : segInterval r (ponyChain r hm) seg.rob = some (seg.tStart, tEnd) :=
          hsub seg.rob seg.tStart tEnd (by simp [segInterval, hm'1, tEnd])
        have htr : ∀ t ∈ Set.Icc seg.tStart tEnd,
            s.traj seg.rob t = seg.mStart + (r seg.rob).speed * (t - seg.tStart) := fun t htm ↦ by
          simp only [s, brSideSchedule, hI]
          exact brSideTraj_on_seg (r seg.rob) ht_s hpos_s htm
        have htEnd_le : tEnd ≤ seg'.tStart := by
          have : 1 - seg.mStart ≤ (r seg.rob).speed * (seg'.tStart - seg.tStart) := by linarith
          have := (div_le_iff₀' hv).mpr this
          linarith
        have hdel_eq : evalDeliverTime r (seg :: seg' :: rest) = tEnd := by
          rw [evalDeliverTime_cons_cons]; simp [hm'1, tEnd]
        refine ⟨fun t htm ↦ ?_, ?_⟩
        · rw [hdel_eq] at htm
          refine ⟨seg.rob, .wait seg.rob htm.1 hmsg0, ?_⟩
          rw [htr t htm, evalFront_cons_cons]
          simp [not_lt.mpr htm.1, le_trans htm.2 htEnd_le]
        · rw [hdel_eq]
          refine delivered_iff.mpr ⟨seg.rob, .wait seg.rob h12 hmsg0, ?_⟩
          rw [htr tEnd ⟨h12, le_rfl⟩]
          simp only [tEnd]; field_simp [hv.ne']; ring
      · have hI : segInterval r (ponyChain r hm) seg.rob = some (seg.tStart, seg'.tStart) :=
          hsub seg.rob seg.tStart seg'.tStart (by simp [segInterval, hm'1])
        have htr : ∀ t ∈ Set.Icc seg.tStart seg'.tStart,
            s.traj seg.rob t = seg.mStart + (r seg.rob).speed * (t - seg.tStart) := fun t htm ↦ by
          simp only [s, brSideSchedule, hI]
          exact brSideTraj_on_seg (r seg.rob) ht_s hpos_s htm
        have hsub' : ∀ i t1 t2, segInterval r (seg' :: rest) i = some (t1, t2) →
            segInterval r (ponyChain r hm) i = some (t1, t2) := by
          intro i t1 t2 hEq
          have hne : seg.rob ≠ i := by
            intro heq; subst heq
            exact segInterval_ne_of_speed_lt r seg.rob (seg' :: rest) htail
              (chain_nodup_robs r (seg :: seg' :: rest)
                ⟨ht_s, hm0, hpos_s, htle, hmeq, hvlt, hmin, htie, htail⟩) t1 t2 hEq
          exact hsub i t1 t2 (by simp [segInterval, hm'1, hne, hEq])
        obtain ⟨t2', hI'0⟩ := segInterval_head_some r seg' rest
        have hI'eq : segInterval r (ponyChain r hm) seg'.rob = some (seg'.tStart, t2') :=
          hsub' seg'.rob seg'.tStart t2' hI'0
        have hpos_s' : (r seg'.rob).pos - (r seg'.rob).speed * seg'.tStart = seg'.mStart := by
          cases rest with
          | nil => exact htail.2.2.1
          | cons _ _ => exact htail.2.2.1
        have hmeet : s.traj seg.rob seg'.tStart = s.traj seg'.rob seg'.tStart := by
          rw [htr seg'.tStart ⟨htle, le_rfl⟩, ← hmeq]
          simp only [s, brSideSchedule, hI'eq]
          exact (brSideTraj_at_turn (r seg'.rob) (le_trans ht_s htle) hpos_s').symm
        have hmsg' : HasMessage s seg'.rob seg'.tStart :=
          .relay (.wait seg.rob htle hmsg0) hmeet
        obtain ⟨hcov', hdel'⟩ := ih htail (not_le.mp hm'1).le hsub' hmsg'
        have hdel_eq : evalDeliverTime r (seg :: seg' :: rest) =
            evalDeliverTime r (seg' :: rest) := by
          rw [evalDeliverTime_cons_cons]; simp [hm'1]
        rw [hdel_eq]
        refine ⟨fun t htm ↦ ?_, hdel'⟩
        by_cases hle' : t ≤ seg'.tStart
        · refine ⟨seg.rob, .wait seg.rob htm.1 hmsg0, ?_⟩
          rw [htr t ⟨htm.1, hle'⟩, evalFront_cons_cons]
          simp [not_lt.mpr htm.1, hle']
        · obtain ⟨i, hmi, htri⟩ := hcov' t ⟨(not_le.mp hle').le, htm.2⟩
          refine ⟨i, hmi, ?_⟩
          rw [htri, evalFront_cons_cons]
          simp [not_lt.mpr htm.1, hle']

private theorem brSideSchedule_first_msg {m : ℕ} (r : Fin m → Robot) (hm : 0 < m)
    (hpos : ∀ k, 0 ≤ (r k).pos) :
    HasMessage (brSideSchedule r hm hpos) (firstRobot r hm) (firstZeroTime r hm) := by
  obtain ⟨rest, hch⟩ := ponyChain_head r hm
  obtain ⟨t2, hI0⟩ := segInterval_head_some r ⟨firstRobot r hm, firstZeroTime r hm, 0⟩ rest
  rw [← hch] at hI0
  refine .source (firstRobot r hm) (firstZeroTime r hm) (firstZeroTime_nonneg r hm hpos) ?_
  simp only [brSideSchedule, hI0]
  have harr := firstRobot_arrival r hm
  have hv := (r (firstRobot r hm)).speed_pos
  have hpos0 :
      (r (firstRobot r hm)).pos - (r (firstRobot r hm)).speed * firstZeroTime r hm = 0 := by
    rw [← harr]; field_simp [hv.ne']; ring
  exact brSideTraj_at_turn (r (firstRobot r hm)) (firstZeroTime_nonneg r hm hpos) hpos0

/-- Soundness of `brSideSchedule`: delivers to `+1` at `ponyTime` and to `-1` at
`brSideReverseTime` (assuming `OnUnitInterval r`). -/
theorem brSideSchedule_solves {m : ℕ} (r : Fin m → Robot) (hm : 0 < m) (hi : OnUnitInterval r) :
    Delivered (brSideSchedule r hm hi.nonneg) 1 (ponyTime r hm) ∧
    Delivered (brSideSchedule r hm hi.nonneg) (-1) (brSideReverseTime r hm) := by
  obtain ⟨rest, hch⟩ := ponyChain_head r hm
  have hval := ponyChain_valid r hm hi.nonneg
  set s := brSideSchedule r hm hi.nonneg
  have h0_msg : HasMessage s (firstRobot r hm) (firstZeroTime r hm) :=
    brSideSchedule_first_msg r hm hi.nonneg
  obtain ⟨hcov, hdel1⟩ := brSideSchedule_chain_msg r hm hi.nonneg
    (⟨firstRobot r hm, firstZeroTime r hm, 0⟩ :: rest) (hch ▸ hval)
    (by norm_num) (fun _ _ _ h ↦ hch.symm ▸ h) h0_msg
  refine ⟨by rw [ponyTime_eq_evalDeliverTime, hch]; exact hdel1, ?_⟩
  obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_inf'
    (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
    (brSideRobotRevTime r hm)
  have hrev_eq : brSideReverseTime r hm = brSideRobotRevTime r hm k := hk_eq
  rw [hrev_eq]
  have hv := (r k).speed_pos
  cases hIk : segInterval r (ponyChain r hm) k with
  | some p =>
    rcases p with ⟨t1, t2⟩
    have hval' := hval; rw [hch] at hval'
    have hIk' := hIk; rw [hch] at hIk'
    obtain ⟨ht1_nn, ht12, ht2_le, hfront1⟩ :=
      segInterval_bounds r _ hval' (by norm_num) k t1 t2 hIk'
    have hrev_val : brSideRobotRevTime r hm k = ((r k).pos + 1) / (r k).speed + 2 * (t2 - t1) := by
      simp [brSideRobotRevTime, hIk]
    rw [hrev_val]
    set tArr := ((r k).pos + 1) / (r k).speed + 2 * (t2 - t1)
    have ht1_ge0 : firstZeroTime r hm ≤ t1 := by
      have hpos_k : (r k).pos - (r k).speed * t1 = ponyFront r hm t1 := by
        rw [ponyFront_eq_evalFront, hch]; exact hfront1
      by_contra hlt
      have hfz := ponyFront_eq_zero_of_lt r hm (not_le.mp hlt)
      rw [hfz] at hpos_k
      have hdiv : t1 = (r k).pos / (r k).speed := by field_simp [hv.ne']; linarith
      have := firstZeroTime_le r hm k
      linarith
    obtain ⟨i_c, hmi_c, htri_c⟩ :=
      hcov t1 ⟨ht1_ge0, le_trans ht12 ht2_le⟩
    have hmeet_k : s.traj i_c t1 = s.traj k t1 := by
      rw [htri_c]
      simp only [s, brSideSchedule, hIk]
      exact (brSideTraj_at_turn (r k) ht1_nn hfront1).symm
    have hmk_t1 : HasMessage s k t1 := .relay hmi_c hmeet_k
    have hm_nn : 0 ≤ (r k).pos - (r k).speed * t1 := by
      rw [hfront1]; exact evalFront_nonneg r _ hval' t1
    have ht1_le : t1 ≤ (r k).pos / (r k).speed := (le_div_iff₀' hv).mpr (by linarith)
    have ht2_lt_arr : t2 < tArr := by
      have : 0 < 1 / (r k).speed := div_pos zero_lt_one hv
      simp only [tArr, add_div]; linarith
    have hmk_arr : HasMessage s k tArr := .wait k (le_trans ht12 ht2_lt_arr.le) hmk_t1
    refine delivered_iff.mpr ⟨k, hmk_arr, ?_⟩
    simp only [s, brSideSchedule, hIk, brSideTraj]
    have hpos_arr : 0 < tArr := by
      have : 0 < ((r k).pos + 1) / (r k).speed := div_pos (by linarith [hi.nonneg k]) hv
      linarith
    simp only [not_le.mpr hpos_arr, not_le.mpr (lt_of_le_of_lt ht12 ht2_lt_arr),
      not_le.mpr ht2_lt_arr, ↓reduceIte, tArr]
    field_simp [hv.ne']; ring
  | none =>
    have hrev_val : brSideRobotRevTime r hm k = ((r k).pos + 1) / (r k).speed := by
      simp [brSideRobotRevTime, hIk]
    rw [hrev_val]
    set tArr := ((r k).pos + 1) / (r k).speed
    set tLim := min ((r k).pos / (r k).speed) (ponyTime r hm)
    have hLim_ge : firstZeroTime r hm ≤ tLim := by
      apply le_min (firstZeroTime_le r hm k)
      rw [ponyTime_eq_evalDeliverTime, hch]
      exact (evalFront_at_deliverTime r _ (hch ▸ hval) (by norm_num)).1
    let diff : ℝ → ℝ := fun t ↦ ((r k).pos - (r k).speed * t) - ponyFront r hm t
    have hF_cont : Continuous (ponyFront r hm) := ponyFront_continuous r hm hi.nonneg
    have hdiff_cont : ContinuousOn diff (Set.Icc (firstZeroTime r hm) tLim) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).sub hF_cont).continuousOn
    have hdiff_end : diff tLim ≤ 0 := by
      simp only [diff, tLim]
      rcases le_total ((r k).pos / (r k).speed) (ponyTime r hm) with hle | hle
      · rw [min_eq_left hle]
        have hmul : (r k).speed * ((r k).pos / (r k).speed) = (r k).pos := by field_simp [hv.ne']
        have hnn := ponyFront_nonneg r hm hi.nonneg ((r k).pos / (r k).speed)
        linarith
      · rw [min_eq_right hle, ponyFront_at_ponyTime r hm hi.nonneg]
        have hpos_t := ponyTime_pos r hm hi.nonneg
        have hk1 := hi.le_one k
        nlinarith
    have hdiff_start : 0 ≤ diff (firstZeroTime r hm) := by
      simp only [diff]
      have hF0 : ponyFront r hm (firstZeroTime r hm) = 0 := by
        rw [ponyFront_eq_evalFront, hch]
        exact evalFront_at_start r _ (hch ▸ hval)
      rw [hF0, sub_zero]
      have hmul : (r k).speed * firstZeroTime r hm ≤ (r k).pos :=
        (le_div_iff₀' hv).mp (firstZeroTime_le r hm k)
      linarith
    obtain ⟨tPass, htPass_mem, htPass_eq⟩ := intermediate_value_Icc' hLim_ge hdiff_cont
      ⟨hdiff_end, hdiff_start⟩
    have htPass_le_del : tPass ≤ evalDeliverTime r
        ({ rob := firstRobot r hm, tStart := firstZeroTime r hm, mStart := 0 } :: rest) := by
      rw [← hch, ← ponyTime_eq_evalDeliverTime]; exact le_trans htPass_mem.2 (min_le_right _ _)
    obtain ⟨i_c, hmi_c, htri_c⟩ := hcov tPass ⟨htPass_mem.1, htPass_le_del⟩
    have hmeet_k : s.traj i_c tPass = s.traj k tPass := by
      rw [htri_c]
      have hEq : (r k).pos - (r k).speed * tPass = evalFront r
          ({ rob := firstRobot r hm, tStart := firstZeroTime r hm, mStart := 0 } :: rest)
          tPass := by
        rw [← hch, ← ponyFront_eq_evalFront]; simp only [diff] at htPass_eq; linarith
      simp only [s, brSideSchedule, hIk, brSideTraj]
      by_cases ht0 : tPass ≤ 0
      · have h0 : tPass = 0 :=
          le_antisymm ht0 (le_trans (firstZeroTime_nonneg r hm hi.nonneg) htPass_mem.1)
        rw [h0] at hEq ⊢
        simp only [le_refl, ↓reduceIte, mul_zero, sub_zero] at hEq ⊢
        exact hEq.symm
      · simp [ht0, hEq]
    have hmk_pass : HasMessage s k tPass := .relay hmi_c hmeet_k
    have htPass_le_arr : tPass ≤ tArr := by
      have h1 : tPass ≤ (r k).pos / (r k).speed := le_trans htPass_mem.2 (min_le_left _ _)
      have h2 : 0 ≤ 1 / (r k).speed := div_nonneg zero_le_one hv.le
      simp only [tArr, add_div]; linarith
    refine delivered_iff.mpr ⟨k, .wait k htPass_le_arr hmk_pass, ?_⟩
    simp only [s, brSideSchedule, hIk, brSideTraj]
    have hpos_arr : 0 < tArr := div_pos (by linarith [hi.nonneg k]) hv
    simp only [not_le.mpr hpos_arr, ↓reduceIte, tArr]
    field_simp [hv.ne']; ring

/-- Delivery time to `+1` of repaired Algorithm 4. -/
noncomputable def brPosTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : ℝ :=
  if hR : 0 < (rightIdxList r).length then
    if hL : 0 < (leftIdxList r).length then
      min (ponyTime (hbRightRobots r) hR) (brSideReverseTime (hbLeftRobotsRefl r) hL)
    else
      ponyTime (hbRightRobots r) hR
  else
    brSideReverseTime (hbLeftRobotsRefl r)
      (by have := rightIdxList_length_add_leftIdxList_length r; omega)

/-- Delivery time to `-1` of repaired Algorithm 4. -/
noncomputable def brNegTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : ℝ :=
  if hR : 0 < (rightIdxList r).length then
    if hL : 0 < (leftIdxList r).length then
      min (ponyTime (hbLeftRobotsRefl r) hL) (brSideReverseTime (hbRightRobots r) hR)
    else
      brSideReverseTime (hbRightRobots r) hR
  else
    ponyTime (hbLeftRobotsRefl r)
      (by have := rightIdxList_length_add_leftIdxList_length r; omega)

/-- Broadcast delivery time of repaired Algorithm 4 (`alg:br_online`). -/
noncomputable def brOnlineTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : ℝ :=
  max (brPosTime r hn) (brNegTime r hn)

/-- `brOnlineTime` when all robots start in `[0, 1]`. -/
theorem brOnlineTime_right_only {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hR : 0 < (rightIdxList r).length) (hL : (leftIdxList r).length = 0) :
    brOnlineTime r hn =
      max (ponyTime (hbRightRobots r) hR) (brSideReverseTime (hbRightRobots r) hR) := by
  have hLnot : ¬(0 < (leftIdxList r).length) := by omega
  simp [brOnlineTime, brPosTime, brNegTime, hR, hLnot]

/-- `brOnlineTime` when all robots start in `[-1, 0)`. -/
theorem brOnlineTime_left_only {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hR : (rightIdxList r).length = 0) (hL : 0 < (leftIdxList r).length) :
    brOnlineTime r hn =
      max (ponyTime (hbLeftRobotsRefl r) hL) (brSideReverseTime (hbLeftRobotsRefl r) hL) := by
  have hRnot : ¬(0 < (rightIdxList r).length) := by omega
  simp only [brOnlineTime, brPosTime, brNegTime, hRnot, ↓reduceDIte]
  rw [max_comm]

/-- `brOnlineTime` when both `[0, 1]` and `[-1, 0)` contain at least one robot. -/
theorem brOnlineTime_both {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hR : 0 < (rightIdxList r).length) (hL : 0 < (leftIdxList r).length) :
    brOnlineTime r hn =
      max (min (ponyTime (hbRightRobots r) hR) (brSideReverseTime (hbLeftRobotsRefl r) hL))
          (min (ponyTime (hbLeftRobotsRefl r) hL) (brSideReverseTime (hbRightRobots r) hR)) := by
  simp [brOnlineTime, brPosTime, brNegTime, hR, hL]

/-- Schedule produced by repaired Algorithm 4 (`alg:br_online`): runs `brSideSchedule` on `[0, 1]`
and reflected `brSideSchedule` on `[-1, 0)`. -/
noncomputable def brOnlineSchedule {n : ℕ} (r : Fin n → Robot) (_hn : 0 < n) : Schedule r where
  traj i t :=
    @dite _ (0 ≤ (r i).pos) (Classical.propDecidable _)
      (fun h ↦
        have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr h
        (brSideSchedule (hbRightRobots r) (List.length_pos_of_mem hmem)
          (hbRightRobots_nonneg r)).traj (Classical.choose (List.mem_iff_get.mp hmem)) t)
      (fun h ↦
        have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp h);
        -((brSideSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
          (hbLeftRobotsRefl_nonneg r)).traj (Classical.choose (List.mem_iff_get.mp hmem)) t))
  init i := by
    classical
    by_cases h : 0 ≤ (r i).pos
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr h
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hinit := (brSideSchedule (hbRightRobots r) (List.length_pos_of_mem hmem)
        (hbRightRobots_nonneg r)).init (Classical.choose (List.mem_iff_get.mp hmem))
      simp only [hbRightRobots_apply] at hinit
      rw [hspec] at hinit; exact hinit
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp h)
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hinit := (brSideSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
        (hbLeftRobotsRefl_nonneg r)).init (Classical.choose (List.mem_iff_get.mp hmem))
      have hrhs : (hbLeftRobotsRefl r (Classical.choose (List.mem_iff_get.mp hmem))).pos =
          -(r i).pos := by
        simp only [hbLeftRobotsRefl_apply, Robot.reflect_pos, hspec]
      rw [hrhs] at hinit; linarith
  speed_bound i := by
    classical
    by_cases h : 0 ≤ (r i).pos
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr h
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hlip := (brSideSchedule (hbRightRobots r) (List.length_pos_of_mem hmem)
        (hbRightRobots_nonneg r)).speed_bound (Classical.choose (List.mem_iff_get.mp hmem))
      simp only [hbRightRobots_apply] at hlip
      rw [hspec] at hlip; exact hlip
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp h)
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hlip := (brSideSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
        (hbLeftRobotsRefl_nonneg r)).speed_bound (Classical.choose (List.mem_iff_get.mp hmem))
      apply lipschitzWith_of_abs_sub_le
      intro t₁ t₂
      have hdist := hlip.dist_le_mul t₁ t₂
      simp only [Real.dist_eq, hbLeftRobotsRefl_apply,
        Robot.coe_nnSpeed, Robot.reflect_speed] at hdist
      rw [hspec] at hdist
      set f := (brSideSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
        (hbLeftRobotsRefl_nonneg r)).traj (Classical.choose (List.mem_iff_get.mp hmem))
      have heq : |-f t₁ - -f t₂| = |f t₁ - f t₂| := by rw [← abs_neg]; ring_nf
      rw [heq]; exact hdist

/-- On right-side robots, `brOnlineSchedule` coincides with `brSideSchedule`. -/
theorem brOnlineSchedule_traj_right {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hR : 0 < (rightIdxList r).length) (k : Fin (rightIdxList r).length) (t : ℝ) :
    (brOnlineSchedule r hn).traj ((rightIdxList r).get k) t =
      (brSideSchedule (hbRightRobots r) hR (hbRightRobots_nonneg r)).traj k t := by
  classical
  have hmem : (rightIdxList r).get k ∈ rightIdxList r := List.get_mem ..
  have hpos : 0 ≤ (r ((rightIdxList r).get k)).pos := (mem_rightIdxList_iff r _).mp hmem
  simp only [brOnlineSchedule, hpos, ↓reduceDIte]
  have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
  have hkeq : Classical.choose (List.mem_iff_get.mp hmem) = k :=
    List.nodup_iff_injective_get.mp (rightIdxList_nodup r) hspec
  rw [hkeq]

/-- On left-side robots, `brOnlineSchedule` coincides with reflected `brSideSchedule`. -/
theorem brOnlineSchedule_traj_left {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hL : 0 < (leftIdxList r).length) (k : Fin (leftIdxList r).length) (t : ℝ) :
    (brOnlineSchedule r hn).traj ((leftIdxList r).get k) t =
      -(brSideSchedule (hbLeftRobotsRefl r) hL (hbLeftRobotsRefl_nonneg r)).traj k t := by
  classical
  have hmem : (leftIdxList r).get k ∈ leftIdxList r := List.get_mem ..
  have hneg : (r ((leftIdxList r).get k)).pos < 0 := (mem_leftIdxList_iff r _).mp hmem
  have hnot : ¬(0 ≤ (r ((leftIdxList r).get k)).pos) := not_le.mpr hneg
  simp only [brOnlineSchedule, hnot, ↓reduceDIte]
  have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
  have hkeq : Classical.choose (List.mem_iff_get.mp hmem) = k :=
    List.nodup_iff_injective_get.mp (leftIdxList_nodup r) hspec
  rw [hkeq]

private theorem embed_hasMessage_neg_br {n : ℕ} {r : Fin n → Robot} {idxs : List (Fin n)}
    {s : Schedule r} {sSub : Schedule (subRobots (reflectRobots r) idxs)}
    (hagree : ∀ (k : Fin idxs.length) (t : ℝ), s.traj (idxs.get k) t = -sSub.traj k t)
    {k : Fin idxs.length} {t : ℝ} (hm : HasMessage sSub k t) :
    HasMessage s (idxs.get k) t := by
  induction hm with
  | source k t ht h0 => exact .source (idxs.get k) t ht (by rw [hagree, h0, neg_zero])
  | wait k hle _ ih => exact .wait (idxs.get k) hle ih
  | relay _ hmeet ih => exact .relay ih (by rw [hagree, hagree, hmeet])

/-- Soundness of repaired Algorithm 4: `brOnlineSchedule` solves Broadcast at `brOnlineTime`. -/
theorem brOnlineSchedule_solves {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r) :
    SolvesBroadcast (brOnlineSchedule r hn) (brOnlineTime r hn) := by
  have hiR : OnUnitInterval (hbRightRobots r) := by
    rw [onUnitInterval_iff]; intro k
    exact ⟨hbRightRobots_nonneg r k, (onSymmInterval_iff.mp hi _).2⟩
  have hiL : OnUnitInterval (hbLeftRobotsRefl r) := by
    rw [onUnitInterval_iff]; intro k
    have h1 := (onSymmInterval_iff.mp hi ((leftIdxList r).get k)).1
    exact ⟨hbLeftRobotsRefl_nonneg r k, by
      simp only [hbLeftRobotsRefl_apply, Robot.reflect_pos]
      linarith⟩
  have hR_del : ∀ hR : 0 < (rightIdxList r).length,
      Delivered (brOnlineSchedule r hn) 1 (ponyTime (hbRightRobots r) hR) ∧
      Delivered (brOnlineSchedule r hn) (-1) (brSideReverseTime (hbRightRobots r) hR) := by
    intro hR
    obtain ⟨hd1, hdm1⟩ := brSideSchedule_solves (hbRightRobots r) hR hiR
    constructor
    · rcases delivered_iff.mp hd1 with ⟨k, hm, hx⟩
      exact delivered_iff.mpr ⟨(rightIdxList r).get k,
        embed_hasMessage_pos (brOnlineSchedule_traj_right r hn hR) hm,
        by rw [brOnlineSchedule_traj_right r hn hR]; exact hx⟩
    · rcases delivered_iff.mp hdm1 with ⟨k, hm, hx⟩
      exact delivered_iff.mpr ⟨(rightIdxList r).get k,
        embed_hasMessage_pos (brOnlineSchedule_traj_right r hn hR) hm,
        by rw [brOnlineSchedule_traj_right r hn hR]; exact hx⟩
  have hL_del : ∀ hL : 0 < (leftIdxList r).length,
      Delivered (brOnlineSchedule r hn) (-1) (ponyTime (hbLeftRobotsRefl r) hL) ∧
      Delivered (brOnlineSchedule r hn) 1 (brSideReverseTime (hbLeftRobotsRefl r) hL) := by
    intro hL
    obtain ⟨hd1, hdm1⟩ := brSideSchedule_solves (hbLeftRobotsRefl r) hL hiL
    constructor
    · rcases delivered_iff.mp hd1 with ⟨k, hm, hx⟩
      exact delivered_iff.mpr ⟨(leftIdxList r).get k,
        embed_hasMessage_neg_br (brOnlineSchedule_traj_left r hn hL) hm,
        by rw [brOnlineSchedule_traj_left r hn hL, hx]⟩
    · rcases delivered_iff.mp hdm1 with ⟨k, hm, hx⟩
      exact delivered_iff.mpr ⟨(leftIdxList r).get k,
        embed_hasMessage_neg_br (brOnlineSchedule_traj_left r hn hL) hm,
        by rw [brOnlineSchedule_traj_left r hn hL, hx, neg_neg]⟩
  have hdPos : Delivered (brOnlineSchedule r hn) 1 (brPosTime r hn) := by
    unfold brPosTime
    by_cases hR : 0 < (rightIdxList r).length
    · simp only [hR, ↓reduceDIte]
      by_cases hL : 0 < (leftIdxList r).length
      · simp only [hL, ↓reduceDIte]
        rcases le_total (ponyTime (hbRightRobots r) hR)
            (brSideReverseTime (hbLeftRobotsRefl r) hL) with hle | hle
        · rw [min_eq_left hle]; exact (hR_del hR).1
        · rw [min_eq_right hle]; exact (hL_del hL).2
      · simp only [hL, ↓reduceDIte]; exact (hR_del hR).1
    · simp only [hR, ↓reduceDIte]
      exact (hL_del (by have := rightIdxList_length_add_leftIdxList_length r; omega)).2
  have hdNeg : Delivered (brOnlineSchedule r hn) (-1) (brNegTime r hn) := by
    unfold brNegTime
    by_cases hR : 0 < (rightIdxList r).length
    · simp only [hR, ↓reduceDIte]
      by_cases hL : 0 < (leftIdxList r).length
      · simp only [hL, ↓reduceDIte]
        rcases le_total (ponyTime (hbLeftRobotsRefl r) hL)
            (brSideReverseTime (hbRightRobots r) hR) with hle | hle
        · rw [min_eq_left hle]; exact (hL_del hL).1
        · rw [min_eq_right hle]; exact (hR_del hR).2
      · simp only [hL, ↓reduceDIte]; exact (hR_del hR).2
    · simp only [hR, ↓reduceDIte]
      exact (hL_del (by have := rightIdxList_length_add_leftIdxList_length r; omega)).1
  exact solvesBroadcast_iff.mpr ⟨le_trans hdPos.nonneg_time (le_max_left _ _),
    ⟨brPosTime r hn, le_max_left _ _, hdPos⟩,
    ⟨brNegTime r hn, le_max_right _ _, hdNeg⟩⟩

private theorem brSideSchedule_causal {m : ℕ} (r : Fin m → Robot) (hm : 0 < m)
    (hi : OnUnitInterval r) (k : Fin m) (T : ℝ) (_hT : 0 ≤ T)
    (hno : ∀ j ≠ k, ∀ τ ∈ Set.Ico (0 : ℝ) T,
      (brSideSchedule r hm hi.nonneg).traj j τ ≠ brSoloTrajPos (r k) τ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (brSideSchedule r hm hi.nonneg).traj k t = brSoloTrajPos (r k) t := by
  obtain ⟨rest, hch⟩ := ponyChain_head r hm
  have hval := ponyChain_valid r hm hi.nonneg
  set s := brSideSchedule r hm hi.nonneg
  have hv := (r k).speed_pos
  have hk_nn : 0 ≤ (r k).pos := hi.nonneg k
  have ht0_eq : max 0 ((r k).pos / (r k).speed) = (r k).pos / (r k).speed :=
    max_eq_right (div_nonneg hk_nn hv.le)
  have hsolo_le : ∀ t ∈ Set.Icc (0 : ℝ) ((r k).pos / (r k).speed),
      brSoloTrajPos (r k) t = (r k).pos - (r k).speed * t := by
    intro t ht
    simp only [brSoloTrajPos, ht0_eq]
    by_cases h0 : t ≤ 0
    · have : t = 0 := le_antisymm h0 ht.1; simp [this]
    · simp [h0, ht.2]
  have hT_le_of_meet : ∀ j ≠ k, ∀ tMeet : ℝ, 0 ≤ tMeet →
      s.traj j tMeet = brSoloTrajPos (r k) tMeet → T ≤ tMeet := by
    intro j hjk tMeet hnn heq
    by_contra hlt
    exact hno j hjk tMeet ⟨hnn, not_le.mp hlt⟩ heq
  cases hIk : segInterval r (ponyChain r hm) k with
  | none =>
    have hpass_ex : ∃ (j : Fin m) (tPass : ℝ), j ≠ k ∧ 0 ≤ tPass ∧
        tPass ≤ (r k).pos / (r k).speed ∧ s.traj j tPass = (r k).pos - (r k).speed * tPass := by
      set tLim := min ((r k).pos / (r k).speed) (ponyTime r hm)
      have hLim_ge : firstZeroTime r hm ≤ tLim := by
        apply le_min (firstZeroTime_le r hm k)
        rw [ponyTime_eq_evalDeliverTime, hch]
        exact (evalFront_at_deliverTime r _ (hch ▸ hval) (by norm_num)).1
      have hcov_ne : ∀ t ∈ Set.Icc (firstZeroTime r hm) (ponyTime r hm),
          ∃ j : Fin m, j ≠ k ∧ s.traj j t = ponyFront r hm t := by
        have hwalk : ∀ segs, ChainValid r segs →
            match segs with
            | [] => True
            | seg :: _ =>
              seg.mStart ≤ 1 →
              (∀ i t1 t2, segInterval r segs i = some (t1, t2) →
                segInterval r (ponyChain r hm) i = some (t1, t2)) →
              ∀ t ∈ Set.Icc seg.tStart (evalDeliverTime r segs),
                ∃ j : Fin m, j ≠ k ∧ s.traj j t = evalFront r segs t := by
          intro segs
          induction segs with
          | nil => intro h; exact False.elim h
          | cons seg tl ih =>
            cases tl with
            | nil =>
              intro ⟨ht_s, _, hpos_s, _⟩ _ hsub t htm
              rw [evalDeliverTime_singleton] at htm
              set tE := seg.tStart + (1 - seg.mStart) / (r seg.rob).speed
              have hI : segInterval r (ponyChain r hm) seg.rob = some (seg.tStart, tE) :=
                hsub seg.rob seg.tStart tE (by simp [segInterval, tE])
              have hne : seg.rob ≠ k := fun heq ↦ by rw [heq, hIk] at hI; simp at hI
              refine ⟨seg.rob, hne, ?_⟩
              simp only [s, brSideSchedule, hI]
              rw [brSideTraj_on_seg (r seg.rob) ht_s hpos_s htm, evalFront_singleton]
              simp [not_lt.mpr htm.1]
            | cons seg' rest' =>
              intro ⟨ht_s, hm0, hpos_s, htle, hmeq, hvlt, hmin, htie, htail⟩ _ hsub t htm
              by_cases hm'1 : 1 ≤ seg'.mStart
              · rw [evalDeliverTime_cons_cons] at htm; simp only [hm'1, ↓reduceIte] at htm
                set tE := seg.tStart + (1 - seg.mStart) / (r seg.rob).speed
                have hI : segInterval r (ponyChain r hm) seg.rob = some (seg.tStart, tE) :=
                  hsub seg.rob seg.tStart tE (by simp [segInterval, hm'1, tE])
                have hne : seg.rob ≠ k := fun heq ↦ by rw [heq, hIk] at hI; simp at hI
                have htE_le : tE ≤ seg'.tStart := by
                  have : 1 - seg.mStart ≤ (r seg.rob).speed * (seg'.tStart - seg.tStart) := by
                    linarith
                  have := (div_le_iff₀' (r seg.rob).speed_pos).mpr this
                  linarith
                refine ⟨seg.rob, hne, ?_⟩
                simp only [s, brSideSchedule, hI]
                rw [brSideTraj_on_seg (r seg.rob) ht_s hpos_s htm, evalFront_cons_cons]
                simp [not_lt.mpr htm.1, le_trans htm.2 htE_le]
              · rw [evalDeliverTime_cons_cons] at htm; simp only [hm'1, ↓reduceIte] at htm
                by_cases hle' : t ≤ seg'.tStart
                · have hI : segInterval r (ponyChain r hm) seg.rob =
                      some (seg.tStart, seg'.tStart) :=
                    hsub seg.rob seg.tStart seg'.tStart (by simp [segInterval, hm'1])
                  have hne : seg.rob ≠ k := fun heq ↦ by rw [heq, hIk] at hI; simp at hI
                  refine ⟨seg.rob, hne, ?_⟩
                  simp only [s, brSideSchedule, hI]
                  rw [brSideTraj_on_seg (r seg.rob) ht_s hpos_s ⟨htm.1, hle'⟩, evalFront_cons_cons]
                  simp [not_lt.mpr htm.1, hle']
                · have hsub' : ∀ i t1 t2, segInterval r (seg' :: rest') i = some (t1, t2) →
                      segInterval r (ponyChain r hm) i = some (t1, t2) := by
                    intro i t1 t2 hEq
                    have hne : seg.rob ≠ i := by
                      intro heq; subst heq
                      exact segInterval_ne_of_speed_lt r seg.rob (seg' :: rest') htail
                        (chain_nodup_robs r (seg :: seg' :: rest')
                          ⟨ht_s, hm0, hpos_s, htle, hmeq, hvlt, hmin, htie, htail⟩) t1 t2 hEq
                    exact hsub i t1 t2 (by simp [segInterval, hm'1, hne, hEq])
                  obtain ⟨j, hjk, hjtr⟩ := ih htail (not_le.mp hm'1).le hsub' t
                    ⟨(not_le.mp hle').le, htm.2⟩
                  refine ⟨j, hjk, ?_⟩
                  rw [hjtr, evalFront_cons_cons]; simp [not_lt.mpr htm.1, hle']
        intro t ht
        rw [ponyFront_eq_evalFront, hch]
        exact hwalk (⟨firstRobot r hm, firstZeroTime r hm, 0⟩ :: rest) (hch ▸ hval)
          (by norm_num) (fun _ _ _ h ↦ hch.symm ▸ h) t
          ⟨ht.1, by rw [← hch, ← ponyTime_eq_evalDeliverTime]; exact ht.2⟩
      have hF_cont : Continuous (ponyFront r hm) := ponyFront_continuous r hm hi.nonneg
      let diff : ℝ → ℝ := fun t ↦ ((r k).pos - (r k).speed * t) - ponyFront r hm t
      have hdiff_end : diff tLim ≤ 0 := by
        simp only [diff, tLim]
        rcases le_total ((r k).pos / (r k).speed) (ponyTime r hm) with hle | hle
        · rw [min_eq_left hle]
          have hmul : (r k).speed * ((r k).pos / (r k).speed) = (r k).pos := by field_simp [hv.ne']
          linarith [ponyFront_nonneg r hm hi.nonneg ((r k).pos / (r k).speed)]
        · rw [min_eq_right hle, ponyFront_at_ponyTime r hm hi.nonneg]
          nlinarith [ponyTime_pos r hm hi.nonneg, hi.le_one k]
      have hdiff_start : 0 ≤ diff (firstZeroTime r hm) := by
        simp only [diff]
        have hF0 : ponyFront r hm (firstZeroTime r hm) = 0 := by
          rw [ponyFront_eq_evalFront, hch]
          exact evalFront_at_start r _ (hch ▸ hval)
        rw [hF0, sub_zero]
        linarith [(le_div_iff₀' hv).mp (firstZeroTime_le r hm k)]
      obtain ⟨tPass, htPass_mem, htPass_eq⟩ := intermediate_value_Icc' hLim_ge
        ((continuous_const.sub (continuous_const.mul continuous_id)).sub hF_cont).continuousOn
        ⟨hdiff_end, hdiff_start⟩
      obtain ⟨j, hjk, hjtr⟩ := hcov_ne tPass
        ⟨htPass_mem.1, le_trans htPass_mem.2 (min_le_right _ _)⟩
      refine ⟨j, tPass, hjk, le_trans (firstZeroTime_nonneg r hm hi.nonneg) htPass_mem.1,
        le_trans htPass_mem.2 (min_le_left _ _), ?_⟩
      rw [hjtr]
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at htPass_eq
      linarith
    obtain ⟨j, tPass, hjk, htPass_nn, htPass_le, hmeet⟩ := hpass_ex
    have hT_le : T ≤ tPass :=
      hT_le_of_meet j hjk tPass htPass_nn
        (by rw [hsolo_le tPass ⟨htPass_nn, htPass_le⟩]; exact hmeet)
    intro t ht
    rw [hsolo_le t ⟨ht.1, le_trans ht.2 (le_trans hT_le htPass_le)⟩]
    simp only [s, brSideSchedule, hIk, brSideTraj]
    by_cases h0 : t ≤ 0
    · have : t = 0 := le_antisymm h0 ht.1; simp [this]
    · simp [h0]
  | some p =>
    rcases p with ⟨t1, t2⟩
    have hcase :
        (∃ j ≠ k, 0 ≤ t1 ∧ t1 ≤ (r k).pos / (r k).speed ∧
          s.traj j t1 = (r k).pos - (r k).speed * t1) ∨
        (t1 = (r k).pos / (r k).speed ∧
          (t2 = ((r k).pos + 1) / (r k).speed ∨
            ∃ j ≠ k, t1 ≤ t2 ∧ t2 ≤ ((r k).pos + 1) / (r k).speed ∧
              s.traj j t2 = (r k).speed * (t2 - t1))) := by
      have hwalk : ∀ segs, ChainValid r segs →
          match segs with
          | [] => True
          | seg :: _ =>
            seg.mStart ≤ 1 →
            (∀ i a b, segInterval r segs i = some (a, b) →
              segInterval r (ponyChain r hm) i = some (a, b)) →
            (seg.mStart = 0 ∨ ∃ j, j ≠ seg.rob ∧
              (∀ x ∈ segs, (r j).speed < (r x.rob).speed) ∧
              s.traj j seg.tStart = seg.mStart) →
            segInterval r segs k = some (t1, t2) →
            (∃ j ≠ k, 0 ≤ t1 ∧ t1 ≤ (r k).pos / (r k).speed ∧
              s.traj j t1 = (r k).pos - (r k).speed * t1) ∨
            (t1 = (r k).pos / (r k).speed ∧
              (t2 = ((r k).pos + 1) / (r k).speed ∨
                ∃ j ≠ k, t1 ≤ t2 ∧ t2 ≤ ((r k).pos + 1) / (r k).speed ∧
                  s.traj j t2 = (r k).speed * (t2 - t1))) := by
        intro segs
        induction segs with
        | nil => intro h; exact False.elim h
        | cons seg tl ih =>
          cases tl with
          | nil =>
            intro ⟨ht_s, hm0, hpos_s, _⟩ _ _ hpred hEq
            simp only [segInterval] at hEq
            split_ifs at hEq with hrob
            · subst hrob
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
              rcases hpred with hm0' | ⟨j, hjk, _, hjtr⟩
              · right
                have ht1_eq : seg.tStart = (r seg.rob).pos / (r seg.rob).speed := by
                  rw [hm0'] at hpos_s; field_simp [hv.ne']; linarith
                refine ⟨ht1_eq, Or.inl ?_⟩
                rw [ht1_eq, hm0']; field_simp [hv.ne']; ring
              · left
                refine ⟨j, hjk, ht_s, (le_div_iff₀' hv).mpr (by linarith), hjtr.trans hpos_s.symm⟩
          | cons seg' rest' =>
            intro ⟨ht_s, hm0, hpos_s, htle, hmeq, hvlt, hmin, htie, htail⟩ _ hsub hpred hEq
            by_cases hm'1 : 1 ≤ seg'.mStart
            · simp only [segInterval, hm'1, ↓reduceIte] at hEq
              split_ifs at hEq with hrob
              · subst hrob
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
                rcases hpred with hm0' | ⟨j, hjk, _, hjtr⟩
                · right
                  have ht1_eq : seg.tStart = (r seg.rob).pos / (r seg.rob).speed := by
                    rw [hm0'] at hpos_s; field_simp [hv.ne']; linarith
                  refine ⟨ht1_eq, Or.inl ?_⟩
                  rw [ht1_eq, hm0']; field_simp [hv.ne']; ring
                · left
                  refine ⟨j, hjk, ht_s, (le_div_iff₀' hv).mpr (by linarith), hjtr.trans hpos_s.symm⟩
            · simp only [segInterval, hm'1, ↓reduceIte] at hEq
              have hsub' : ∀ i a b, segInterval r (seg' :: rest') i = some (a, b) →
                  segInterval r (ponyChain r hm) i = some (a, b) := by
                intro i a b hE
                have hne : seg.rob ≠ i := by
                  intro heq; subst heq
                  exact segInterval_ne_of_speed_lt r seg.rob (seg' :: rest') htail
                    (chain_nodup_robs r (seg :: seg' :: rest')
                      ⟨ht_s, hm0, hpos_s, htle, hmeq, hvlt, hmin, htie, htail⟩) a b hE
                exact hsub i a b (by simp [segInterval, hm'1, hne, hE])
              by_cases hrob : seg.rob = k
              · subst hrob
                simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEq
                rcases hEq with ⟨rfl, rfl⟩
                rcases hpred with hm0' | ⟨j, hjk, _, hjtr⟩
                · right
                  have ht1_eq : seg.tStart = (r seg.rob).pos / (r seg.rob).speed := by
                    rw [hm0'] at hpos_s; field_simp [hv.ne']; linarith
                  refine ⟨ht1_eq, Or.inr ⟨seg'.rob, fun h ↦ lt_irrefl _ (h ▸ hvlt), htle, ?_, ?_⟩⟩
                  · have hlt1' : seg'.mStart < 1 := not_le.mp hm'1
                    rw [hmeq, hm0', zero_add] at hlt1'
                    have : seg'.tStart - seg.tStart ≤ 1 / (r seg.rob).speed :=
                      (le_div_iff₀' hv).mpr hlt1'.le
                    rw [add_div]; linarith [ht1_eq]
                  · obtain ⟨t2', hI'0⟩ := segInterval_head_some r seg' rest'
                    have hI'eq := hsub' seg'.rob seg'.tStart t2' hI'0
                    have hpos_s' : (r seg'.rob).pos - (r seg'.rob).speed * seg'.tStart =
                        seg'.mStart := by
                      cases rest' with
                      | nil => exact htail.2.2.1
                      | cons _ _ => exact htail.2.2.1
                    simp only [s, brSideSchedule, hI'eq]
                    rw [brSideTraj_at_turn (r seg'.rob) (le_trans ht_s htle) hpos_s']
                    linarith
                · left
                  refine ⟨j, hjk, ht_s, (le_div_iff₀' hv).mpr (by linarith), hjtr.trans hpos_s.symm⟩
              · simp only [hrob, ↓reduceIte] at hEq
                have hI : segInterval r (ponyChain r hm) seg.rob =
                    some (seg.tStart, seg'.tStart) :=
                  hsub seg.rob seg.tStart seg'.tStart (by simp [segInterval, hm'1])
                have hseg_tr : s.traj seg.rob seg'.tStart = seg'.mStart := by
                  simp only [s, brSideSchedule, hI]
                  rw [brSideTraj_on_seg (r seg.rob) ht_s hpos_s ⟨htle, le_rfl⟩, hmeq]
                exact ih htail (not_le.mp hm'1).le hsub'
                  (Or.inr ⟨seg.rob, fun h ↦ lt_irrefl _ (h ▸ hvlt),
                    chain_nodup_robs r (seg :: seg' :: rest')
                      ⟨ht_s, hm0, hpos_s, htle, hmeq, hvlt, hmin, htie, htail⟩,
                    hseg_tr⟩) hEq
      exact hwalk (⟨firstRobot r hm, firstZeroTime r hm, 0⟩ :: rest) (hch ▸ hval)
        (by norm_num) (fun _ _ _ h ↦ hch.symm ▸ h) (Or.inl rfl) (hch ▸ hIk)
    rcases hcase with ⟨j, hjk, ht1_nn, ht1_le, hmeet⟩ | ⟨ht1_eq, hfin⟩
    · have hT_le : T ≤ t1 :=
        hT_le_of_meet j hjk t1 ht1_nn (by rw [hsolo_le t1 ⟨ht1_nn, ht1_le⟩]; exact hmeet)
      intro t ht
      rw [hsolo_le t ⟨ht.1, le_trans ht.2 (le_trans hT_le ht1_le)⟩]
      simp only [s, brSideSchedule, hIk, brSideTraj]
      by_cases h0 : t ≤ 0
      · have : t = 0 := le_antisymm h0 ht.1; simp [this]
      · simp [h0, le_trans ht.2 hT_le]
    · rcases hfin with ht2_eq | ⟨j, hjk, ht12, ht2_le, hmeet⟩
      · intro t _
        simp only [s, brSideSchedule, hIk, brSideTraj, brSoloTrajPos, ht0_eq, ht1_eq, ht2_eq]
        have hmul : (r k).speed * ((r k).pos / (r k).speed) = (r k).pos := by field_simp [hv.ne']
        have hsum : (r k).pos / (r k).speed + 1 / (r k).speed =
            ((r k).pos + 1) / (r k).speed := by ring
        rw [hsum, hmul, sub_self, zero_add, zero_add]
        split_ifs
        · rfl
        · rfl
        · ring
        · field_simp [hv.ne']; ring
      · have hsolo2 : brSoloTrajPos (r k) t2 = (r k).speed * (t2 - t1) := by
          simp only [brSoloTrajPos, ht0_eq, ht1_eq]
          have hsum : (r k).pos / (r k).speed + 1 / (r k).speed =
              ((r k).pos + 1) / (r k).speed := by ring
          have hmul : (r k).speed * ((r k).pos / (r k).speed) = (r k).pos := by field_simp [hv.ne']
          rw [hsum]
          by_cases h0 : t2 ≤ 0
          · have ht2_0 : t2 = 0 :=
              le_antisymm h0 (le_trans (by rw [ht1_eq]; exact div_nonneg hk_nn hv.le) ht12)
            have ht1_0 : t1 = 0 :=
              le_antisymm (ht2_0 ▸ ht12) (by rw [ht1_eq]; exact div_nonneg hk_nn hv.le)
            have hpk0 : (r k).pos = 0 := by
              rw [ht1_0] at ht1_eq; exact (div_eq_zero_iff.mp ht1_eq.symm).resolve_right hv.ne'
            simp [ht2_0, hpk0]
          · simp only [h0, ↓reduceIte]
            by_cases hle : t2 ≤ (r k).pos / (r k).speed
            · have heq : t2 = (r k).pos / (r k).speed := le_antisymm hle (ht1_eq ▸ ht12)
              simp [heq, hmul]
            · simp [hle, ht2_le, hmul]
        have hT_le : T ≤ t2 :=
          hT_le_of_meet j hjk t2 (le_trans (by rw [ht1_eq]; exact div_nonneg hk_nn hv.le) ht12)
            (hmeet.trans hsolo2.symm)
        intro t ht
        have ht_le2 : t ≤ t2 := le_trans ht.2 hT_le
        simp only [s, brSideSchedule, hIk, brSideTraj, brSoloTrajPos, ht0_eq, ht1_eq]
        have hsum : (r k).pos / (r k).speed + 1 / (r k).speed =
            ((r k).pos + 1) / (r k).speed := by ring
        rw [hsum]
        by_cases h0 : t ≤ 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          by_cases hle : t ≤ (r k).pos / (r k).speed
          · simp [hle]
          · simp [hle, ht_le2, le_trans ht_le2 ht2_le]

/-- Repaired Algorithm 4 (`alg:br_online`) packaged as a causal `OnlineBroadcastAlg`. -/
noncomputable def brOnlineAlg : OnlineBroadcastAlg where
  run r hn _ _ := brOnlineSchedule r hn
  time r hn _ _ := brOnlineTime r hn
  solo := brSoloTraj
  solo_init rb := by
    unfold brSoloTraj
    split_ifs
    · exact brSoloTrajPos_init rb
    · rw [brSoloTrajPos_init rb.reflect, Robot.reflect_pos, neg_neg]
  solo_lip rb := by
    unfold brSoloTraj
    split_ifs
    · exact brSoloTrajPos_lip rb
    · apply lipschitzWith_of_abs_sub_le
      intro t₁ t₂
      have h := (brSoloTrajPos_lip rb.reflect).dist_le_mul t₁ t₂
      simp only [Real.dist_eq, Robot.coe_nnSpeed, Robot.reflect_speed] at h
      have heq : |-brSoloTrajPos rb.reflect t₁ - -brSoloTrajPos rb.reflect t₂| =
          |brSoloTrajPos rb.reflect t₁ - brSoloTrajPos rb.reflect t₂| := by rw [← abs_neg]; ring_nf
      rw [heq]; exact h
  solves r hn hi _ := brOnlineSchedule_solves r hn hi
  causal r hn hi _ i T hT hno t ht := by
    unfold brSoloTraj at hno ⊢
    by_cases hpos : 0 ≤ (r i).pos
    · simp only [hpos, ↓reduceIte] at hno ⊢
      have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr hpos
      have hR : 0 < (rightIdxList r).length := List.length_pos_of_mem hmem
      obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp hmem
      have hiR : OnUnitInterval (hbRightRobots r) := by
        rw [onUnitInterval_iff]; intro j
        exact ⟨hbRightRobots_nonneg r j, (onSymmInterval_iff.mp hi _).2⟩
      have hnoR : ∀ j ≠ k, ∀ τ ∈ Set.Ico (0 : ℝ) T,
          (brSideSchedule (hbRightRobots r) hR (hbRightRobots_nonneg r)).traj j τ ≠
            brSoloTrajPos (hbRightRobots r k) τ := by
        intro j hjk τ hτ
        have hne : (rightIdxList r).get j ≠ i := by
          rw [← hkeq]; intro heq
          exact hjk (List.nodup_iff_injective_get.mp (rightIdxList_nodup r) heq)
        have htr := brOnlineSchedule_traj_right r hn hR j τ
        have hrob : hbRightRobots r k = r i := by simp only [hbRightRobots_apply, hkeq]
        rw [hrob, ← htr]
        exact hno ((rightIdxList r).get j) hne τ hτ
      have hc := brSideSchedule_causal (hbRightRobots r) hR hiR k T hT hnoR t ht
      have htr := brOnlineSchedule_traj_right r hn hR k t
      have hrob : hbRightRobots r k = r i := by simp only [hbRightRobots_apply, hkeq]
      rw [← hrob, ← hkeq, htr]
      exact hc
    · simp only [hpos, ↓reduceIte] at hno ⊢
      have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp hpos)
      have hL : 0 < (leftIdxList r).length := List.length_pos_of_mem hmem
      obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp hmem
      have hiL : OnUnitInterval (hbLeftRobotsRefl r) := by
        rw [onUnitInterval_iff]; intro j
        have h1 := (onSymmInterval_iff.mp hi ((leftIdxList r).get j)).1
        exact ⟨hbLeftRobotsRefl_nonneg r j, by
          simp only [hbLeftRobotsRefl_apply, Robot.reflect_pos]
          linarith⟩
      have hnoL : ∀ j ≠ k, ∀ τ ∈ Set.Ico (0 : ℝ) T,
          (brSideSchedule (hbLeftRobotsRefl r) hL (hbLeftRobotsRefl_nonneg r)).traj j τ ≠
            brSoloTrajPos (hbLeftRobotsRefl r k) τ := by
        intro j hjk τ hτ heq
        have hne : (leftIdxList r).get j ≠ i := by
          rw [← hkeq]; intro heq'
          exact hjk (List.nodup_iff_injective_get.mp (leftIdxList_nodup r) heq')
        have htr := brOnlineSchedule_traj_left r hn hL j τ
        have hrob : hbLeftRobotsRefl r k = (r i).reflect := by
          simp only [hbLeftRobotsRefl_apply, hkeq]
        rw [hrob] at heq
        apply hno ((leftIdxList r).get j) hne τ hτ
        rw [htr, heq]
      have hc := brSideSchedule_causal (hbLeftRobotsRefl r) hL hiL k T hT hnoL t ht
      have htr := brOnlineSchedule_traj_left r hn hL k t
      have hrob : hbLeftRobotsRefl r k = (r i).reflect := by
        simp only [hbLeftRobotsRefl_apply, hkeq]
      rw [← hrob, ← hkeq, htr]
      exact congrArg Neg.neg hc

end Papers.arxiv_2105_03545
