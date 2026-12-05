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

public import Papers.arxiv_2105_03545.PonyExpress
public import Papers.arxiv_2105_03545.TourneyTree
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Order.WithBot
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 2.2: The Pony Express Offline Algorithm

This module formalizes Section 2.2 of *The Pony Express Communication Problem*
(`arXiv:2105.03545`, `main.tex:300-406`): Algorithm 2
(`alg:pony_offline`) and Theorem 2.2 (`thm:pony_offline`), proving that the event-driven
priority-queue algorithm computes the exact optimal delivery time `optPonyExpress r` in
`O(n log n)` operations in `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

- `ponyOfflineAlg`: Algorithm 2 (with the line-381 `r.right.left` update correction and
  sentinel initialization) implemented via `Cslib.Algorithms.Lean.TimeM.mergeSort` and
  `TourneyTree`.
- `ponyOfflineLine381Literal`: literal formula from `main.tex:381` for the discrepancy witness.

## Main results

- `thm_pony_offline_correct`: `(ponyOfflineAlg r).ret = optPonyExpress r`.
- `thm_pony_offline_time`: `(ponyOfflineAlg r).time ≤ 10 * (n + 2) * (Nat.clog 2 (n + 2) + 1)`.
- `thm_pony_offline`: combined correctness and `O(n log n)` runtime bound (`thm:pony_offline`).
- `alg_pony_offline_line381_discrepancy`: concrete 2-robot counterexample showing literal line 381
  of `main.tex` outputs `5 / 6` instead of the optimal `1 / 2`.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-! ### Algorithm 2 (`alg:pony_offline`): Event-Driven Priority Queue Simulation -/

/-- Node position for the `n + 2` nodes (`0 = src`, `1..n = sorted robots`, `n + 1 = dst`). -/
private def nodePos {n : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n) (u : Fin (n + 2)) : ℝ :=
  if h0 : u.val = 0 then 0
  else if hn : u.val ≤ n then (r (ord ⟨u.val - 1, by omega⟩)).pos
  else 1

/-- Node speed for the `n + 2` nodes (`src` and `dst` have speed `0`). -/
private def nodeSpeed {n : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n) (u : Fin (n + 2)) : ℝ :=
  if h0 : u.val = 0 then 0
  else if hn : u.val ≤ n then (r (ord ⟨u.val - 1, by omega⟩)).speed
  else 0

private theorem nodeSpeed_nonneg {n : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n)
    (u : Fin (n + 2)) : 0 ≤ nodeSpeed r ord u := by
  unfold nodeSpeed
  split_ifs
  · exact le_rfl
  · exact (r _).speed_pos.le
  · exact le_rfl

/-- Meeting time of a right-moving front `(mF, tF, vF)` with a left-moving node `w` (or `⊤` if
both have speed `0`). This matches line 381 of `main.tex` with `r.right.left` substituted for the
front robot. -/
noncomputable def meetFrontKey (mF tF vF pW vW : ℝ) : WithTop ℝ :=
  if 0 < vF + vW then ((pW - mF + vF * tF) / (vF + vW) : ℝ) else ⊤

/-- Meeting time of two left-moving nodes `l` and `w` (line 349 / 395 of `main.tex`): `w` overtakes
`l` iff `vW > vL`. -/
noncomputable def meetSameDirKey (pL vL pW vW : ℝ) : WithTop ℝ :=
  if vL < vW then ((pW - pL) / (vW - vL) : ℝ) else ⊤

/-- Mutable state of Algorithm 2's main priority-queue loop. -/
structure PonyOfflineState (n d : ℕ) where
  /-- Left active neighbor pointer. -/
  leftOf : Fin (n + 2) → Option (Fin (n + 2))
  /-- Right active neighbor pointer. -/
  rightOf : Fin (n + 2) → Option (Fin (n + 2))
  /-- Current leftmost active node carrying the message front. -/
  front : Fin (n + 2)
  /-- Time at which `front` acquired the message front. -/
  frontMeet : ℝ
  /-- Position at which `front` acquired the message front. -/
  frontPos : ℝ
  /-- Tournament-tree priority queue indexed by `Fin (n + 2)`. -/
  pq : TourneyTree d

/-- Execute one step of Algorithm 2's `while` loop (`main.tex:365-401`), performing at most
3 `TourneyTree` operations (`popMinM` + at most `remove` + `update`). -/
noncomputable def ponyOfflineStep {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n)
    (st : PonyOfflineState n d) : TimeM ℕ (Sum ℝ (PonyOfflineState n d)) :=
  st.pq.popMinM >>= fun ((uNat, tKey), pq1) ↦
  TimeM.tick 1 >>= fun _ ↦
  if hu : uNat < n + 2 then
    let u : Fin (n + 2) := ⟨uNat, hu⟩
    let tPop : ℝ := tKey.untopD 0
    if u.val = n + 1 then
      pure (Sum.inl tPop)
    else
      match st.leftOf u with
      | none => pure (Sum.inl tPop)
      | some l =>
        if l = st.front then
          let vF := nodeSpeed r ord st.front
          let vU := nodeSpeed r ord u
          let mU := st.frontPos + vF * (tPop - st.frontMeet)
          match st.rightOf u with
          | none => pure (Sum.inl tPop)
          | some w =>
            if vF < vU then
              let kW := meetFrontKey mU tPop vU (nodePos r ord w) (nodeSpeed r ord w)
              pq1.updateM w.val kW >>= fun pq2 ↦
              pure (Sum.inr {
                leftOf := Function.update st.leftOf w (some u)
                rightOf := Function.update st.rightOf u (some w)
                front := u, frontMeet := tPop, frontPos := mU, pq := pq2 })
            else
              let kW := meetFrontKey st.frontPos st.frontMeet vF
                (nodePos r ord w) (nodeSpeed r ord w)
              pq1.updateM w.val kW >>= fun pq2 ↦
              pure (Sum.inr {
                leftOf := Function.update st.leftOf w (some st.front)
                rightOf := Function.update st.rightOf st.front (some w)
                front := st.front, frontMeet := st.frontMeet, frontPos := st.frontPos, pq := pq2 })
        else
          pq1.updateM l.val ⊤ >>= fun pq2 ↦
          match st.leftOf l with
          | none => pure (Sum.inl tPop)
          | some ll =>
            let kU :=
              if ll = st.front then
                meetFrontKey st.frontPos st.frontMeet (nodeSpeed r ord st.front)
                  (nodePos r ord u) (nodeSpeed r ord u)
              else
                meetSameDirKey (nodePos r ord ll) (nodeSpeed r ord ll)
                  (nodePos r ord u) (nodeSpeed r ord u)
            pq2.updateM u.val kU >>= fun pq3 ↦
            pure (Sum.inr {
              leftOf := Function.update st.leftOf u (some ll)
              rightOf := Function.update st.rightOf ll (some u)
              front := st.front, frontMeet := st.frontMeet, frontPos := st.frontPos, pq := pq3 })
  else
    pure (Sum.inl 0)

/-- Run the `while` loop of Algorithm 2 for at most `fuel` iterations. -/
noncomputable def ponyOfflineLoop {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n) :
    ℕ → PonyOfflineState n d → TimeM ℕ ℝ
  | 0, _ => pure 0
  | fuel + 1, st =>
      ponyOfflineStep r ord st >>= fun res ↦
      match res with
      | Sum.inl ans => pure ans
      | Sum.inr st' => ponyOfflineLoop r ord fuel st'

/-- Sort robot indices by increasing initial position via `Cslib` `TimeM.mergeSort`. -/
noncomputable def sortRobotsByPosM {n : ℕ} (r : Fin n → Robot) :
    TimeM ℕ (List (ℝ ×ₗ Fin n)) :=
  TimeM.mergeSort ((List.finRange n).map (fun i ↦ toLex ((r i).pos, i)))

/-- Convert the sorted list of length `n` into a permutation function `Fin n → Fin n`. -/
noncomputable def sortedListToOrd {n : ℕ} (l : List (ℝ ×ₗ Fin n)) (hl : l.length = n) :
    Fin n → Fin n :=
  fun k ↦ (ofLex (l.get (k.cast hl.symm))).2

/-- Algorithm 2 (`alg:pony_offline`, `main.tex:340-405`): sort robots by position in `O(n log n)`,
initialize the doubly-linked active list and tournament-tree priority queue in `O(n)`, and process
at most `n + 1` events in `O(n log n)` total operations. -/
noncomputable def ponyOfflineAlg {n : ℕ} (r : Fin n → Robot) : TimeM ℕ ℝ :=
  sortRobotsByPosM r >>= fun sorted ↦
  let d := Nat.clog 2 (n + 2)
  if hl : sorted.length = n then
    let ord := sortedListToOrd sorted hl
    let initKeys : ℕ → WithTop ℝ := fun idx ↦
      if h : idx < n + 2 then
        if h0 : idx = 0 then ⊤
        else if hn : idx ≤ n then
          if h1 : idx = 1 then
            meetFrontKey 0 0 0 (nodePos r ord ⟨idx, h⟩) (nodeSpeed r ord ⟨idx, h⟩)
          else
            meetSameDirKey (nodePos r ord ⟨idx - 1, by omega⟩) (nodeSpeed r ord ⟨idx - 1, by omega⟩)
              (nodePos r ord ⟨idx, h⟩) (nodeSpeed r ord ⟨idx, h⟩)
        else ⊤
      else ⊤
    TourneyTree.initM d 0 initKeys >>= fun pq0 ↦
    let st0 : PonyOfflineState n d := {
      leftOf := fun u ↦ if h : u.val = 0 then none else some ⟨u.val - 1, by omega⟩
      rightOf := fun u ↦ if h : u.val + 1 < n + 2 then some ⟨u.val + 1, h⟩ else none
      front := ⟨0, by omega⟩
      frontMeet := 0
      frontPos := 0
      pq := pq0
    }
    ponyOfflineLoop r ord (n + 1) st0
  else
    pure 0

/-! ### Step-Count Complexity Bound (`O(n log n)`) -/

private theorem ponyOfflineStep_time_le {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n)
    (st : PonyOfflineState n d) :
    (ponyOfflineStep r ord st).time ≤ 3 * d + 5 := by
  unfold ponyOfflineStep
  simp only [TimeM.time_bind, TimeM.time_tick, TourneyTree.popMinM_time]
  by_cases hu : st.pq.popMinM.ret.1.1 < n + 2
  · simp only [hu, ↓reduceDIte]
    by_cases hdst : st.pq.popMinM.ret.1.1 = n + 1
    · simp only [hdst, ↓reduceIte, TimeM.time_pure]; omega
    · simp only [hdst, ↓reduceIte]
      cases st.leftOf ⟨st.pq.popMinM.ret.1.1, hu⟩ with
      | none => simp only [TimeM.time_pure]; omega
      | some l =>
        by_cases hlf : l = st.front
        · simp only [hlf, ↓reduceIte]
          cases st.rightOf ⟨st.pq.popMinM.ret.1.1, hu⟩ with
          | none => simp only [TimeM.time_pure]; omega
          | some w =>
            by_cases hv : nodeSpeed r ord st.front <
                nodeSpeed r ord ⟨st.pq.popMinM.ret.1.1, hu⟩
            · simp only [hv, ↓reduceIte, TimeM.time_bind, TimeM.time_pure,
                TourneyTree.updateM_time]; omega
            · simp only [hv, ↓reduceIte, TimeM.time_bind, TimeM.time_pure,
                TourneyTree.updateM_time]; omega
        · simp only [hlf, ↓reduceIte, TimeM.time_bind, TourneyTree.updateM_time]
          cases st.leftOf l with
          | none => simp only [TimeM.time_pure]; omega
          | some ll =>
            simp only [TimeM.time_bind, TimeM.time_pure, TourneyTree.updateM_time]; omega
  · simp only [hu, ↓reduceDIte, TimeM.time_pure]; omega

private theorem ponyOfflineLoop_time_le {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n) :
    ∀ (fuel : ℕ) (st : PonyOfflineState n d),
      (ponyOfflineLoop r ord fuel st).time ≤ fuel * (3 * d + 5) := by
  intro fuel
  induction fuel with
  | zero => intro st; simp [ponyOfflineLoop]
  | succ fuel ih =>
    intro st
    simp only [ponyOfflineLoop, TimeM.time_bind]
    have hstep := ponyOfflineStep_time_le r ord st
    cases hret : (ponyOfflineStep r ord st).ret with
    | inl ans =>
      simp only [TimeM.time_pure, add_zero]
      have h1 : (fuel + 1) * (3 * d + 5) = fuel * (3 * d + 5) + (3 * d + 5) := by ring
      omega
    | inr st' =>
      dsimp only
      have hrec := ih st'
      have h1 : (fuel + 1) * (3 * d + 5) = fuel * (3 * d + 5) + (3 * d + 5) := by ring
      omega

private theorem pow_clog_le_two_mul (m : ℕ) (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) hgt
    have hprev : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- Time complexity of Algorithm 2: `O(n log n)` elementary operations and comparisons. -/
theorem thm_pony_offline_time {n : ℕ} (r : Fin n → Robot) :
    (ponyOfflineAlg r).time ≤ 10 * (n + 2) * (Nat.clog 2 (n + 2) + 1) := by
  unfold ponyOfflineAlg
  simp only [TimeM.time_bind]
  have hsort : (sortRobotsByPosM r).time ≤ n * Nat.clog 2 n := by
    simpa [sortRobotsByPosM] using
      TimeM.mergeSort_time ((List.finRange n).map (fun i ↦ toLex ((r i).pos, i)))
  have hclog_le : Nat.clog 2 n ≤ Nat.clog 2 (n + 2) := Nat.clog_monotone 2 (by omega)
  split_ifs with hl
  · simp only [TimeM.time_bind, TourneyTree.initM_time]
    set d := Nat.clog 2 (n + 2)
    have hpow : 2 ^ d ≤ 2 * (n + 2) := pow_clog_le_two_mul (n + 2) (by omega)
    have hinit : 2 ^ (d + 1) - 1 ≤ 4 * (n + 2) := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hloop := ponyOfflineLoop_time_le (d := d) r
      (sortedListToOrd (sortRobotsByPosM r).ret hl) (n + 1)
    have hs1 : (sortRobotsByPosM r).time ≤ (n + 2) * (d + 1) := by
      calc (sortRobotsByPosM r).time ≤ n * Nat.clog 2 n := hsort
        _ ≤ (n + 2) * d := Nat.mul_le_mul (by omega) hclog_le
        _ ≤ (n + 2) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
    have hmul : (n + 1) * (3 * d + 5) ≤ 5 * (n + 2) * (d + 1) := by
      calc (n + 1) * (3 * d + 5) ≤ (n + 2) * (5 * d + 5) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 5 * (n + 2) * (d + 1) := by ring
    have hinit' : 2 ^ (d + 1) - 1 ≤ 4 * (n + 2) * (d + 1) := by
      have : 1 ≤ d + 1 := by omega
      calc 2 ^ (d + 1) - 1 ≤ 4 * (n + 2) := hinit
        _ = 4 * (n + 2) * 1 := by ring
        _ ≤ 4 * (n + 2) * (d + 1) := Nat.mul_le_mul_left _ this
    calc (sortRobotsByPosM r).time + (2 ^ (d + 1) - 1 +
            (ponyOfflineLoop r (sortedListToOrd (sortRobotsByPosM r).ret hl) (n + 1) _).time)
        ≤ (n + 2) * (d + 1) + (4 * (n + 2) * (d + 1) + 5 * (n + 2) * (d + 1)) :=
          Nat.add_le_add hs1 (Nat.add_le_add hinit' (le_trans (hloop _) hmul))
      _ = 10 * (n + 2) * (d + 1) := by ring
  · simp only [TimeM.time_pure, add_zero]
    calc (sortRobotsByPosM r).time ≤ n * Nat.clog 2 n := hsort
      _ ≤ (n + 2) * (Nat.clog 2 (n + 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 10 * (n + 2) * (Nat.clog 2 (n + 2) + 1) := by
        have := Nat.mul_le_mul_right ((n + 2) * (Nat.clog 2 (n + 2) + 1)) (show 1 ≤ 10 by omega)
        linarith

/-! ### Exact Optimality Proof for Algorithm 2 -/

/-- Trajectory of an active node `u` at time `t`: `front` moves rightward from `(frontPos,
frontMeet)`, all other robot nodes move leftward from initial positions, and `dst` stays at `1`. -/
private def nodeTraj {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n)
    (st : PonyOfflineState n d) (u : Fin (n + 2)) (t : ℝ) : ℝ :=
  if u = st.front then
    st.frontPos + nodeSpeed r ord st.front * (t - st.frontMeet)
  else
    nodePos r ord u - nodeSpeed r ord u * t

/-- Expected priority queue key for node `b` given its left neighbor `a`. -/
private noncomputable def pairKey {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n)
    (st : PonyOfflineState n d) (a b : Fin (n + 2)) : WithTop ℝ :=
  if a = st.front then
    meetFrontKey st.frontPos st.frontMeet (nodeSpeed r ord st.front)
      (nodePos r ord b) (nodeSpeed r ord b)
  else
    meetSameDirKey (nodePos r ord a) (nodeSpeed r ord a)
      (nodePos r ord b) (nodeSpeed r ord b)

private theorem nodeTraj_order_of_le_pairKey {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n)
    (st : PonyOfflineState n d) {a b : Fin (n + 2)} {tCur t : ℝ}
    (hb_ne : b ≠ st.front) (hle_t : tCur ≤ t)
    (hord_cur : nodeTraj r ord st a tCur ≤ nodeTraj r ord st b tCur)
    (hkey : (t : WithTop ℝ) ≤ pairKey r ord st a b) :
    nodeTraj r ord st a t ≤ nodeTraj r ord st b t := by
  unfold nodeTraj pairKey at *
  simp only [hb_ne, ↓reduceIte] at hord_cur ⊢
  by_cases ha : a = st.front
  · simp only [ha, ↓reduceIte] at hord_cur hkey ⊢
    unfold meetFrontKey at hkey
    by_cases hv : 0 < nodeSpeed r ord st.front + nodeSpeed r ord b
    · simp only [hv, ↓reduceIte, WithTop.coe_le_coe] at hkey
      rw [le_div_iff₀ hv] at hkey
      linarith
    · have h1 := nodeSpeed_nonneg r ord st.front
      have h2 := nodeSpeed_nonneg r ord b
      have h10 : nodeSpeed r ord st.front = 0 := by linarith
      have h20 : nodeSpeed r ord b = 0 := by linarith
      rw [h10, h20] at hord_cur ⊢
      linarith
  · simp only [ha, ↓reduceIte] at hord_cur hkey ⊢
    unfold meetSameDirKey at hkey
    by_cases hv : nodeSpeed r ord a < nodeSpeed r ord b
    · simp only [hv, ↓reduceIte, WithTop.coe_le_coe] at hkey
      have hpos : 0 < nodeSpeed r ord b - nodeSpeed r ord a := sub_pos.mpr hv
      rw [le_div_iff₀ hpos] at hkey
      linarith
    · have hle_v : nodeSpeed r ord b ≤ nodeSpeed r ord a := not_lt.mp hv
      nlinarith

private theorem nodeTraj_eq_at_pairKey {n d : ℕ} (r : Fin n → Robot) (ord : Fin n → Fin n)
    (st : PonyOfflineState n d) {a b : Fin (n + 2)} {t : ℝ}
    (hb_ne : b ≠ st.front) (hkey : pairKey r ord st a b = (t : WithTop ℝ)) :
    nodeTraj r ord st a t = nodeTraj r ord st b t := by
  unfold nodeTraj pairKey at *
  simp only [hb_ne, ↓reduceIte]
  by_cases ha : a = st.front
  · simp only [ha, ↓reduceIte] at hkey ⊢
    unfold meetFrontKey at hkey
    split_ifs at hkey with hv
    · have ht : (nodePos r ord b - st.frontPos + nodeSpeed r ord st.front * st.frontMeet) /
          (nodeSpeed r ord st.front + nodeSpeed r ord b) = t := WithTop.coe_inj.mp hkey
      rw [← ht]; field_simp [hv.ne']; ring
    · exact False.elim (WithTop.top_ne_coe hkey)
  · simp only [ha, ↓reduceIte] at hkey ⊢
    unfold meetSameDirKey at hkey
    split_ifs at hkey with hv
    · have ht : (nodePos r ord b - nodePos r ord a) /
          (nodeSpeed r ord b - nodeSpeed r ord a) = t := WithTop.coe_inj.mp hkey
      have hpos : nodeSpeed r ord b - nodeSpeed r ord a ≠ 0 := (sub_pos.mpr hv).ne'
      rw [← ht]; field_simp [hpos]; ring
    · exact False.elim (WithTop.top_ne_coe hkey)

/-- Linked-list invariant relating an explicit active list `act` to `leftOf` / `rightOf`. -/
private def ChainLinked {n d : ℕ} (st : PonyOfflineState n d) (act : List (Fin (n + 2))) : Prop :=
  act.Nodup ∧
  (∀ k : ℕ, (hk : k + 1 < act.length) →
    st.rightOf (act.get ⟨k, by omega⟩) = some (act.get ⟨k + 1, hk⟩) ∧
    st.leftOf (act.get ⟨k + 1, hk⟩) = some (act.get ⟨k, by omega⟩))

/-- Full loop invariant for Algorithm 2 relating the priority-queue state to `ponyFront r hn`. -/
private structure LoopInv {n d : ℕ} (r : Fin n → Robot) (hn : 0 < n) (ord : Fin n → Fin n)
    (st : PonyOfflineState n d) (act : List (Fin (n + 2))) (tCur : ℝ) : Prop where
  d_eq : d = Nat.clog 2 (n + 2)
  ord_bij : Function.Bijective ord
  tCur_nn : 0 ≤ tCur
  frontMeet_nn : 0 ≤ st.frontMeet
  frontMeet_le : st.frontMeet ≤ tCur
  frontPos_nn : 0 ≤ st.frontPos
  front_not_dst : st.front.val ≠ n + 1
  front_pos_eq : st.front.val = 0 → st.frontMeet = 0 ∧ st.frontPos = 0
  front_on_front : ponyFront r hn tCur = nodeTraj r ord st st.front tCur
  front_le_one : nodeTraj r ord st st.front tCur ≤ 1
  front_met_pony : st.front.val ≠ 0 →
    ∃ k : Fin n, st.front.val = k.val + 1 ∧
      (r (ord k)).pos - (r (ord k)).speed * tCur ≤ ponyFront r hn tCur
  act_len : 2 ≤ act.length
  act_head : act.get ⟨0, by omega⟩ = st.front
  act_last : act.get ⟨act.length - 1, by omega⟩ = ⟨n + 1, by omega⟩
  act_linked : ChainLinked st act
  act_no_src_tail : ∀ k : ℕ, (hk : k < act.length) → 0 < k → (act.get ⟨k, hk⟩).val ≠ 0
  act_order : ∀ k : ℕ, (hk : k + 1 < act.length) →
    nodeTraj r ord st (act.get ⟨k, by omega⟩) tCur ≤ nodeTraj r ord st (act.get ⟨k + 1, hk⟩) tCur
  pq_valid : TourneyTree.Valid 0 (fun idx ↦
    if h : idx < n + 2 then
      let u : Fin (n + 2) := ⟨idx, h⟩
      if u ∈ act ∧ u ≠ st.front then
        match st.leftOf u with
        | some a => pairKey r ord st a u
        | none => ⊤
      else ⊤
    else ⊤) st.pq
  dominated : ∀ j : Fin n,
    (∃ u ∈ act, u ≠ st.front ∧ u.val ≠ n + 1 ∧
      (r j).speed ≤ nodeSpeed r ord u ∧
      nodeTraj r ord st u tCur ≤ (r j).pos - (r j).speed * tCur) ∨
    (r j).speed ≤ nodeSpeed r ord st.front

/-- Erase an element at index `idx` from `act` while preserving the linked-list invariant. -/
private theorem mem_eraseIdx_iff_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {i : ℕ} (hi : i < l.length) (x : α) :
    x ∈ l.eraseIdx i ↔ x ∈ l ∧ x ≠ l.get ⟨i, hi⟩ := by
  constructor
  · intro hx
    have hmem : x ∈ l := List.mem_of_mem_eraseIdx hx
    refine ⟨hmem, fun heq ↦ ?_⟩
    subst heq
    have h1 := (List.nodup_iff_injective_get.mp hnd)
    rw [List.mem_iff_get] at hx
    have hlen := List.length_eraseIdx_of_lt hi
    rcases hx with ⟨⟨j, hj⟩, hjeq⟩
    simp only [List.get_eq_getElem, List.getElem_eraseIdx] at hjeq
    split_ifs at hjeq with hlt
    · have : (⟨j, by omega⟩ : Fin l.length) = ⟨i, hi⟩ := h1 (by simpa using hjeq)
      simp only [Fin.mk.injEq] at this; omega
    · have : (⟨j + 1, by omega⟩ : Fin l.length) = ⟨i, hi⟩ := h1 (by simpa using hjeq)
      simp only [Fin.mk.injEq] at this; omega
  · rintro ⟨hmem, hne⟩
    rw [List.mem_iff_get] at hmem
    rcases hmem with ⟨⟨j, hj⟩, rfl⟩
    have hji : j ≠ i := fun h ↦ hne (by congr 1; exact Fin.ext h)
    rw [List.mem_iff_get]
    by_cases hlt : j < i
    · refine ⟨⟨j, by rw [List.length_eraseIdx_of_lt hi]; omega⟩, ?_⟩
      simp [List.get_eq_getElem, List.getElem_eraseIdx, hlt]
    · refine ⟨⟨j - 1, by rw [List.length_eraseIdx_of_lt hi]; omega⟩, ?_⟩
      have hge : ¬(j - 1 < i) := by omega
      have hadd : j - 1 + 1 = j := by omega
      simp [List.get_eq_getElem, List.getElem_eraseIdx, hge, hadd]

/-- Core step lemma: from any valid `LoopInv` state with `act.length - 1 ≤ fuel`, the event loop
returns the exact `ponyTime r hn`. -/
private theorem ponyOfflineLoop_correct {n d : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) (ord : Fin n → Fin n) :
    ∀ (fuel : ℕ) (st : PonyOfflineState n d) (act : List (Fin (n + 2))) (tCur : ℝ),
      LoopInv r hn ord st act tCur →
      act.length - 1 ≤ fuel →
      (ponyOfflineLoop r ord fuel st).ret = ponyTime r hn := by
  intro fuel
  induction fuel with
  | zero =>
    intro st act tCur hinv hfuel
    have := hinv.act_len
    omega
  | succ fuel ih =>
    intro st act tCur hinv hfuel
    -- Unpack `popMinM` from the tournament tree!
    set keyFn : ℕ → WithTop ℝ := fun idx ↦
      if h : idx < n + 2 then
        let u : Fin (n + 2) := ⟨idx, h⟩
        if u ∈ act ∧ u ≠ st.front then
          match st.leftOf u with
          | some a => pairKey r ord st a u
          | none => ⊤
        else ⊤
      else ⊤
    have hpq_key : TourneyTree.Valid 0 keyFn st.pq := hinv.pq_valid
    have hmin_spec := TourneyTree.minEntry_spec hpq_key
    set uNat := st.pq.minEntry.1
    set tKey := st.pq.minEntry.2
    have hact_len := hinv.act_len
    have hne_get : ∀ {a b : ℕ} (ha : a < act.length) (hb : b < act.length),
        a ≠ b → act.get ⟨a, ha⟩ ≠ act.get ⟨b, hb⟩ := fun ha hb hab h ↦
      hab (congrArg Fin.val (List.nodup_iff_injective_get.mp hinv.act_linked.1 h))
    have htKey_ne_top : tKey ≠ ⊤ := by
      have h1_lt : 1 < act.length := by omega
      set u1 := act.get ⟨1, h1_lt⟩
      have hu1_mem : u1 ∈ act := List.get_mem ..
      have hu1_ne : u1 ≠ st.front := by
        rw [← hinv.act_head]; exact hne_get h1_lt (by omega) (by omega)
      have hleft1 : st.leftOf u1 = some st.front := by
        have h := (hinv.act_linked.2 0 h1_lt).2
        simpa only [hinv.act_head] using h
      have hpow_ge : n + 2 ≤ 2 ^ d := by
        rw [hinv.d_eq]; exact Nat.le_pow_clog (by omega) _
      have hle_u1 : tKey ≤ keyFn u1.val :=
        hmin_spec.2.2.2 u1.val (Nat.zero_le _) (by simpa using lt_of_lt_of_le u1.isLt hpow_ge)
      have hkey_u1 : keyFn u1.val = pairKey r ord st st.front u1 := by
        simp [keyFn, u1.isLt, hu1_mem, hu1_ne, hleft1]
      rw [hkey_u1] at hle_u1
      have hpair_ne : pairKey r ord st st.front u1 ≠ ⊤ := by
        unfold pairKey
        simp only [↓reduceIte, meetFrontKey]
        have hsum_pos : 0 < nodeSpeed r ord st.front + nodeSpeed r ord u1 := by
          by_cases hf0 : st.front.val = 0
          · have hu1_not_dst : u1.val ≠ n + 1 := by
              intro hdst
              rcases hinv.dominated ⟨0, hn⟩ with ⟨w, hw_mem, hw_nef, hw_ned, _, _⟩ | hsp
              · rw [List.mem_iff_get] at hw_mem
                rcases hw_mem with ⟨⟨kw, hkw⟩, rfl⟩
                have hkw0 : kw ≠ 0 := fun h ↦ hw_nef (by
                  have := hinv.act_head; subst h; exact this)
                have hkw_last : kw ≠ act.length - 1 := fun h ↦ hw_ned (by
                  have := hinv.act_last; subst h; exact congrArg Fin.val this)
                have hu1_eq_last : act.get ⟨1, h1_lt⟩ = act.get ⟨act.length - 1, by omega⟩ := by
                  rw [hinv.act_last]; exact Fin.ext hdst
                have h1_eq := List.nodup_iff_injective_get.mp hinv.act_linked.1 hu1_eq_last
                simp only [Fin.mk.injEq] at h1_eq
                omega
              · have hvf : nodeSpeed r ord st.front = 0 := by simp [nodeSpeed, hf0]
                linarith [(r ⟨0, hn⟩).speed_pos]
            have hu1_ne0 : u1.val ≠ 0 := hinv.act_no_src_tail 1 h1_lt (by omega)
            have hu1_len : u1.val ≤ n := by have := u1.isLt; omega
            have hv1 : 0 < nodeSpeed r ord u1 := by
              simp only [nodeSpeed, hu1_ne0, hu1_len, ↓reduceDIte]
              exact (r _).speed_pos
            linarith [nodeSpeed_nonneg r ord st.front]
          · have hf_len : st.front.val ≤ n := by
              have := st.front.isLt; have := hinv.front_not_dst; omega
            have hvf : 0 < nodeSpeed r ord st.front := by
              simp only [nodeSpeed, hf0, hf_len, ↓reduceDIte]
              exact (r _).speed_pos
            linarith [nodeSpeed_nonneg r ord u1]
        simp [hsum_pos]
      intro htop
      rw [htop] at hle_u1
      exact hpair_ne (top_le_iff.mp hle_u1)
    -- Extract the concrete `tPop : ℝ` such that `tKey = ↑tPop`!
    obtain ⟨tPop, htPop_eq⟩ : ∃ tPop : ℝ, tKey = (tPop : WithTop ℝ) :=
      WithTop.ne_top_iff_exists.mp htKey_ne_top |> fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩
    have hu_lt : uNat < n + 2 := by
      by_contra hge
      have htop : keyFn uNat = ⊤ := by simp [keyFn, hge]
      rw [← hmin_spec.2.2.1] at htop
      exact htKey_ne_top htop
    set u : Fin (n + 2) := ⟨uNat, hu_lt⟩
    have hu_in_act : u ∈ act ∧ u ≠ st.front := by
      by_contra hnot
      have htop : keyFn uNat = ⊤ := by
        simp only [keyFn, hu_lt, ↓reduceDIte]
        exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))
      rw [← hmin_spec.2.2.1] at htop
      exact htKey_ne_top htop
    -- Find index `ku` of `u` in `act`, with `1 ≤ ku < act.length`.
    obtain ⟨⟨ku, hku_lt⟩, hku_eq⟩ := List.mem_iff_get.mp hu_in_act.1
    have hku_pos : 0 < ku := by
      by_contra h0
      have hku0 : ku = 0 := by omega
      subst hku0
      exact hu_in_act.2 (hku_eq.symm.trans hinv.act_head)
    set l : Fin (n + 2) := act.get ⟨ku - 1, by omega⟩
    have hleft_u : st.leftOf u = some l := by
      have h := (hinv.act_linked.2 (ku - 1) (by omega)).2
      have hidx : ku - 1 + 1 = ku := by omega
      simpa only [hidx, hku_eq] using h
    have hpair_u : pairKey r ord st l u = (tPop : WithTop ℝ) := by
      have h1 : keyFn uNat = (tPop : WithTop ℝ) := hmin_spec.2.2.1.symm.trans htPop_eq
      have h2 : keyFn uNat = pairKey r ord st l u := by
        simp only [keyFn, hu_lt, ↓reduceDIte]
        have hite : (if u ∈ act ∧ u ≠ st.front then
            match st.leftOf u with | some a => pairKey r ord st a u | none => ⊤ else ⊤) =
            match st.leftOf u with | some a => pairKey r ord st a u | none => ⊤ :=
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu_in_act))
        rw [show (⟨uNat, hu_lt⟩ : Fin (n + 2)) = u from rfl, hite, hleft_u]
      exact h2.symm.trans h1
    -- Show `tCur ≤ tPop`!
    have htCur_le_tPop : tCur ≤ tPop := by
      have hord_lu : nodeTraj r ord st l tCur ≤ nodeTraj r ord st u tCur := by
        have h := hinv.act_order (ku - 1) (by omega)
        have hidx : ku - 1 + 1 = ku := by omega
        simpa only [hidx, hku_eq] using h
      unfold pairKey at hpair_u
      unfold nodeTraj at hord_lu
      simp only [hu_in_act.2, ↓reduceIte] at hord_lu
      by_cases hl_f : l = st.front
      · simp only [hl_f, ↓reduceIte, meetFrontKey] at hpair_u hord_lu
        split_ifs at hpair_u with hv
        · have ht := WithTop.coe_inj.mp hpair_u
          rw [← ht, le_div_iff₀ hv]
          linarith
        · exact False.elim (WithTop.top_ne_coe hpair_u)
      · simp only [hl_f, ↓reduceIte, meetSameDirKey] at hpair_u hord_lu
        split_ifs at hpair_u with hv
        · have ht := WithTop.coe_inj.mp hpair_u
          have hpos_v : 0 < nodeSpeed r ord u - nodeSpeed r ord l := sub_pos.mpr hv
          rw [← ht, le_div_iff₀ hpos_v]
          linarith
        · exact False.elim (WithTop.top_ne_coe hpair_u)
    -- Show spatial ordering of `act` holds at EVERY `t ∈ [tCur, tPop]`!
    have hpow_ge : n + 2 ≤ 2 ^ d := by
      rw [hinv.d_eq]; exact Nat.le_pow_clog (by omega) _
    have hord_on : ∀ t : ℝ, tCur ≤ t → t ≤ tPop →
        ∀ k : ℕ, (hk : k + 1 < act.length) →
          nodeTraj r ord st (act.get ⟨k, by omega⟩) t ≤
            nodeTraj r ord st (act.get ⟨k + 1, hk⟩) t := by
      intro t ht1 ht2 k hk
      set a := act.get ⟨k, by omega⟩
      set b := act.get ⟨k + 1, hk⟩
      have hb_ne : b ≠ st.front := by
        intro heq
        rw [← hinv.act_head] at heq
        have := List.nodup_iff_injective_get.mp hinv.act_linked.1 heq
        simp only [Fin.mk.injEq] at this; omega
      have hb_mem : b ∈ act := List.get_mem ..
      have hleft_b : st.leftOf b = some a := (hinv.act_linked.2 k hk).2
      have hle_b : (t : WithTop ℝ) ≤ pairKey r ord st a b := by
        calc (t : WithTop ℝ) ≤ (tPop : WithTop ℝ) := WithTop.coe_le_coe.mpr ht2
          _ = tKey := htPop_eq.symm
          _ ≤ keyFn b.val := hmin_spec.2.2.2 b.val (Nat.zero_le _)
              (by simpa using lt_of_lt_of_le b.isLt hpow_ge)
          _ = pairKey r ord st a b := by simp [keyFn, b.isLt, hb_mem, hb_ne, hleft_b]
      exact nodeTraj_order_of_le_pairKey r ord st hb_ne ht1 (hinv.act_order k hk) hle_b
    -- Transitive order along `act` at any `t ∈ [tCur, tPop]`:
    have hord_trans : ∀ t : ℝ, tCur ≤ t → t ≤ tPop →
        ∀ k₁ k₂ : ℕ, (hk₁ : k₁ < act.length) → (hk₂ : k₂ < act.length) → k₁ ≤ k₂ →
          nodeTraj r ord st (act.get ⟨k₁, hk₁⟩) t ≤ nodeTraj r ord st (act.get ⟨k₂, hk₂⟩) t := by
      intro t ht1 ht2 k₁ k₂ hk₁ hk₂ hle
      induction k₂ with
      | zero =>
        have : k₁ = 0 := by omega
        subst this; exact le_rfl
      | succ k₂ ihk =>
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_trans (ihk (by omega) (by omega)) (hord_on t ht1 ht2 k₂ hk₂)
    -- Show `ponyFront r hn t = nodeTraj r ord st st.front t` for EVERY `t ∈ [tCur, tPop]`!
    have hfront_eq_on : ∀ t : ℝ, tCur ≤ t → t ≤ tPop →
        ponyFront r hn t = nodeTraj r ord st st.front t := by
      intro t ht1 ht2
      apply le_antisymm
      · -- Upper bound via `ponyFront_le_linear_of_faster_ahead`!
        have hm1_nn : 0 ≤ nodeTraj r ord st st.front tCur := by
          rw [← hinv.front_on_front]; exact ponyFront_nonneg r hn hpos tCur
        have hlin : nodeTraj r ord st st.front tCur + nodeSpeed r ord st.front * (t - tCur) =
            nodeTraj r ord st st.front t := by
          simp only [nodeTraj, ↓reduceIte]; ring
        rw [← hlin]
        apply ponyFront_le_linear_of_faster_ahead r hn hpos (nodeSpeed_nonneg r ord st.front)
          hm1_nn ht1 hinv.front_on_front.le
        intro j hj_fast
        rw [hlin]
        rcases hinv.dominated j with ⟨w, hw_mem, hw_nef, hw_ned, hsp_le, hpos_cur⟩ | hsp_le
        · -- `w ∈ act` dominates `j` at `tCur`.
          rw [List.mem_iff_get] at hw_mem
          rcases hw_mem with ⟨⟨kw, hkw⟩, rfl⟩
          have hfw : nodeTraj r ord st st.front t ≤ nodeTraj r ord st (act.get ⟨kw, hkw⟩) t := by
            rw [← hinv.act_head]
            exact hord_trans t ht1 ht2 0 kw (by omega) hkw (Nat.zero_le _)
          have hnotf : act.get ⟨kw, hkw⟩ ≠ st.front := hw_nef
          simp only [nodeTraj, hnotf, ↓reduceIte] at hpos_cur
          have hfw' : nodeTraj r ord st st.front t ≤
              nodePos r ord (act.get ⟨kw, hkw⟩) - nodeSpeed r ord (act.get ⟨kw, hkw⟩) * t := by
            simpa only [nodeTraj, hnotf, ↓reduceIte] using hfw
          have h1 : nodePos r ord (act.get ⟨kw, hkw⟩) - nodeSpeed r ord (act.get ⟨kw, hkw⟩) * t ≤
              (r j).pos - (r j).speed * t := by nlinarith
          exact le_trans hfw' h1
        · exact False.elim (not_le.mpr hj_fast hsp_le)
      · -- Lower bound: either `front = src` (so `nodeTraj = 0 ≤ ponyFront`) or `front` is a real
        -- robot already on `ponyFront` at `tCur`, so `ponyFront_slope` applies!
        by_cases hf0 : st.front.val = 0
        · obtain ⟨hfm, hfp⟩ := hinv.front_pos_eq hf0
          have hvf : nodeSpeed r ord st.front = 0 := by simp [nodeSpeed, hf0]
          have h0 : nodeTraj r ord st st.front t = 0 := by
            simp [nodeTraj, hfp, hvf]
          rw [h0]; exact ponyFront_nonneg r hn hpos t
        · obtain ⟨k, hkf, hmet⟩ := hinv.front_met_pony hf0
          have hsl := ponyFront_slope r hn hpos (ord k) ht1 hmet
          have hsp : nodeSpeed r ord st.front = (r (ord k)).speed := by
            have hk1 : st.front.val ≤ n := by omega
            simp only [nodeSpeed, hf0, hk1, ↓reduceDIte]
            congr 1; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hinv.front_on_front] at hsl
          have hlin : nodeTraj r ord st st.front tCur + (r (ord k)).speed * (t - tCur) =
              nodeTraj r ord st st.front t := by
            simp only [nodeTraj, ↓reduceIte, hsp]; ring
          linarith
    -- Now unfold one iteration of `ponyOfflineLoop` and case-split on `u`!
    unfold ponyOfflineLoop ponyOfflineStep
    simp only [TimeM.ret_bind, TourneyTree.popMinM_ret]
    have hmin_fst : st.pq.minEntry.1 = uNat := rfl
    have hmin_snd : st.pq.minEntry.2 = tKey := rfl
    have huntop : tKey.untopD 0 = tPop := by rw [htPop_eq]; rfl
    simp only [hmin_fst, hmin_snd, hu_lt, huntop, ↓reduceDIte]
    -- Case 1: `u = dst` (`u.val = n + 1`)!
    by_cases hudst : u.val = n + 1
    · have huNat_dst : uNat = n + 1 := hudst
      simp only [huNat_dst, ↓reduceIte, TimeM.ret_pure]
      -- Since `u = dst`, `l` must equal `st.front` (otherwise `meetSameDirKey = ⊤`).
      have hl_eq_front : l = st.front := by
        by_contra hne
        unfold pairKey at hpair_u
        simp only [hne, ↓reduceIte, meetSameDirKey] at hpair_u
        have hv_dst : nodeSpeed r ord u = 0 := by simp [nodeSpeed, hudst]
        have hnot_lt : ¬(nodeSpeed r ord l < nodeSpeed r ord u) := by
          rw [hv_dst]; exact not_lt.mpr (nodeSpeed_nonneg r ord l)
        simp only [hnot_lt, ↓reduceIte] at hpair_u
        exact WithTop.top_ne_coe hpair_u
      -- At `tPop`, `nodeTraj st.front tPop = nodeTraj dst tPop = 1`!
      have heq_pos := nodeTraj_eq_at_pairKey r ord st hu_in_act.2 hpair_u
      rw [hl_eq_front] at heq_pos
      have hdst_pos : nodeTraj r ord st u tPop = 1 := by
        simp [nodeTraj, hu_in_act.2, nodePos, nodeSpeed, hudst]
      have hpf_tPop : ponyFront r hn tPop = 1 := by
        rw [hfront_eq_on tPop htCur_le_tPop le_rfl, heq_pos, hdst_pos]
      -- `nodeSpeed front > 0` since `meetFrontKey front dst = tPop ≠ ⊤` and `nodeSpeed dst = 0`.
      have hvF_pos : 0 < nodeSpeed r ord st.front := by
        unfold pairKey at hpair_u
        simp only [hl_eq_front, ↓reduceIte, meetFrontKey] at hpair_u
        split_ifs at hpair_u with hv
        · have hv_dst : nodeSpeed r ord u = 0 := by simp [nodeSpeed, hudst]
          linarith
        · exact False.elim (WithTop.top_ne_coe hpair_u)
      -- Therefore `tPop = ponyTime r hn`!
      apply le_antisymm
      · -- `tPop ≤ ponyTime r hn`: if `ponyTime < tPop`, then either `ponyTime < tCur` (impossible
        -- since `ponyFront tCur ≤ 1`? Wait: if `ponyFront tCur = 1` and `tCur < tPop`, then
        -- `nodeTraj front tPop = nodeTraj front tCur + vF * (tPop - tCur) > 1`, contradiction!)
        -- or `tCur ≤ ponyTime < tPop`, where `ponyFront ponyTime = nodeTraj front ponyTime < 1`!
        by_contra hlt
        push Not at hlt
        have hpf_pt : ponyFront r hn (ponyTime r hn) = 1 := ponyFront_at_ponyTime r hn hpos
        by_cases hcmp : tCur ≤ ponyTime r hn
        · rw [hfront_eq_on (ponyTime r hn) hcmp hlt.le] at hpf_pt
          have hstrict : nodeTraj r ord st st.front (ponyTime r hn) <
              nodeTraj r ord st st.front tPop := by
            simp only [nodeTraj, ↓reduceIte]; nlinarith
          linarith
        · have hpt_lt : ponyTime r hn < tCur := not_le.mp hcmp
          have hf0_le : firstZeroTime r hn ≤ ponyTime r hn := by
            by_contra hlt0
            have h0 := ponyFront_eq_zero_of_lt r hn (not_le.mp hlt0)
            linarith
          have hi := firstRobot_arrival r hn
          have hv := (r (firstRobot r hn)).speed_pos
          have hmul : (r (firstRobot r hn)).speed * firstZeroTime r hn =
              (r (firstRobot r hn)).pos := by rw [← hi]; field_simp [hv.ne']
          have hmeet : (r (firstRobot r hn)).pos - (r (firstRobot r hn)).speed * ponyTime r hn ≤
              ponyFront r hn (ponyTime r hn) := by nlinarith
          have hsl := ponyFront_slope r hn hpos (firstRobot r hn) hpt_lt.le hmeet
          rw [hpf_pt, hinv.front_on_front] at hsl
          have hle1_f := hinv.front_le_one
          nlinarith
      · -- `ponyTime r hn ≤ tPop`: otherwise `ponyFront tPop < 1`.
        by_contra hlt
        push Not at hlt
        have hlt1 := ponyFront_lt_one_of_lt r hn hpos (le_trans hinv.tCur_nn htCur_le_tPop) hlt
        linarith
    -- Case 2: `u ≠ dst` (`u.val ≠ n + 1`)!
    · have huNat_ndst : uNat ≠ n + 1 := hudst
      simp only [huNat_ndst, ↓reduceIte]
      have hleft_u' : st.leftOf ⟨uNat, hu_lt⟩ = some l := hleft_u
      rw [hleft_u']
      dsimp only
      -- Also `u.val ≠ 0` (since `ku > 0`) and `u.val ≤ n`!
      have hu_ne0 : u.val ≠ 0 := by rw [← hku_eq]; exact hinv.act_no_src_tail ku hku_lt hku_pos
      have hu_len : u.val ≤ n := by have := u.isLt; omega
      have hku_not_last : ku < act.length - 1 := by
        by_contra hge
        have hkeq : ku = act.length - 1 := by omega
        have heq : u = ⟨n + 1, by omega⟩ := by
          rw [← hku_eq, ← hinv.act_last]; congr 1; exact Fin.ext hkeq
        exact hudst (congrArg Fin.val heq)
      have hpq1 : TourneyTree.Valid 0 (Function.update keyFn uNat ⊤)
          (st.pq.updateM uNat ⊤).ret := by
        simpa only [Nat.zero_add] using
          TourneyTree.updateM_valid hinv.pq_valid (lt_of_lt_of_le hu_lt hpow_ge) ⊤
      -- Check whether `l = st.front`!
      by_cases hl_f : l = st.front
      · simp only [hl_f, ↓reduceIte]
        have hku1 : ku = 1 := by
          have heq : act.get ⟨ku - 1, by omega⟩ = act.get ⟨0, by omega⟩ :=
            hl_f.trans hinv.act_head.symm
          have h := List.nodup_iff_injective_get.mp hinv.act_linked.1 heq
          simp only [Fin.mk.injEq] at h; omega
        set w : Fin (n + 2) := act.get ⟨2, by omega⟩
        have hu1 : act.get ⟨1, by omega⟩ = u := by simpa [hku1] using hku_eq
        have hright_u : st.rightOf u = some w := by
          have h := (hinv.act_linked.2 1 (by omega)).1
          simpa only [hu1] using h
        rw [show st.rightOf ⟨uNat, hu_lt⟩ = some w from hright_u]
        dsimp only
        have hw_ne_u : w ≠ u := by
          rw [← hu1]; exact hne_get (by omega) (by omega) (by omega)
        have hw_ne_f : w ≠ st.front := by
          rw [← hinv.act_head]; exact hne_get (by omega) (by omega) (by omega)
        have hmeet_fu : nodeTraj r ord st st.front tPop = nodeTraj r ord st u tPop := by
          rw [← hl_f]; exact nodeTraj_eq_at_pairKey r ord st hu_in_act.2 hpair_u
        have hmU_eq : st.frontPos + nodeSpeed r ord st.front * (tPop - st.frontMeet) =
            nodeTraj r ord st st.front tPop := by simp [nodeTraj]
        have hu_le_dst : nodeTraj r ord st u tPop ≤ 1 := by
          have hle_last := hord_trans tPop htCur_le_tPop le_rfl ku (act.length - 1) hku_lt
            (by omega) (by omega)
          rw [hku_eq, hinv.act_last] at hle_last
          have hdst_nef : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ st.front :=
            fun heq ↦ hinv.front_not_dst (congrArg Fin.val heq).symm
          simpa [nodeTraj, hdst_nef, nodePos, nodeSpeed] using hle_last
        have hlen3 : 3 ≤ act.length := by omega
        by_cases hfast : nodeSpeed r ord st.front < nodeSpeed r ord u
        · -- Subcase 2a: `u` takes over as the new front!
          have hfast' : nodeSpeed r ord st.front < nodeSpeed r ord ⟨uNat, hu_lt⟩ := hfast
          simp only [hfast', ↓reduceIte]
          set act' := act.eraseIdx 0
          have hlen' : act'.length = act.length - 1 := List.length_eraseIdx_of_lt (by omega)
          have hget' : ∀ (k : ℕ) (hk : k < act'.length),
              act'.get ⟨k, hk⟩ = act.get ⟨k + 1, by omega⟩ := by
            intro k hk; simp [act']
          set mU := st.frontPos + nodeSpeed r ord st.front * (tPop - st.frontMeet)
          set kW := meetFrontKey mU tPop (nodeSpeed r ord u) (nodePos r ord w) (nodeSpeed r ord w)
          set pq1 := (st.pq.updateM uNat ⊤).ret
          set pq2 := (pq1.updateM w.val kW).ret
          set st' : PonyOfflineState n d := {
            leftOf := Function.update st.leftOf w (some u)
            rightOf := Function.update st.rightOf u (some w)
            front := u, frontMeet := tPop, frontPos := mU, pq := pq2 }
          have htraj' : ∀ x : Fin (n + 2), x ≠ st.front →
              nodeTraj r ord st' x tPop = nodeTraj r ord st x tPop := by
            intro x hxf
            by_cases hxu : x = u
            · subst hxu
              simp only [nodeTraj, st', ↓reduceIte, sub_self, mul_zero, add_zero, mU]
              exact hmU_eq.trans hmeet_fu
            · simp [nodeTraj, st', hxu, hxf]
          have hmU_nn : 0 ≤ mU := by
            rw [hmU_eq, ← hfront_eq_on tPop htCur_le_tPop le_rfl]
            exact ponyFront_nonneg r hn hpos tPop
          apply ih st' act' tPop _ (by omega)
          refine {
            d_eq := hinv.d_eq, ord_bij := hinv.ord_bij
            tCur_nn := le_trans hinv.tCur_nn htCur_le_tPop
            frontMeet_nn := le_trans hinv.tCur_nn htCur_le_tPop
            frontMeet_le := le_rfl, frontPos_nn := hmU_nn, front_not_dst := hudst
            front_pos_eq := fun h0 ↦ False.elim (hu_ne0 h0)
            front_on_front := by
              rw [htraj' u hu_in_act.2, ← hmeet_fu, hfront_eq_on tPop htCur_le_tPop le_rfl]
            front_le_one := by rw [htraj' u hu_in_act.2]; exact hu_le_dst
            front_met_pony := fun _ ↦ ⟨⟨u.val - 1, by omega⟩, by dsimp only [st']; omega, by
              rw [hfront_eq_on tPop htCur_le_tPop le_rfl, hmeet_fu]
              simp only [nodeTraj, hu_in_act.2, ↓reduceIte, nodePos, nodeSpeed, hu_ne0, hu_len,
                ↓reduceDIte]
              exact le_rfl⟩
            act_len := by omega
            act_head := by rw [hget' 0 (by omega)]; exact hu1
            act_last := by
              rw [hget' (act'.length - 1) (by omega)]
              have : act'.length - 1 + 1 = act.length - 1 := by omega
              simpa only [this] using hinv.act_last
            act_linked := ⟨hinv.act_linked.1.eraseIdx 0, fun k hk ↦ by
              rw [hget' k (by omega), hget' (k + 1) hk]
              by_cases hk0 : k = 0
              · subst hk0
                simp only [st', Nat.zero_add, hu1]
                exact ⟨by simp [w], by simp [w]⟩
              · have hne_u : act.get ⟨k + 1, by omega⟩ ≠ u := by
                  rw [← hu1]; exact hne_get (by omega) (by omega) (by omega)
                have hne_w : act.get ⟨k + 1 + 1, by omega⟩ ≠ w :=
                  hne_get (by omega) (by omega) (by omega)
                simp only [st', Function.update_of_ne hne_u, Function.update_of_ne hne_w]
                exact hinv.act_linked.2 (k + 1) (by omega)⟩
            act_no_src_tail := fun k hk hkp ↦ by
              rw [hget' k hk]; exact hinv.act_no_src_tail (k + 1) (by omega) (by omega)
            act_order := fun k hk ↦ by
              rw [hget' k (by omega), hget' (k + 1) hk]
              have h1 : act.get ⟨k + 1, by omega⟩ ≠ st.front := by
                rw [← hinv.act_head]; exact hne_get (by omega) (by omega) (by omega)
              have h2 : act.get ⟨k + 1 + 1, by omega⟩ ≠ st.front := by
                rw [← hinv.act_head]; exact hne_get (by omega) (by omega) (by omega)
              rw [htraj' _ h1, htraj' _ h2]
              exact hord_on tPop htCur_le_tPop le_rfl (k + 1) (by omega)
            pq_valid := by
              have hpq2 : TourneyTree.Valid 0
                  (Function.update (Function.update keyFn uNat ⊤) w.val kW) pq2 := by
                simpa only [Nat.zero_add] using
                  TourneyTree.updateM_valid hpq1 (lt_of_lt_of_le w.isLt hpow_ge) kW
              refine TourneyTree.valid_congr hpq2 fun idx _ _ ↦ ?_
              by_cases hlt : idx < n + 2
              · by_cases hxw : idx = w.val
                · subst hxw
                  have hw_mem' : w ∈ act' := by
                    rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega)]
                    exact ⟨List.get_mem .., by rw [hinv.act_head]; exact hw_ne_f⟩
                  have hfin : (⟨w.val, hlt⟩ : Fin (n + 2)) = w := rfl
                  simp only [Function.update_self, hlt, ↓reduceDIte, hfin]
                  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hw_mem', hw_ne_u⟩))]
                  simp [st', pairKey, kW]
                · by_cases hxu : idx = uNat
                  · subst hxu
                    have hfin : (⟨uNat, hlt⟩ : Fin (n + 2)) = u := rfl
                    simp only [Function.update_of_ne hxw, Function.update_self, hlt, ↓reduceDIte,
                      hfin, st']
                    exact (ite_eq_right_iff.mpr (fun h ↦ False.elim (h.2 rfl))).symm
                  · set x : Fin (n + 2) := ⟨idx, hlt⟩
                    have hxw_ne : x ≠ w := fun h ↦ hxw (congrArg Fin.val h)
                    have hxu_ne : x ≠ u := fun h ↦ hxu (congrArg Fin.val h)
                    by_cases hxf : x = st.front
                    · have hnot' : x ∉ act' := by
                        rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega), hinv.act_head]
                        exact fun h ↦ h.2 hxf
                      simp only [Function.update_of_ne hxw, Function.update_of_ne hxu, hlt,
                        ↓reduceDIte, keyFn, st']
                      change (if x ∈ act ∧ x ≠ st.front then _ else ⊤) =
                        (if x ∈ act' ∧ x ≠ u then _ else ⊤)
                      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.2 hxf)),
                        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot' h.1))]
                    · have hmem_iff : x ∈ act' ↔ x ∈ act := by
                        rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega), hinv.act_head]
                        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxf⟩⟩
                      simp only [Function.update_of_ne hxw, Function.update_of_ne hxu, hlt,
                        ↓reduceDIte, keyFn, st']
                      rw [Function.update_of_ne (show (⟨idx, hlt⟩ : Fin (n + 2)) ≠ w from hxw_ne)]
                      change (if x ∈ act ∧ x ≠ st.front then _ else ⊤) =
                        (if x ∈ act' ∧ x ≠ u then _ else ⊤)
                      by_cases hxact : x ∈ act
                      · have hxact' : x ∈ act' := hmem_iff.mpr hxact
                        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hxact, hxf⟩)),
                          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hxact', hxu_ne⟩))]
                        obtain ⟨⟨kx, hkx⟩, hkx_eq⟩ := List.mem_iff_get.mp hxact
                        have hkx3 : 3 ≤ kx := by
                          by_contra hlt3
                          rcases (show kx = 0 ∨ kx = 1 ∨ kx = 2 by omega) with rfl | rfl | rfl
                          · exact hxf (hkx_eq.symm.trans hinv.act_head)
                          · exact hxu_ne (hkx_eq.symm.trans hu1)
                          · exact hxw_ne hkx_eq.symm
                        have hleftx : st.leftOf ⟨idx, hlt⟩ = some (act.get ⟨kx - 1, by omega⟩) := by
                          have h := (hinv.act_linked.2 (kx - 1) (by omega)).2
                          have hidx : kx - 1 + 1 = kx := by omega
                          simpa only [hidx, hkx_eq] using h
                        rw [hleftx]
                        have ha_nef : act.get ⟨kx - 1, by omega⟩ ≠ st.front := by
                          rw [← hinv.act_head]; exact hne_get (by omega) (by omega) (by omega)
                        have ha_neu : act.get ⟨kx - 1, by omega⟩ ≠ u := by
                          rw [← hu1]; exact hne_get (by omega) (by omega) (by omega)
                        simp only [pairKey, ha_nef, ha_neu, ↓reduceIte]
                      · have hxact' : x ∉ act' := fun h ↦ hxact (hmem_iff.mp h)
                        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxact h.1)),
                          ite_eq_right_iff.mpr (fun h ↦ False.elim (hxact' h.1))]
              · have h1 : idx ≠ w.val := by have := w.isLt; omega
                have h2 : idx ≠ uNat := by omega
                simp [Function.update, h1, h2, hlt, keyFn]
            dominated := fun j ↦ by
              rcases hinv.dominated j with ⟨v, hv_mem, hv_nef, hv_ned, hsp_le, hpos_cur⟩ | hsp_le
              · by_cases hvu : v = u
                · subst hvu; exact Or.inr hsp_le
                · refine Or.inl ⟨v, ?_, hvu, hv_ned, hsp_le, ?_⟩
                  · rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega), hinv.act_head]
                    exact ⟨hv_mem, hv_nef⟩
                  · rw [htraj' v hv_nef]
                    simp only [nodeTraj, hv_nef, ↓reduceIte] at hpos_cur ⊢
                    nlinarith
              · exact Or.inr (le_trans hsp_le hfast.le) }
        · -- Subcase 2b: `u` is no faster than `front`: discard `u` (index `1`)!
          have hfast' : ¬(nodeSpeed r ord st.front < nodeSpeed r ord ⟨uNat, hu_lt⟩) := hfast
          simp only [hfast', ↓reduceIte]
          set act' := act.eraseIdx 1
          have hlen' : act'.length = act.length - 1 := List.length_eraseIdx_of_lt (by omega)
          have hget' : ∀ (k : ℕ) (hk : k < act'.length),
              act'.get ⟨k, hk⟩ = if h0 : k = 0 then st.front else act.get ⟨k + 1, by omega⟩ := by
            intro k hk
            simp only [act', List.get_eq_getElem, List.getElem_eraseIdx]
            by_cases h0 : k = 0
            · subst h0; simp only [Nat.zero_lt_one, ↓reduceDIte]
              simpa [List.get_eq_getElem] using hinv.act_head
            · have hge : ¬(k < 1) := by omega
              simp only [hge, h0, ↓reduceDIte]
          set kW := meetFrontKey st.frontPos st.frontMeet (nodeSpeed r ord st.front)
            (nodePos r ord w) (nodeSpeed r ord w)
          set pq1 := (st.pq.updateM uNat ⊤).ret
          set pq2 := (pq1.updateM w.val kW).ret
          set st' : PonyOfflineState n d := {
            leftOf := Function.update st.leftOf w (some st.front)
            rightOf := Function.update st.rightOf st.front (some w)
            front := st.front, frontMeet := st.frontMeet, frontPos := st.frontPos, pq := pq2 }
          apply ih st' act' tPop _ (by omega)
          refine {
            d_eq := hinv.d_eq, ord_bij := hinv.ord_bij
            tCur_nn := le_trans hinv.tCur_nn htCur_le_tPop
            frontMeet_nn := hinv.frontMeet_nn
            frontMeet_le := le_trans hinv.frontMeet_le htCur_le_tPop
            frontPos_nn := hinv.frontPos_nn, front_not_dst := hinv.front_not_dst
            front_pos_eq := hinv.front_pos_eq
            front_on_front := hfront_eq_on tPop htCur_le_tPop le_rfl
            front_le_one := by simpa [st', nodeTraj] using hmeet_fu.trans_le hu_le_dst
            front_met_pony := fun h0 ↦ by
              obtain ⟨k, hkf, hmet⟩ := hinv.front_met_pony h0
              have hmono := ponyFront_mono r hn hpos htCur_le_tPop
              have hsp := (r (ord k)).speed_pos.le
              exact ⟨k, hkf, by nlinarith⟩
            act_len := by omega
            act_head := by rw [hget' 0 (by omega)]; rfl
            act_last := by
              rw [hget' (act'.length - 1) (by omega)]
              have hne0 : act'.length - 1 ≠ 0 := by omega
              have hidx : act'.length - 1 + 1 = act.length - 1 := by omega
              simp only [hne0, ↓reduceDIte, hidx]
              exact hinv.act_last
            act_linked := ⟨hinv.act_linked.1.eraseIdx 1, fun k hk ↦ by
              rw [hget' k (by omega), hget' (k + 1) hk]
              by_cases hk0 : k = 0
              · subst hk0; simp [st', w]
              · have hne_f : act.get ⟨k + 1, by omega⟩ ≠ st.front := by
                  rw [← hinv.act_head]; intro h
                  have := List.nodup_iff_injective_get.mp hinv.act_linked.1 h
                  simp only [Fin.mk.injEq] at this; omega
                have hne_w : act.get ⟨k + 1 + 1, by omega⟩ ≠ w := by
                  intro h
                  have := List.nodup_iff_injective_get.mp hinv.act_linked.1 h
                  simp only [Fin.mk.injEq] at this; omega
                have hne1 : k + 1 ≠ 0 := by omega
                simp only [st', hk0, hne1, ↓reduceDIte, Function.update_of_ne hne_f,
                  Function.update_of_ne hne_w]
                exact hinv.act_linked.2 (k + 1) (by omega)⟩
            act_no_src_tail := fun k hk hkp ↦ by
              rw [hget' k hk]; simp only [Nat.ne_of_gt hkp, ↓reduceDIte]
              exact hinv.act_no_src_tail (k + 1) (by omega) (by omega)
            act_order := fun k hk ↦ by
              rw [hget' k (by omega), hget' (k + 1) hk]
              by_cases hk0 : k = 0
              · subst hk0
                simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                rw [← hinv.act_head]
                exact hord_trans tPop htCur_le_tPop le_rfl 0 2 (by omega) (by omega) (by omega)
              · have hne1 : k + 1 ≠ 0 := by omega
                simp only [hk0, hne1, ↓reduceDIte]
                exact hord_on tPop htCur_le_tPop le_rfl (k + 1) (by omega)
            pq_valid := by
              have hpq2 : TourneyTree.Valid 0
                  (Function.update (Function.update keyFn uNat ⊤) w.val kW) pq2 := by
                simpa only [Nat.zero_add] using
                  TourneyTree.updateM_valid hpq1 (lt_of_lt_of_le w.isLt hpow_ge) kW
              refine TourneyTree.valid_congr hpq2 fun idx _ _ ↦ ?_
              by_cases hlt : idx < n + 2
              · by_cases hxw : idx = w.val
                · subst hxw
                  have hw_mem' : w ∈ act' := by
                    rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega), hu1]
                    exact ⟨List.get_mem .., hw_ne_u⟩
                  have hfin : (⟨w.val, hlt⟩ : Fin (n + 2)) = w := rfl
                  simp only [Function.update_self, hlt, ↓reduceDIte, hfin]
                  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hw_mem', hw_ne_f⟩))]
                  simp [st', pairKey, kW]
                · by_cases hxu : idx = uNat
                  · subst hxu
                    have hnot' : u ∉ act' := by
                      rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega), hu1]
                      exact fun h ↦ h.2 rfl
                    have hfin : (⟨uNat, hlt⟩ : Fin (n + 2)) = u := rfl
                    simp only [Function.update_of_ne hxw, Function.update_self, hlt, ↓reduceDIte,
                      hfin, st']
                    exact (ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot' h.1))).symm
                  · set x : Fin (n + 2) := ⟨idx, hlt⟩
                    have hxw_ne : x ≠ w := fun h ↦ hxw (congrArg Fin.val h)
                    have hxu_ne : x ≠ u := fun h ↦ hxu (congrArg Fin.val h)
                    have hmem_iff : x ∈ act' ↔ x ∈ act := by
                      rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega), hu1]
                      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxu_ne⟩⟩
                    simp only [Function.update_of_ne hxw, Function.update_of_ne hxu, hlt,
                      ↓reduceDIte, keyFn, st', pairKey]
                    rw [Function.update_of_ne (show (⟨idx, hlt⟩ : Fin (n + 2)) ≠ w from hxw_ne)]
                    change (if x ∈ act ∧ x ≠ st.front then _ else _) =
                      (if x ∈ act' ∧ x ≠ st.front then _ else _)
                    simp only [hmem_iff]
              · have h1 : idx ≠ w.val := by have := w.isLt; omega
                have h2 : idx ≠ uNat := by omega
                simp [Function.update, h1, h2, hlt, keyFn]
            dominated := fun j ↦ by
              rcases hinv.dominated j with ⟨v, hv_mem, hv_nef, hv_ned, hsp_le, hpos_cur⟩ | hsp_le
              · by_cases hvu : v = u
                · subst hvu; exact Or.inr (le_trans hsp_le (not_lt.mp hfast))
                · refine Or.inl ⟨v, ?_, hv_nef, hv_ned, hsp_le, ?_⟩
                  · rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega), hu1]
                    exact ⟨hv_mem, hvu⟩
                  · simp only [st', nodeTraj, hv_nef, ↓reduceIte] at hpos_cur ⊢
                    nlinarith
              · exact Or.inr hsp_le }
      · -- Subcase 2c: `l ≠ st.front`: `u` overtakes slower non-message neighbor `l`!
        simp only [hl_f, ↓reduceIte]
        have hku2 : 2 ≤ ku := by
          by_contra hlt2
          have h1 : ku - 1 = 0 := by omega
          exact hl_f (by simpa [l, h1] using hinv.act_head)
        set ll : Fin (n + 2) := act.get ⟨ku - 2, by omega⟩
        have hleft_l : st.leftOf l = some ll := by
          have h := (hinv.act_linked.2 (ku - 2) (by omega)).2
          have hidx : ku - 2 + 1 = ku - 1 := by omega
          simpa only [hidx, l] using h
        simp only [hleft_l]
        have hlu_lt : nodeSpeed r ord l < nodeSpeed r ord u := by
          unfold pairKey at hpair_u
          simp only [hl_f, ↓reduceIte, meetSameDirKey] at hpair_u
          split_ifs at hpair_u with hv
          · exact hv
          · exact False.elim (WithTop.top_ne_coe hpair_u)
        have hmeet_lu : nodeTraj r ord st l tPop = nodeTraj r ord st u tPop :=
          nodeTraj_eq_at_pairKey r ord st hu_in_act.2 hpair_u
        have hl_ne_u : l ≠ u := by
          intro h; rw [← hku_eq] at h
          have := List.nodup_iff_injective_get.mp hinv.act_linked.1 h
          simp only [Fin.mk.injEq] at this; omega
        set act' := act.eraseIdx (ku - 1)
        have hlen' : act'.length = act.length - 1 := List.length_eraseIdx_of_lt (by omega)
        have hget' : ∀ (k : ℕ) (hk : k < act'.length),
            act'.get ⟨k, hk⟩ =
              if hlt : k < ku - 1 then act.get ⟨k, by omega⟩ else act.get ⟨k + 1, by omega⟩ := by
          intro k hk; simp [act', List.get_eq_getElem, List.getElem_eraseIdx]
        set kU := if ll = st.front then
            meetFrontKey st.frontPos st.frontMeet (nodeSpeed r ord st.front)
              (nodePos r ord u) (nodeSpeed r ord u)
          else
            meetSameDirKey (nodePos r ord ll) (nodeSpeed r ord ll)
              (nodePos r ord u) (nodeSpeed r ord u)
        set pq1 := (st.pq.updateM uNat ⊤).ret
        set pq2 := (pq1.updateM l.val ⊤).ret
        set pq3 := (pq2.updateM u.val kU).ret
        set st' : PonyOfflineState n d := {
          leftOf := Function.update st.leftOf u (some ll)
          rightOf := Function.update st.rightOf ll (some u)
          front := st.front, frontMeet := st.frontMeet, frontPos := st.frontPos, pq := pq3 }
        apply ih st' act' tPop _ (by omega)
        refine {
          d_eq := hinv.d_eq, ord_bij := hinv.ord_bij
          tCur_nn := le_trans hinv.tCur_nn htCur_le_tPop
          frontMeet_nn := hinv.frontMeet_nn
          frontMeet_le := le_trans hinv.frontMeet_le htCur_le_tPop
          frontPos_nn := hinv.frontPos_nn, front_not_dst := hinv.front_not_dst
          front_pos_eq := hinv.front_pos_eq
          front_on_front := hfront_eq_on tPop htCur_le_tPop le_rfl
          front_le_one := by
            have hle := hord_trans tPop htCur_le_tPop le_rfl 0 (act.length - 1) (by omega)
              (by omega) (Nat.zero_le _)
            rw [hinv.act_head, hinv.act_last] at hle
            have hdst_nef : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ st.front :=
              fun heq ↦ hinv.front_not_dst (congrArg Fin.val heq).symm
            simpa [st', nodeTraj, hdst_nef, nodePos, nodeSpeed] using hle
          front_met_pony := fun h0 ↦ by
            obtain ⟨k, hkf, hmet⟩ := hinv.front_met_pony h0
            have hmono := ponyFront_mono r hn hpos htCur_le_tPop
            have hsp := (r (ord k)).speed_pos.le
            exact ⟨k, hkf, by nlinarith⟩
          act_len := by omega
          act_head := by
            rw [hget' 0 (by omega)]; simp only [show 0 < ku - 1 by omega, ↓reduceDIte]
            exact hinv.act_head
          act_last := by
            rw [hget' (act'.length - 1) (by omega)]
            have hge : ¬(act'.length - 1 < ku - 1) := by omega
            have hidx : act'.length - 1 + 1 = act.length - 1 := by omega
            simp only [hge, ↓reduceDIte, hidx]; exact hinv.act_last
          act_linked := ⟨hinv.act_linked.1.eraseIdx (ku - 1), fun k hk ↦ by
            rw [hget' k (by omega), hget' (k + 1) hk]
            by_cases hlt1 : k < ku - 2
            · have ha : k < ku - 1 := by omega
              have hb : k + 1 < ku - 1 := by omega
              have hne_ll : act.get ⟨k, by omega⟩ ≠ ll := by
                intro h; have := List.nodup_iff_injective_get.mp hinv.act_linked.1 h
                simp only [Fin.mk.injEq] at this; omega
              have hne_u : act.get ⟨k + 1, by omega⟩ ≠ u := by
                rw [← hku_eq]; intro h
                have := List.nodup_iff_injective_get.mp hinv.act_linked.1 h
                simp only [Fin.mk.injEq] at this; omega
              simp only [st', ha, hb, ↓reduceDIte, Function.update_of_ne hne_ll,
                Function.update_of_ne hne_u]
              exact hinv.act_linked.2 k (by omega)
            · by_cases heq : k = ku - 2
              · subst heq
                have ha : ku - 2 < ku - 1 := by omega
                have hb : ¬(ku - 2 + 1 < ku - 1) := by omega
                have hidx2 : ku - 2 + 1 + 1 = ku := by omega
                simp only [st', ha, hb, ↓reduceDIte, hidx2, hku_eq]
                exact ⟨by simp [ll], by simp [ll]⟩
              · have ha : ¬(k < ku - 1) := by omega
                have hb : ¬(k + 1 < ku - 1) := by omega
                have hne_ll : act.get ⟨k + 1, by omega⟩ ≠ ll := by
                  intro h; have := List.nodup_iff_injective_get.mp hinv.act_linked.1 h
                  simp only [Fin.mk.injEq] at this; omega
                have hne_u : act.get ⟨k + 1 + 1, by omega⟩ ≠ u := by
                  rw [← hku_eq]; intro h
                  have := List.nodup_iff_injective_get.mp hinv.act_linked.1 h
                  simp only [Fin.mk.injEq] at this; omega
                simp only [st', ha, hb, ↓reduceDIte, Function.update_of_ne hne_ll,
                  Function.update_of_ne hne_u]
                exact hinv.act_linked.2 (k + 1) (by omega)⟩
          act_no_src_tail := fun k hk hkp ↦ by
            rw [hget' k hk]; split_ifs
            · exact hinv.act_no_src_tail k (by omega) hkp
            · exact hinv.act_no_src_tail (k + 1) (by omega) (by omega)
          act_order := fun k hk ↦ by
            rw [hget' k (by omega), hget' (k + 1) hk]
            split_ifs with h1 h2
            · exact hord_on tPop htCur_le_tPop le_rfl k (by omega)
            · exact hord_trans tPop htCur_le_tPop le_rfl k (k + 2) (by omega) (by omega) (by omega)
            · omega
            · exact hord_on tPop htCur_le_tPop le_rfl (k + 1) (by omega)
          pq_valid := by
            have hpq2 : TourneyTree.Valid 0
                (Function.update (Function.update keyFn uNat ⊤) l.val ⊤) pq2 := by
              simpa only [Nat.zero_add] using
                TourneyTree.updateM_valid hpq1 (lt_of_lt_of_le l.isLt hpow_ge) ⊤
            have hpq3 : TourneyTree.Valid 0
                (Function.update (Function.update (Function.update keyFn uNat ⊤) l.val ⊤) u.val kU)
                pq3 := by
              simpa only [Nat.zero_add] using
                TourneyTree.updateM_valid hpq2 (lt_of_lt_of_le u.isLt hpow_ge) kU
            refine TourneyTree.valid_congr hpq3 fun idx _ _ ↦ ?_
            by_cases hlt : idx < n + 2
            · by_cases hxu : idx = u.val
              · subst hxu
                have hu_mem' : u ∈ act' := by
                  rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega)]
                  exact ⟨hu_in_act.1, hl_ne_u.symm⟩
                have hfin : (⟨u.val, hlt⟩ : Fin (n + 2)) = u := rfl
                simp only [Function.update_self, hlt, ↓reduceDIte, hfin]
                rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hu_mem', hu_in_act.2⟩))]
                simp [st', pairKey, kU]
              · by_cases hxl : idx = l.val
                · subst hxl
                  have hnot' : l ∉ act' := by
                    rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega)]
                    exact fun h ↦ h.2 rfl
                  have hfin : (⟨l.val, hlt⟩ : Fin (n + 2)) = l := rfl
                  simp only [Function.update_of_ne hxu, Function.update_self, hlt,
                    ↓reduceDIte, hfin]
                  exact (ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot' h.1))).symm
                · set x : Fin (n + 2) := ⟨idx, hlt⟩
                  have hxu_nat : idx ≠ uNat := hxu
                  have hxu_ne : x ≠ u := fun h ↦ hxu (congrArg Fin.val h)
                  have hxl_ne : x ≠ l := fun h ↦ hxl (congrArg Fin.val h)
                  have hmem_iff : x ∈ act' ↔ x ∈ act := by
                    rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega)]
                    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxl_ne⟩⟩
                  simp only [Function.update_of_ne hxu, Function.update_of_ne hxl,
                    Function.update_of_ne hxu_nat, hlt, ↓reduceDIte, keyFn, st', pairKey]
                  rw [Function.update_of_ne (show (⟨idx, hlt⟩ : Fin (n + 2)) ≠ u from hxu_ne)]
                  change (if x ∈ act ∧ x ≠ st.front then _ else _) =
                    (if x ∈ act' ∧ x ≠ st.front then _ else _)
                  simp only [hmem_iff]
            · have h1 : idx ≠ u.val := by have := u.isLt; omega
              have h2 : idx ≠ l.val := by have := l.isLt; omega
              simp [Function.update, h1, h2, hlt, keyFn]
          dominated := fun j ↦ by
            rcases hinv.dominated j with ⟨v, hv_mem, hv_nef, hv_ned, hsp_le, hpos_cur⟩ | hsp_le
            · by_cases hvl : v = l
              · refine Or.inl ⟨u, ?_, hu_in_act.2, hudst, le_trans (hvl ▸ hsp_le) hlu_lt.le, ?_⟩
                · rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega)]
                  exact ⟨hu_in_act.1, hl_ne_u.symm⟩
                · subst hvl
                  have htraj_u : nodeTraj r ord st' u tPop = nodeTraj r ord st l tPop :=
                    hmeet_lu.symm
                  rw [htraj_u]
                  simp only [nodeTraj, hv_nef, ↓reduceIte] at hpos_cur ⊢
                  nlinarith
              · refine Or.inl ⟨v, ?_, hv_nef, hv_ned, hsp_le, ?_⟩
                · rw [mem_eraseIdx_iff_of_nodup hinv.act_linked.1 (by omega)]
                  exact ⟨hv_mem, hvl⟩
                · simp only [st', nodeTraj, hv_nef, ↓reduceIte] at hpos_cur ⊢
                  nlinarith
            · exact Or.inr hsp_le }

private theorem ponyFront_zero_eq {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) : ponyFront r hn 0 = 0 := by
  apply le_antisymm
  · have hlt : (-1 : ℝ) < firstZeroTime r hn := by
      have h0 : 0 ≤ firstZeroTime r hn := by
        rw [← firstRobot_arrival r hn]; exact div_nonneg (hpos _) (r _).speed_pos.le
      linarith
    have hstart : ponyFront r hn (-1) ≤ 0 := (ponyFront_eq_zero_of_lt r hn hlt).le
    have hle := ponyFront_le_linear_of_faster_ahead r hn hpos (v := 0) (m₁ := 0) le_rfl le_rfl
      (by norm_num : (-1 : ℝ) ≤ 0) hstart (fun j _ ↦ by simpa using hpos j)
    simpa using hle
  · exact ponyFront_nonneg r hn hpos 0

/-- Exact correctness of Algorithm 2 (`alg:pony_offline`): for any non-empty collection of robots
on `[0, 1]`, `(ponyOfflineAlg r).ret = optPonyExpress r`. -/
theorem thm_pony_offline_correct {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hi : OnUnitInterval r) : (ponyOfflineAlg r).ret = optPonyExpress r := by
  have hpos : ∀ i, 0 ≤ (r i).pos := fun i ↦ (onUnitInterval_iff.mp hi i).1
  have hle1 : ∀ i, (r i).pos ≤ 1 := fun i ↦ (onUnitInterval_iff.mp hi i).2
  rw [← thm_pony_online r hn hpos]
  unfold ponyOfflineAlg
  simp only [TimeM.ret_bind]
  set sorted := (sortRobotsByPosM r).ret
  have hperm : List.Perm sorted ((List.finRange n).map (fun i ↦ toLex ((r i).pos, i))) :=
    TimeM.mergeSort_perm _
  have hlen : sorted.length = n := by
    simpa [List.length_map, List.length_finRange] using hperm.length_eq
  have hsorted : TimeM.IsSorted sorted := TimeM.mergeSort_sorted _
  simp only [hlen, ↓reduceDIte, TimeM.ret_bind]
  set ord := sortedListToOrd sorted hlen
  have hpair_pos : ∀ k : Fin n, (ofLex (sorted.get (k.cast hlen.symm))).1 = (r (ord k)).pos := by
    intro k
    have hmem : sorted.get (k.cast hlen.symm) ∈
        (List.finRange n).map (fun i ↦ toLex ((r i).pos, i)) :=
      hperm.subset (List.get_mem ..)
    rcases List.mem_map.mp hmem with ⟨i, _, hi_eq⟩
    have hfst := congrArg (fun p ↦ (ofLex p).1) hi_eq
    have hsnd := congrArg (fun p ↦ (ofLex p).2) hi_eq
    dsimp only [ord, sortedListToOrd] at hsnd ⊢
    rw [← hsnd, ← hfst]; simp
  have hord_bij : Function.Bijective ord := by
    have hmap : List.Perm (sorted.map (fun p ↦ (ofLex p).2)) (List.finRange n) := by
      have h1 := hperm.map (fun p ↦ (ofLex p).2)
      simpa [List.map_map, Function.comp_def] using h1
    have hsurj : Function.Surjective ord := by
      intro j
      have hj : j ∈ sorted.map (fun p ↦ (ofLex p).2) := hmap.symm.subset (List.mem_finRange j)
      rcases List.mem_map.mp hj with ⟨p, hp_mem, rfl⟩
      obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.mp hp_mem
      exact ⟨⟨k, by omega⟩, rfl⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hord_mono : ∀ k : ℕ, (hk : k + 1 < n) →
      (r (ord ⟨k, by omega⟩)).pos ≤ (r (ord ⟨k + 1, hk⟩)).pos := by
    intro k hk
    rw [← hpair_pos ⟨k, by omega⟩, ← hpair_pos ⟨k + 1, hk⟩]
    have hpw : sorted.Pairwise (· ≤ ·) := hsorted
    have hle := List.pairwise_iff_get.mp hpw ⟨k, by omega⟩ ⟨k + 1, by omega⟩
      (by simp [Fin.lt_def])
    exact Prod.Lex.le_iff.mp hle |>.elim (fun h ↦ h.le) (fun h ↦ h.1.le)
  set d := Nat.clog 2 (n + 2)
  set initKeys : ℕ → WithTop ℝ := fun idx ↦
    if h : idx < n + 2 then
      if h0 : idx = 0 then ⊤
      else if hn' : idx ≤ n then
        if h1 : idx = 1 then
          meetFrontKey 0 0 0 (nodePos r ord ⟨idx, h⟩) (nodeSpeed r ord ⟨idx, h⟩)
        else
          meetSameDirKey (nodePos r ord ⟨idx - 1, by omega⟩) (nodeSpeed r ord ⟨idx - 1, by omega⟩)
            (nodePos r ord ⟨idx, h⟩) (nodeSpeed r ord ⟨idx, h⟩)
      else ⊤
    else ⊤
  set st0 : PonyOfflineState n d := {
    leftOf := fun u ↦ if h : u.val = 0 then none else some ⟨u.val - 1, by omega⟩
    rightOf := fun u ↦ if h : u.val + 1 < n + 2 then some ⟨u.val + 1, h⟩ else none
    front := ⟨0, by omega⟩, frontMeet := 0, frontPos := 0
    pq := (TourneyTree.initM d 0 initKeys).ret }
  set act0 : List (Fin (n + 2)) := List.finRange (n + 2)
  apply ponyOfflineLoop_correct r hn hpos ord (n + 1) st0 act0 0 _
    (by simp [act0])
  refine {
    d_eq := rfl, ord_bij := hord_bij, tCur_nn := le_rfl
    frontMeet_nn := le_rfl, frontMeet_le := le_rfl, frontPos_nn := le_rfl
    front_not_dst := by simp [st0]
    front_pos_eq := fun _ ↦ ⟨rfl, rfl⟩
    front_on_front := by simp [st0, nodeTraj, ponyFront_zero_eq r hn hpos]
    front_le_one := by simp [st0, nodeTraj]
    front_met_pony := fun h0 ↦ False.elim (h0 rfl)
    act_len := by simp [act0]
    act_head := by simp [act0, st0]
    act_last := by simp [act0]
    act_linked := ⟨List.nodup_finRange _, fun k hk ↦ by
      simp only [act0, List.length_finRange] at hk
      simp [act0, st0, hk]⟩
    act_no_src_tail := fun k hk hkp ↦ by simp [act0]; omega
    act_order := fun k hk ↦ by
      simp only [act0, List.length_finRange] at hk
      simp only [act0, List.get_finRange, Fin.cast_mk]
      have hne1 : (⟨k + 1, hk⟩ : Fin (n + 2)) ≠ st0.front := by
        intro h; exact Nat.succ_ne_zero k (congrArg Fin.val h)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [nodeTraj, st0, hne1, ↓reduceIte, sub_self, mul_zero, add_zero, sub_zero]
        have h1le : (1 : ℕ) ≤ n := by omega
        simp [nodePos, h1le, hpos]
      · have hne0 : (⟨k, by omega⟩ : Fin (n + 2)) ≠ st0.front := by
          intro h; exact hk0 (congrArg Fin.val h)
        simp only [nodeTraj, hne0, hne1, ↓reduceIte, mul_zero, sub_zero]
        by_cases hkn : k + 1 ≤ n
        · have hk_le : k ≤ n := by omega
          simp only [nodePos, hk0, hk_le, Nat.succ_ne_zero, hkn, ↓reduceDIte]
          have h1 := hord_mono (k - 1) (by omega)
          have hidx : k - 1 + 1 = k := by omega
          simpa only [hidx, Nat.add_sub_cancel] using h1
        · have hkeq : k = n := by omega
          subst hkeq
          simp [nodePos, hk0, hle1]
    pq_valid := by
      refine TourneyTree.valid_congr (TourneyTree.initM_valid d 0 initKeys) fun idx _ _ ↦ ?_
      by_cases hlt : idx < n + 2
      · by_cases h0 : idx = 0
        · simp [initKeys, h0, st0]
        · by_cases hle : idx ≤ n
          · by_cases h1 : idx = 1
            · subst h1
              simp [initKeys, hlt, hle, st0, pairKey, nodeSpeed, act0]
            · have hsub0 : idx - 1 ≠ 0 := by omega
              simp [initKeys, hlt, h0, hle, h1, st0, pairKey, act0, hsub0]
          · have hidx_eq : idx = n + 1 := by omega
            subst hidx_eq
            have hv_pos : 0 < nodeSpeed r ord ⟨n, by omega⟩ := by
              simp only [nodeSpeed, Nat.ne_of_gt hn, le_rfl, ↓reduceDIte]
              exact (r _).speed_pos
            have hv_dst : nodeSpeed r ord ⟨n + 1, by omega⟩ = 0 := by simp [nodeSpeed]
            have hnot_lt :
                ¬(nodeSpeed r ord ⟨n, by omega⟩ < nodeSpeed r ord ⟨n + 1, by omega⟩) := by
              rw [hv_dst]; linarith
            have hn0 : n ≠ 0 := Nat.ne_of_gt hn
            simp [initKeys, hlt, st0, pairKey, act0, hn0, meetSameDirKey, hnot_lt]
      · simp [initKeys, hlt]
    dominated := fun j ↦ by
      obtain ⟨k, hk⟩ := hord_bij.2 j
      refine Or.inl ⟨⟨k.val + 1, by omega⟩, List.mem_finRange _, ?_, by dsimp only; omega, ?_, ?_⟩
      · intro h; exact Nat.succ_ne_zero k.val (congrArg Fin.val h)
      · simp [nodeSpeed, show k.val + 1 ≤ n by omega, hk]
      · have hne : (⟨k.val + 1, by omega⟩ : Fin (n + 2)) ≠ st0.front := by
          intro h; exact Nat.succ_ne_zero k.val (congrArg Fin.val h)
        simp [nodeTraj, hne, nodePos, show k.val + 1 ≤ n by omega, hk] }

/-- **Theorem 2.2 (`thm:pony_offline`, `main.tex:312`)**: Algorithm 2 computes the exact optimal
Pony Express delivery time `optPonyExpress r` in `O(n log n)` elementary operations. -/
theorem thm_pony_offline {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnUnitInterval r) :
    (ponyOfflineAlg r).ret = optPonyExpress r ∧
    (ponyOfflineAlg r).time ≤ 10 * (n + 2) * (Nat.clog 2 (n + 2) + 1) :=
  ⟨thm_pony_offline_correct r hn hi, thm_pony_offline_time r⟩

/-! ### Formalization Note Witness: Line 381 Pseudocode Discrepancy -/

/-- Literal meeting-time update formula printed at `main.tex:381` in the `else` branch of
Algorithm 2 (`r.left.v > r.v`), using `(r.p, r.meet, r.v)` instead of `(r.left.p, r.left.meet,
r.left.v)` when updating `r.right` (`dst` at position `1`, speed `0`). -/
noncomputable def ponyOfflineLine381Literal (r₁ r₂ : Robot) : ℝ :=
  let tMeet := (r₂.pos - r₁.pos) / (r₁.speed + r₂.speed)
  (1 - r₂.pos + 2 * tMeet * r₂.speed) / r₂.speed

/-- Concrete 2-robot counterexample witnessing that the literal formula at `main.tex:381` gives
`5 / 6` on `r₁ = (0, 2)`, `r₂ = (1 / 2, 1)`, whereas the true optimal Pony Express delivery time
is `1 / 2`. -/
theorem alg_pony_offline_line381_discrepancy :
    let r₁ : Robot := ⟨0, 2, by norm_num⟩
    let r₂ : Robot := ⟨1 / 2, 1, by norm_num⟩
    let r : Fin 2 → Robot := ![r₁, r₂]
    OnUnitInterval r ∧ DistinctPos r ∧
    optPonyExpress r = 1 / 2 ∧
    ponyOfflineLine381Literal r₁ r₂ = 5 / 6 ∧
    ponyOfflineLine381Literal r₁ r₂ ≠ optPonyExpress r := by
  intro r₁ r₂ r
  have hi : OnUnitInterval r := by
    rw [onUnitInterval_iff]; intro i; fin_cases i <;> norm_num [r, r₁, r₂]
  have hd : DistinctPos r := by
    rw [distinctPos_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r, r₁, r₂]
  have hopt : optPonyExpress r = 1 / 2 := by
    apply le_antisymm
    · obtain ⟨s, hd0⟩ := exists_solo_delivery r ⟨0, by omega⟩ 1
      have hle := optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hd0.nonneg_time, hd0⟩)
      simpa [r, r₁] using hle
    · apply le_optPonyExpress (by omega : 0 < 2)
      intro s T hs
      have hms : maxSpeed r (by omega) = 2 := by
        apply le_antisymm
        · obtain ⟨i, hi_sp⟩ := exists_maxSpeed r (by omega)
          rw [← hi_sp]; fin_cases i <;> norm_num [r, r₁, r₂]
        · simpa [r, r₁] using le_maxSpeed r (by omega) ⟨0, by omega⟩
      have h1 := delivered_time_ge_div_maxSpeed (by omega : 0 < 2) (solvesPonyExpress_iff.mp hs).2
      rw [abs_one, hms] at h1
      exact h1
  have hlit : ponyOfflineLine381Literal r₁ r₂ = 5 / 6 := by
    unfold ponyOfflineLine381Literal; norm_num [r₁, r₂]
  exact ⟨hi, hd, hopt, hlit, by linarith⟩

end Papers.arxiv_2105_03545
