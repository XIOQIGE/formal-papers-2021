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

public import Papers.arxiv_2105_03545.BroadcastFronts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 Tier-Grouped `O(n)` Monotone-Stack Half-Broadcast Front (Core)

This module defines the `O(n)` tier-grouped monotone-stack Half-Broadcast front (`hbFrontStackM`),
proves its linear `≤ 3 * ord.length` runtime via an exact potential function, and establishes the
core convex-chain (`HBChainInv`), soundness (`HBStackSound`), and single-query (`meetRight_spec`,
`meetLeft_spec`, `processTierRM_spec`) invariants. The inductive tier-by-tier completeness and
soundness theorems (`hbFrontStackM_sound`, `hbFrontStackM_complete`) live in
`BroadcastStackProof.lean`.

## Main definitions

- `HBSeg`, `evalHBSeg`, `hbOrder`: active rightward-ray segments and total transitive tier ordering
  (increasing speed, decreasing initial position).
- `popRightM`, `popLeftM`, `meetRight`, `meetLeft`, `processTierRM`, `processTierM`, `takeTierM`,
  `hbFrontLoopM`, `hbFrontStackM`: tier-grouped `O(n)` monotone-stack Half-Broadcast front in
  `Cslib.Algorithms.Lean.TimeM ℕ`.
- `HBChainInv`, `HBStackSound`, `HBStackDom`: structural, soundness, and dominance invariants.

## Main results

- `hbOrder_total`, `hbOrder_trans`: totality and transitivity of `hbOrder`.
- `hbFrontStackM_time`: amortized `≤ 3 * ord.length` runtime of `hbFrontStackM`.
- `meetRight_spec`, `meetLeft_spec`, `processTierRM_spec`, `stackSound_push_right`,
  `stackSound_push_left`: exact geometry, chain extension, dominance, and plan-construction lemmas.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-! ### Part 1: Tier-Grouped `O(n)` Monotone-Stack Half-Broadcast Front -/

/-- One active rightward ray `(tS, mS, vel)` on the convex Half-Broadcast upper envelope, together
with the list `chain` of robot indices (`Fin.val`) realizing the ray. -/
@[ext]
structure HBSeg where
  /-- Start time of the ray (`≥ 0`). -/
  tS : ℝ
  /-- Start position of the ray (`≥ 0`). -/
  mS : ℝ
  /-- Speed (slope) of the ray (`> 0`). -/
  vel : ℝ
  /-- Robot index values (`Fin.val`) participating in the achieving Half-Broadcast chain. -/
  chain : List ℕ := []

/-- Evaluate a Half-Broadcast ray segment `s` at time `t`. -/
def evalHBSeg (s : HBSeg) (t : ℝ) : ℝ :=
  s.mS + s.vel * (t - s.tS)

/-- Formula for `evalHBSeg`. -/
theorem evalHBSeg_eq (s : HBSeg) (t : ℝ) : evalHBSeg s t = s.mS + s.vel * (t - s.tS) := by
  rw [evalHBSeg]

/-- Total transitive comparator sorting robots by increasing speed and decreasing position within
each equal-speed tier. -/
noncomputable def hbOrder {n : ℕ} (r : Fin n → Robot) (a b : Fin n) : Bool :=
  decide ((r a).speed < (r b).speed ∨ ((r a).speed = (r b).speed ∧ (r b).pos ≤ (r a).pos))

/-- Logical characterization of `hbOrder`. -/
theorem hbOrder_eq_true {n : ℕ} (r : Fin n → Robot) (a b : Fin n) :
    hbOrder r a b = true ↔
      (r a).speed < (r b).speed ∨ ((r a).speed = (r b).speed ∧ (r b).pos ≤ (r a).pos) := by
  simp [hbOrder]

/-- `hbOrder` is total. -/
theorem hbOrder_total {n : ℕ} (r : Fin n → Robot) (a b : Fin n) :
    hbOrder r a b = true ∨ hbOrder r b a = true := by
  simp only [hbOrder, decide_eq_true_eq]
  rcases lt_trichotomy (r a).speed (r b).speed with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (r b).pos (r a).pos with hp | hp
    · exact Or.inl (Or.inr ⟨heq, hp⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hp⟩)
  · exact Or.inr (Or.inl hgt)

/-- `hbOrder` is transitive. -/
theorem hbOrder_trans {n : ℕ} (r : Fin n → Robot) (a b c : Fin n) :
    hbOrder r a b = true → hbOrder r b c = true → hbOrder r a c = true := by
  simp only [hbOrder, decide_eq_true_eq]
  rintro (h1 | ⟨he1, hp1⟩) (h2 | ⟨he2, hp2⟩)
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, le_trans hp2 hp1⟩

/-- Pop segments from the Half-Broadcast stack dominated by a right-side robot `(p, v)` moving left
from `p ≥ 0` at speed `v > 0`. -/
noncomputable def popRightM (p v : ℝ) : List HBSeg → TimeM ℕ (List HBSeg)
  | [] => pure []
  | s :: rest =>
    TimeM.tick 1 >>= fun _ ↦
    if p - v * s.tS ≤ s.mS then popRightM p v rest else pure (s :: rest)

/-- Pop segments from the Half-Broadcast stack dominated by a left-side robot `(p, v)` moving right
from `p < 0` at speed `v > 0`. -/
noncomputable def popLeftM (p v : ℝ) : List HBSeg → TimeM ℕ (List HBSeg)
  | [] => pure []
  | s :: rest =>
    TimeM.tick 1 >>= fun _ ↦
    if s.mS ≤ p + v * s.tS then popLeftM p v rest else pure (s :: rest)

/-- Compute the meeting point `(tM, mM)` of a right-side robot `(p, v)` (`p ≥ 0`) with the top of
the already-popped stack `st`. -/
noncomputable def meetRight (p v : ℝ) (st : List HBSeg) : ℝ × ℝ :=
  match st with
  | [] => (p / v, 0)
  | s :: _ =>
    let tm := (p - s.mS + s.vel * s.tS) / (v + s.vel)
    (tm, s.mS + s.vel * (tm - s.tS))

/-- `meetRight` on an empty stack meets the origin at `(p / v, 0)`. -/
theorem meetRight_nil (p v : ℝ) : meetRight p v [] = (p / v, 0) := by
  rw [meetRight]

/-- `meetRight` on a nonempty stack meets the top segment's ray. -/
theorem meetRight_cons_snd (p v : ℝ) (s : HBSeg) (tl : List HBSeg) :
    (meetRight p v (s :: tl)).2 = evalHBSeg s (meetRight p v (s :: tl)).1 := by
  rw [meetRight, evalHBSeg]

/-- Compute the overtake point `(tM, mM)` of a left-side robot `(p, v)` (`p < 0`) with the top of
the already-popped stack `st`. -/
noncomputable def meetLeft (p v : ℝ) (st : List HBSeg) : ℝ × ℝ :=
  match st with
  | [] => (-p / v, 0)
  | s :: _ =>
    let tm := (s.mS - s.vel * s.tS - p) / (v - s.vel)
    (tm, p + v * tm)

/-- Chain of robot index values stored at the top of a Half-Broadcast stack (empty if `st = []`). -/
def stackChain (st : List HBSeg) : List ℕ :=
  match st with
  | [] => []
  | s :: _ => s.chain

/-- `stackChain` of an empty stack is empty. -/
@[simp]
theorem stackChain_nil : stackChain [] = [] := by rw [stackChain]

/-- `stackChain` of a nonempty stack is the head segment's chain. -/
@[simp]
theorem stackChain_cons (s : HBSeg) (tl : List HBSeg) : stackChain (s :: tl) = s.chain := by
  rw [stackChain]

/-- Process all right-side robots `tierR` in one equal-speed tier (ordered by decreasing `pos`),
returning the popped stack, every `(w, (tW, mW), ch)` triple, and the last (smallest-`pos`) triple.
-/
noncomputable def processTierRM {n : ℕ} (r : Fin n → Robot) :
    List (Fin n) → List HBSeg →
      TimeM ℕ (List HBSeg × List (Fin n × (ℝ × ℝ) × List ℕ) ×
        Option (Fin n × (ℝ × ℝ) × List ℕ))
  | [], st => pure (st, [], none)
  | w :: ws, st =>
    popRightM (r w).pos (r w).speed st >>= fun st' ↦
    let pt := meetRight (r w).pos (r w).speed st'
    let ch := stackChain st'
    processTierRM r ws st' >>= fun (stFin, res, lastOpt) ↦
    pure (stFin, (w, pt, ch) :: res,
      match lastOpt with | some p => some p | none => some (w, pt, ch))

/-- Process one complete equal-speed tier `(v, tierR, tierL)` on top of stack `st`, pushing at most
one winning speed-`v` ray onto the stack. -/
noncomputable def processTierM {n : ℕ} (r : Fin n → Robot) (v : ℝ)
    (tierR tierL : List (Fin n)) (st : List HBSeg) :
    TimeM ℕ (List HBSeg × List (Fin n × (ℝ × ℝ) × List ℕ)) :=
  processTierRM r tierR st >>= fun (stR, resR, lastROpt) ↦
  match tierL with
  | [] =>
    match lastROpt with
    | none => pure (stR, resR)
    | some (wLast, (tR, mR), chR) =>
      pure ({ tS := tR, mS := mR, vel := v, chain := wLast.val :: chR } :: stR, resR)
  | l :: _ =>
    let pl := (r l).pos
    match lastROpt with
    | none =>
      popLeftM pl v stR >>= fun stL ↦
      let (tL, mL) := meetLeft pl v stL
      pure ({ tS := tL, mS := mL, vel := v, chain := l.val :: stackChain stL } :: stL, resR)
    | some (wLast, (tR, mR), chR) =>
      if pl ≤ mR - v * tR then
        pure ({ tS := tR, mS := mR, vel := v, chain := wLast.val :: chR } :: stR, resR)
      else
        popLeftM pl v stR >>= fun stL ↦
        let (tL, mL) := meetLeft pl v stL
        pure ({ tS := tL, mS := mL, vel := v, chain := l.val :: stackChain stL } :: stL, resR)

/-- Return value of `processTierM` in terms of `processTierRM` and `popLeftM`. -/
theorem processTierM_ret {n : ℕ} (r : Fin n → Robot) (v : ℝ)
    (tierR tierL : List (Fin n)) (st : List HBSeg) :
    (processTierM r v tierR tierL st).ret =
      let (stR, resR, lastROpt) := (processTierRM r tierR st).ret
      match tierL with
      | [] =>
        match lastROpt with
        | none => (stR, resR)
        | some (wLast, (tR, mR), chR) =>
          ({ tS := tR, mS := mR, vel := v, chain := wLast.val :: chR } :: stR, resR)
      | l :: _ =>
        let pl := (r l).pos
        match lastROpt with
        | none =>
          let stL := (popLeftM pl v stR).ret
          let (tL, mL) := meetLeft pl v stL
          ({ tS := tL, mS := mL, vel := v, chain := l.val :: stackChain stL } :: stL, resR)
        | some (wLast, (tR, mR), chR) =>
          if pl ≤ mR - v * tR then
            ({ tS := tR, mS := mR, vel := v, chain := wLast.val :: chR } :: stR, resR)
          else
            let stL := (popLeftM pl v stR).ret
            let (tL, mL) := meetLeft pl v stL
            ({ tS := tL, mS := mL, vel := v, chain := l.val :: stackChain stL } :: stL, resR) := by
  unfold processTierM
  rcases h : (processTierRM r tierR st).ret with ⟨stR, resR, lastROpt⟩
  cases tierL with
  | nil =>
    cases lastROpt <;> simp [h]
  | cons l ls =>
    cases lastROpt with
    | none => simp [h]
    | some p =>
      rcases p with ⟨wLast, pt, chR⟩
      by_cases hc : (r l).pos ≤ pt.2 - v * pt.1 <;> simp [h, hc]

/-- Peel off the prefix of `ord` having speed equal to `v`, partitioning it into `(tierR, tierL)`
preserving relative order. -/
noncomputable def takeTierM {n : ℕ} (r : Fin n → Robot) (v : ℝ) :
    List (Fin n) → TimeM ℕ (List (Fin n) × List (Fin n) × List (Fin n))
  | [] => pure ([], [], [])
  | i :: rest =>
    if (r i).speed = v then
      TimeM.tick 1 >>= fun _ ↦
      takeTierM r v rest >>= fun (tR, tL, rem) ↦
      if 0 ≤ (r i).pos then pure (i :: tR, tL, rem) else pure (tR, i :: tL, rem)
    else
      pure ([], [], i :: rest)

/-- Return value of `takeTierM` on `[]`. -/
theorem takeTierM_ret_nil {n : ℕ} (r : Fin n → Robot) (v : ℝ) :
    (takeTierM r v []).ret = ([], [], []) := by
  simp [takeTierM]

/-- Return value of `takeTierM` on `i :: rest`. -/
theorem takeTierM_ret_cons {n : ℕ} (r : Fin n → Robot) (v : ℝ) (i : Fin n) (rest : List (Fin n)) :
    (takeTierM r v (i :: rest)).ret =
      if (r i).speed = v then
        let (tR, tL, rem) := (takeTierM r v rest).ret
        if 0 ≤ (r i).pos then (i :: tR, tL, rem) else (tR, i :: tL, rem)
      else ([], [], i :: rest) := by
  conv_lhs => unfold takeTierM
  by_cases hv : (r i).speed = v
  · rcases h : (takeTierM r v rest).ret with ⟨tR, tL, rem⟩
    by_cases hp : 0 ≤ (r i).pos <;> simp [hv, h, hp]
  · simp [hv]

/-- Exact length and runtime accounting for `takeTierM`. -/
theorem takeTierM_length {n : ℕ} (r : Fin n → Robot) (v : ℝ) (ord : List (Fin n)) :
    (takeTierM r v ord).ret.1.length + (takeTierM r v ord).ret.2.1.length +
      (takeTierM r v ord).ret.2.2.length = ord.length ∧
    (takeTierM r v ord).time =
      (takeTierM r v ord).ret.1.length + (takeTierM r v ord).ret.2.1.length := by
  induction ord with
  | nil => simp [takeTierM]
  | cons i rest ih =>
    unfold takeTierM
    by_cases hv : (r i).speed = v
    · rcases hret : (takeTierM r v rest).ret with ⟨tR, tL, rem⟩
      rw [hret] at ih
      dsimp only at ih
      simp only [hv, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, hret]
      by_cases hp : 0 ≤ (r i).pos
      · simp only [hp, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, List.length_cons]
        exact ⟨by omega, by omega⟩
      · simp only [hp, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, List.length_cons]
        exact ⟨by omega, by omega⟩
    · simp [hv]

/-- Recursive tier-by-tier monotone-stack loop over a list `ord` sorted by `hbOrder r`. -/
noncomputable def hbFrontLoopM {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n))
    (st : List HBSeg) : TimeM ℕ (List HBSeg × List (Fin n × (ℝ × ℝ) × List ℕ)) :=
  match ord with
  | [] => pure (st, [])
  | i :: rest =>
    let v := (r i).speed
    let tt := takeTierM r v rest
    let tierR := if 0 ≤ (r i).pos then i :: tt.ret.1 else tt.ret.1
    let tierL := if 0 ≤ (r i).pos then tt.ret.2.1 else i :: tt.ret.2.1
    TimeM.tick 1 >>= fun _ ↦
    tt >>= fun _ ↦
    processTierM r v tierR tierL st >>= fun (st', res1) ↦
    hbFrontLoopM r tt.ret.2.2 st' >>= fun (stFin, res2) ↦
    pure (stFin, res1 ++ res2)
termination_by ord.length
decreasing_by
  have h := (takeTierM_length r (r i).speed rest).1
  simp only [List.length_cons]
  omega

/-- Unfolding equation for `hbFrontLoopM` on `[]`. -/
theorem hbFrontLoopM_nil {n : ℕ} (r : Fin n → Robot) (st : List HBSeg) :
    hbFrontLoopM r [] st = pure (st, []) := by
  rw [hbFrontLoopM.eq_1]

/-- Unfolding equation for `hbFrontLoopM` on `i :: rest`. -/
theorem hbFrontLoopM_cons {n : ℕ} (r : Fin n → Robot) (i : Fin n) (rest : List (Fin n))
    (st : List HBSeg) :
    hbFrontLoopM r (i :: rest) st =
      let v := (r i).speed
      let tt := takeTierM r v rest
      let tierR := if 0 ≤ (r i).pos then i :: tt.ret.1 else tt.ret.1
      let tierL := if 0 ≤ (r i).pos then tt.ret.2.1 else i :: tt.ret.2.1
      TimeM.tick 1 >>= fun _ ↦
      tt >>= fun _ ↦
      processTierM r v tierR tierL st >>= fun (st', res1) ↦
      hbFrontLoopM r tt.ret.2.2 st' >>= fun (stFin, res2) ↦
      pure (stFin, res1 ++ res2) := by
  rw [hbFrontLoopM.eq_2]

/-- `O(n)` tier-grouped monotone-stack Half-Broadcast front returning `(w, (tW, mW), ch)` for every
`w ∈ ord` with `0 ≤ (r w).pos`, where `ch` lists the robot indices (`Fin.val`) in `w`'s optimal
incoming chain. -/
noncomputable def hbFrontStackChainsM {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) :
    TimeM ℕ (List (Fin n × (ℝ × ℝ) × List ℕ)) :=
  hbFrontLoopM r ord [] >>= fun (_, res) ↦ pure res

/-- Return value of `hbFrontStackChainsM` in terms of `hbFrontLoopM`. -/
theorem hbFrontStackChainsM_ret {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) :
    (hbFrontStackChainsM r ord).ret = (hbFrontLoopM r ord []).ret.2 := by
  simp [hbFrontStackChainsM]

/-- `O(n)` tier-grouped monotone-stack Half-Broadcast front over a list `ord` sorted by
`hbOrder r`. Returns `(w, (tW, mW))` for every `w ∈ ord` with `0 ≤ (r w).pos`. -/
noncomputable def hbFrontStackM {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) :
    TimeM ℕ (List (Fin n × ℝ × ℝ)) :=
  hbFrontStackChainsM r ord >>= fun res ↦ pure (res.map fun p ↦ (p.1, p.2.1))

/-- Return value of `hbFrontStackM` in terms of `hbFrontStackChainsM`. -/
theorem hbFrontStackM_ret {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) :
    (hbFrontStackM r ord).ret = (hbFrontStackChainsM r ord).ret.map fun p ↦ (p.1, p.2.1) := by
  simp [hbFrontStackM]

/-! ### Part 2: Amortized `O(n)` Potential Analysis of `hbFrontStackM` -/

private theorem popRightM_time (p v : ℝ) (st : List HBSeg) :
    (popRightM p v st).time + (popRightM p v st).ret.length ≤ st.length + 1 := by
  induction st with
  | nil => simp [popRightM]
  | cons s rest ih =>
    unfold popRightM
    by_cases h : p - v * s.tS ≤ s.mS
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
      omega
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      omega

private theorem popLeftM_time (p v : ℝ) (st : List HBSeg) :
    (popLeftM p v st).time + (popLeftM p v st).ret.length ≤ st.length + 1 := by
  induction st with
  | nil => simp [popLeftM]
  | cons s rest ih =>
    unfold popLeftM
    by_cases h : s.mS ≤ p + v * s.tS
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
      omega
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      omega

private theorem processTierRM_time {n : ℕ} (r : Fin n → Robot) (tierR : List (Fin n))
    (st : List HBSeg) :
    (processTierRM r tierR st).time + (processTierRM r tierR st).ret.1.length ≤
      st.length + tierR.length := by
  induction tierR generalizing st with
  | nil => simp [processTierRM]
  | cons w ws ih =>
    simp only [processTierRM, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      List.length_cons]
    have h1 := popRightM_time (r w).pos (r w).speed st
    have h2 := ih (popRightM (r w).pos (r w).speed st).ret
    omega

private theorem processTierM_time {n : ℕ} (r : Fin n → Robot) (v : ℝ)
    (tierR tierL : List (Fin n)) (st : List HBSeg) :
    (processTierM r v tierR tierL st).time + (processTierM r v tierR tierL st).ret.1.length ≤
      st.length + 2 * (tierR.length + tierL.length) := by
  unfold processTierM
  have hR := processTierRM_time r tierR st
  cases tierL with
  | nil =>
    cases hopt : (processTierRM r tierR st).ret.2.2 with
    | none =>
      simp only [hopt, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
        List.length_nil]
      omega
    | some pt =>
      have hne : tierR ≠ [] := by rintro rfl; simp [processTierRM] at hopt
      have hpos : 1 ≤ tierR.length := List.length_pos_of_ne_nil hne
      simp only [hopt, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
        List.length_cons, List.length_nil]
      omega
  | cons l ls =>
    cases hopt : (processTierRM r tierR st).ret.2.2 with
    | none =>
      have hL := popLeftM_time (r l).pos v (processTierRM r tierR st).ret.1
      simp only [hopt, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
        List.length_cons]
      omega
    | some p =>
      rcases p with ⟨wLast, pt, chR⟩
      by_cases hcmp : (r l).pos ≤ pt.2 - v * pt.1
      · simp only [hopt, hcmp, ↓reduceIte, TimeM.time_bind, TimeM.time_pure,
          TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        omega
      · have hL := popLeftM_time (r l).pos v (processTierRM r tierR st).ret.1
        simp only [hopt, hcmp, ↓reduceIte, TimeM.time_bind, TimeM.time_pure,
          TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        omega

private theorem hbFrontLoopM_time {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n))
    (st : List HBSeg) :
    (hbFrontLoopM r ord st).time + (hbFrontLoopM r ord st).ret.1.length ≤
      st.length + 3 * ord.length := by
  induction hlen : ord.length using Nat.strong_induction_on generalizing ord st with
  | ind k ih =>
    cases ord with
    | nil => simp [hbFrontLoopM_nil]
    | cons i rest =>
      rw [hbFrontLoopM_cons]
      have htt := takeTierM_length r (r i).speed rest
      set tt := takeTierM r (r i).speed rest
      set tierR := if 0 ≤ (r i).pos then i :: tt.ret.1 else tt.ret.1
      set tierL := if 0 ≤ (r i).pos then tt.ret.2.1 else i :: tt.ret.2.1
      have htierLen : tierR.length + tierL.length = tt.ret.1.length + tt.ret.2.1.length + 1 := by
        by_cases hp : 0 ≤ (r i).pos <;> simp [tierR, tierL, hp] <;> omega
      have hremLt : tt.ret.2.2.length < k := by
        simp only [List.length_cons] at hlen; omega
      have hP := processTierM_time r (r i).speed tierR tierL st
      have hRec := ih tt.ret.2.2.length hremLt tt.ret.2.2
        (processTierM r (r i).speed tierR tierL st).ret.1 rfl
      dsimp only [tt, tierR, tierL] at htt htierLen hP hRec
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons] at hlen ⊢
      omega

/-- `hbFrontStackChainsM` runs in linear time (`≤ 3 * ord.length` ticks). -/
theorem hbFrontStackChainsM_time {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) :
    (hbFrontStackChainsM r ord).time ≤ 3 * ord.length := by
  have h := hbFrontLoopM_time r ord []
  simp only [hbFrontStackChainsM, TimeM.time_bind, TimeM.time_pure, List.length_nil] at h ⊢
  omega

/-- `hbFrontStackM` runs in linear time (`≤ 3 * ord.length` ticks). -/
theorem hbFrontStackM_time {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) :
    (hbFrontStackM r ord).time ≤ 3 * ord.length := by
  have h := hbFrontStackChainsM_time r ord
  simp only [hbFrontStackM, TimeM.time_bind, TimeM.time_pure]
  omega

/-! ### Part 3: Convex-Chain Invariant and Single-Query Specifications -/

/-- Convex monotone-chain invariant on the stack (top = fastest, bottom = slowest with `mS = 0`). -/
inductive HBChainInv : List HBSeg → Prop
  | nil : HBChainInv []
  | single (s : HBSeg) (hv : 0 < s.vel) (ht : 0 ≤ s.tS) (hm : s.mS = 0) : HBChainInv [s]
  | cons (s top : HBSeg) (rest : List HBSeg) (hrest : HBChainInv (top :: rest))
      (hv : top.vel < s.vel) (ht : top.tS ≤ s.tS) (hm : s.mS = evalHBSeg top s.tS) :
      HBChainInv (s :: top :: rest)

/-- Tail of a convex stack chain satisfies `HBChainInv`. -/
theorem HBChainInv.tail {s : HBSeg} {rest : List HBSeg} (h : HBChainInv (s :: rest)) :
    HBChainInv rest := by
  cases h with
  | single => exact .nil
  | cons _ _ _ hrest => exact hrest

/-- Replacing the `chain` metadata on the head segment preserves `HBChainInv`. -/
theorem HBChainInv.replace_chain {s : HBSeg} {rest : List HBSeg} (h : HBChainInv (s :: rest))
    (ch : List ℕ) : HBChainInv ({ s with chain := ch } :: rest) := by
  cases h with
  | single _ hv ht hm => exact .single _ hv ht hm
  | cons _ top tl hrest hv ht hm => exact .cons _ top tl hrest hv ht hm

/-- Every suffix of a convex stack chain satisfies `HBChainInv`. -/
theorem HBChainInv.suffix {a b : List HBSeg} (h : HBChainInv (a ++ b)) : HBChainInv b := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact ih h.tail

/-- Every segment in `HBChainInv` has positive velocity. -/
theorem HBChainInv.vel_pos {st : List HBSeg} (h : HBChainInv st) :
    ∀ s ∈ st, 0 < s.vel := by
  induction h with
  | nil => intro _ hm; cases hm
  | single s hv _ _ => intro x hx; rw [List.mem_singleton.mp hx]; exact hv
  | cons s top rest _ hv _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact lt_trans (ih top List.mem_cons_self) hv
    · exact ih x hx'

/-- Every segment in `HBChainInv` has nonnegative start time. -/
theorem HBChainInv.tS_nonneg {st : List HBSeg} (h : HBChainInv st) :
    ∀ s ∈ st, 0 ≤ s.tS := by
  induction h with
  | nil => intro _ hm; cases hm
  | single s _ ht _ => intro x hx; rw [List.mem_singleton.mp hx]; exact ht
  | cons s top rest _ _ ht _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_trans (ih top List.mem_cons_self) ht
    · exact ih x hx'

/-- Every segment in `HBChainInv` has nonnegative start position. -/
theorem HBChainInv.mS_nonneg {st : List HBSeg} (h : HBChainInv st) :
    ∀ s ∈ st, 0 ≤ s.mS := by
  induction h with
  | nil => intro _ hm; cases hm
  | single s _ _ hm => intro x hx; rw [List.mem_singleton.mp hx, hm]
  | cons s top rest hrest _ ht hm ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hm, evalHBSeg]
      have h1 := ih top List.mem_cons_self
      have h2 := hrest.vel_pos top List.mem_cons_self
      nlinarith
    · exact ih x hx'

/-- Start times decrease weakly down the stack. -/
theorem HBChainInv.tS_ge_of_mem {s : HBSeg} {rest : List HBSeg} (h : HBChainInv (s :: rest)) :
    ∀ x ∈ rest, x.tS ≤ s.tS := by
  induction rest generalizing s with
  | nil => intro _ hm; cases hm
  | cons top tail ih =>
    cases h with
    | cons _ _ _ hrest _ ht _ =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ht
      · exact le_trans (ih hrest x hx') ht

/-- The bottom segment of any nonempty `HBChainInv` starts at position `0`. -/
theorem HBChainInv.last_mS_eq_zero {st : List HBSeg} (h : HBChainInv st) (hne : st ≠ []) :
    (st.getLast hne).mS = 0 := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | single s _ _ hm => simpa using hm
  | cons _ top rest _ _ _ _ ih =>
    simp only [List.getLast_cons (List.cons_ne_nil top rest)]
    exact ih (List.cons_ne_nil top rest)

/-- The bottom segment has the earliest start time in the stack. -/
theorem HBChainInv.last_tS_le {st : List HBSeg} (h : HBChainInv st) (hne : st ≠ []) :
    ∀ x ∈ st, (st.getLast hne).tS ≤ x.tS := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | single s _ _ _ => intro x hx; simp only [List.getLast_singleton]; rw [List.mem_singleton.mp hx]
  | cons s top rest _ _ ht _ ih =>
    simp only [List.getLast_cons (List.cons_ne_nil top rest)]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_trans (ih (List.cons_ne_nil top rest) top List.mem_cons_self) ht
    · exact ih (List.cons_ne_nil top rest) x hx'

/-- Before `s.tS`, the lower segment `top` dominates `s`. -/
theorem HBChainInv.eval_ge_of_le_tS {s top : HBSeg} {rest : List HBSeg}
    (h : HBChainInv (s :: top :: rest)) {t : ℝ} (ht : t ≤ s.tS) :
    evalHBSeg s t ≤ evalHBSeg top t := by
  cases h with
  | cons _ _ _ _ hv _ hm => simp only [evalHBSeg, hm]; nlinarith

/-- After `s.tS`, the faster segment `s` dominates `top`. -/
theorem HBChainInv.eval_le_of_tS_le {s top : HBSeg} {rest : List HBSeg}
    (h : HBChainInv (s :: top :: rest)) {t : ℝ} (ht : s.tS ≤ t) :
    evalHBSeg top t ≤ evalHBSeg s t := by
  cases h with
  | cons _ _ _ _ hv _ hm => simp only [evalHBSeg, hm]; nlinarith

/-- After `top.tS`, `top` dominates all segments below it in the stack. -/
theorem HBChainInv.eval_le_head_of_tS_le {top : HBSeg} {rest : List HBSeg}
    (h : HBChainInv (top :: rest)) {t : ℝ} (ht : top.tS ≤ t) :
    ∀ x ∈ top :: rest, evalHBSeg x t ≤ evalHBSeg top t := by
  induction rest generalizing top with
  | nil => intro x hx; rw [List.mem_singleton.mp hx]
  | cons nxt tl ih =>
    cases h with
    | cons _ _ _ hrest hv ht0 hm =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact le_trans (ih hrest (le_trans ht0 ht) x hx')
          (HBChainInv.eval_le_of_tS_le (.cons top nxt tl hrest hv ht0 hm) ht)

/-- When `t` is at or before every start time in `popped`, `top` dominates every segment in
`popped` at `t`. -/
theorem HBChainInv.popped_le_head {popped : List HBSeg} {top : HBSeg} {rest : List HBSeg}
    (h : HBChainInv (popped ++ top :: rest)) {t : ℝ} (ht : ∀ s ∈ popped, t ≤ s.tS) :
    ∀ s ∈ popped, evalHBSeg s t ≤ evalHBSeg top t := by
  induction popped with
  | nil => intro _ hm; cases hm
  | cons s p' ih =>
    intro x hx
    cases p' with
    | nil =>
      rw [List.mem_singleton.mp hx]
      exact HBChainInv.eval_ge_of_le_tS h (ht s List.mem_cons_self)
    | cons s' p'' =>
      have h1 := HBChainInv.eval_ge_of_le_tS h (ht s List.mem_cons_self)
      have h2 := ih h.tail (fun y hy ↦ ht y (List.mem_cons_of_mem _ hy))
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans h1 (h2 s' List.mem_cons_self)
      · exact h2 x hx'

/-- At the bottom segment's start time, every segment in the stack evaluates to `≤ 0`. -/
theorem HBChainInv.eval_le_zero_at_last {st : List HBSeg} (h : HBChainInv st) (hne : st ≠ []) :
    ∀ s ∈ st, evalHBSeg s (st.getLast hne).tS ≤ 0 := by
  intro s hs
  have hch_eq : st = st.dropLast ++ [st.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hle : evalHBSeg s (st.getLast hne).tS ≤ evalHBSeg (st.getLast hne) (st.getLast hne).tS := by
    rcases List.mem_append.mp (hch_eq ▸ hs) with hdl | hlst
    · exact HBChainInv.popped_le_head (hch_eq ▸ h)
        (fun y hy ↦ h.last_tS_le hne y (hch_eq ▸ List.mem_append_left _ hy)) s hdl
    · rw [List.mem_singleton.mp hlst]
  have h0 : evalHBSeg (st.getLast hne) (st.getLast hne).tS = 0 := by
    simp only [evalHBSeg, sub_self, mul_zero, add_zero, h.last_mS_eq_zero hne]
  linarith

/-- Strictly before the bottom segment's start time, every segment evaluates to `< 0`. -/
theorem HBChainInv.eval_neg_of_lt_bot {st : List HBSeg} (h : HBChainInv st)
    (hne : st ≠ []) {t : ℝ} (hlt : t < (st.getLast hne).tS) :
    ∀ x ∈ st, evalHBSeg x t < 0 := by
  intro x hx
  have hv := h.vel_pos x hx
  have h0 := h.eval_le_zero_at_last hne x hx
  simp only [evalHBSeg] at h0 ⊢
  nlinarith

/-- For any speed `v` strictly above all stack velocities, `s.mS - v * s.tS` is maximized at the
bottom segment. -/
theorem HBChainInv.intercept_le_bot {st : List HBSeg} (h : HBChainInv st)
    (hne : st ≠ []) {v : ℝ} (hv : ∀ s ∈ st, s.vel < v) :
    ∀ s ∈ st, s.mS - v * s.tS ≤ -(v * (st.getLast hne).tS) := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | single s _ _ hm =>
    simp only [List.getLast_singleton]
    intro x hx; rw [List.mem_singleton.mp hx, hm]; linarith
  | cons s top rest _ _ ht hm ih =>
    simp only [List.getLast_cons (List.cons_ne_nil top rest)]
    have ih' := ih (List.cons_ne_nil top rest) (fun x hx ↦ hv x (List.mem_cons_of_mem _ hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · have htop := ih' top List.mem_cons_self
      have htop_v : top.vel < v := hv top (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hm, evalHBSeg]
      nlinarith
    · exact ih' x hx'

private theorem HBChainInv.tS_ge_of_mem_append {q : List HBSeg} {u : HBSeg} {tail : List HBSeg}
    (h : HBChainInv (q ++ u :: tail)) : ∀ x ∈ q, u.tS ≤ x.tS := by
  induction q with
  | nil => intro _ hm; cases hm
  | cons a qa ih =>
    rw [List.cons_append] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.tS_ge_of_mem u (List.mem_append_right _ List.mem_cons_self)
    · exact ih h.tail x hx'

/-- Every segment popped by `popRightM p v` above `top` starts at or after the meeting time with
`top`. -/
theorem HBChainInv.popped_right_tS_ge {popped : List HBSeg} {top : HBSeg} {tail : List HBSeg}
    (h : HBChainInv (popped ++ top :: tail)) {p v : ℝ} (hv : 0 < v)
    (hpop : ∀ x ∈ popped, p - v * x.tS ≤ x.mS) :
    ∀ x ∈ popped, (meetRight p v (top :: tail)).1 ≤ x.tS := by
  induction popped using List.reverseRecOn with
  | nil => intro _ hm; cases hm
  | append_singleton q u _ =>
    intro x hx
    have hq_eq : (q ++ [u]) ++ top :: tail = q ++ u :: top :: tail := by simp
    have hq_tail : HBChainInv (u :: top :: tail) := HBChainInv.suffix (hq_eq ▸ h)
    have hu_eq : u.mS = evalHBSeg top u.tS := by
      cases hq_tail with | cons _ _ _ _ _ _ hm => exact hm
    have hu_pop : p - v * u.tS ≤ u.mS := hpop u (List.mem_append_right _ List.mem_cons_self)
    have htop_vpos : 0 < top.vel := hq_tail.tail.vel_pos top List.mem_cons_self
    have hden : 0 < v + top.vel := by linarith
    have hu_ge : (meetRight p v (top :: tail)).1 ≤ u.tS := by
      rw [hu_eq, evalHBSeg] at hu_pop
      have h1 : (v + top.vel) * (meetRight p v (top :: tail)).1 =
          p - top.mS + top.vel * top.tS := by
        simp only [meetRight]; field_simp [hden.ne']
      nlinarith
    rcases List.mem_append.mp hx with hxq | hxu
    · exact le_trans hu_ge (HBChainInv.tS_ge_of_mem_append (hq_eq ▸ h) x hxq)
    · rw [List.mem_singleton.mp hxu]; exact hu_ge

/-- Every segment popped by `popLeftM p v` above `top` starts at or after the overtake time with
`top`. -/
theorem HBChainInv.popped_left_tS_ge {popped : List HBSeg} {top : HBSeg} {tail : List HBSeg}
    (h : HBChainInv (popped ++ top :: tail)) {p v : ℝ} (htop_v : top.vel < v)
    (hpop : ∀ x ∈ popped, x.mS ≤ p + v * x.tS) :
    ∀ x ∈ popped, (meetLeft p v (top :: tail)).1 ≤ x.tS := by
  induction popped using List.reverseRecOn with
  | nil => intro _ hm; cases hm
  | append_singleton q u _ =>
    intro x hx
    have hq_eq : (q ++ [u]) ++ top :: tail = q ++ u :: top :: tail := by simp
    have hq_tail : HBChainInv (u :: top :: tail) := HBChainInv.suffix (hq_eq ▸ h)
    have hu_eq : u.mS = evalHBSeg top u.tS := by
      cases hq_tail with | cons _ _ _ _ _ _ hm => exact hm
    have hu_pop : u.mS ≤ p + v * u.tS := hpop u (List.mem_append_right _ List.mem_cons_self)
    have hden : 0 < v - top.vel := by linarith
    have hu_ge : (meetLeft p v (top :: tail)).1 ≤ u.tS := by
      rw [hu_eq, evalHBSeg] at hu_pop
      have h1 : (v - top.vel) * (meetLeft p v (top :: tail)).1 =
          top.mS - top.vel * top.tS - p := by
        simp only [meetLeft]; field_simp [hden.ne']
      nlinarith
    rcases List.mem_append.mp hx with hxq | hxu
    · exact le_trans hu_ge (HBChainInv.tS_ge_of_mem_append (hq_eq ▸ h) x hxq)
    · rw [List.mem_singleton.mp hxu]; exact hu_ge

/-- Splitting characterization of `popRightM`. -/
theorem popRightM_split (p v : ℝ) (st : List HBSeg) :
    ∃ popped : List HBSeg,
      st = popped ++ (popRightM p v st).ret ∧
      (∀ s ∈ popped, p - v * s.tS ≤ s.mS) ∧
      (∀ top rest, (popRightM p v st).ret = top :: rest → top.mS < p - v * top.tS) := by
  induction st with
  | nil => exact ⟨[], rfl, (fun _ h ↦ nomatch h), fun _ _ h ↦ by simp [popRightM] at h⟩
  | cons s rest ih =>
    unfold popRightM
    by_cases h : p - v * s.tS ≤ s.mS
    · simp only [h, ↓reduceIte, TimeM.ret_bind]
      obtain ⟨popped, heq, hpop, htop⟩ := ih
      refine ⟨s :: popped, by rw [List.cons_append, ← heq], ?_, htop⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact hpop x hx'
    · simp only [h, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨[], rfl, (fun _ hm ↦ nomatch hm), ?_⟩
      intro top tl heq
      cases heq
      exact not_le.mp h

/-- Splitting characterization of `popLeftM`. -/
theorem popLeftM_split (p v : ℝ) (st : List HBSeg) :
    ∃ popped : List HBSeg,
      st = popped ++ (popLeftM p v st).ret ∧
      (∀ s ∈ popped, s.mS ≤ p + v * s.tS) ∧
      (∀ top rest, (popLeftM p v st).ret = top :: rest → p + v * top.tS < top.mS) := by
  induction st with
  | nil => exact ⟨[], rfl, (fun _ h ↦ nomatch h), fun _ _ h ↦ by simp [popLeftM] at h⟩
  | cons s rest ih =>
    unfold popLeftM
    by_cases h : s.mS ≤ p + v * s.tS
    · simp only [h, ↓reduceIte, TimeM.ret_bind]
      obtain ⟨popped, heq, hpop, htop⟩ := ih
      refine ⟨s :: popped, by rw [List.cons_append, ← heq], ?_, htop⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact hpop x hx'
    · simp only [h, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨[], rfl, (fun _ hm ↦ nomatch hm), ?_⟩
      intro top tl heq
      cases heq
      exact not_le.mp h

/-- Monotonicity of `popRightM` with decreasing starting position `p₂ ≤ p₁`. -/
theorem popRightM_mono {p₁ p₂ v : ℝ} (hle : p₂ ≤ p₁) (st : List HBSeg) :
    (popRightM p₂ v (popRightM p₁ v st).ret).ret = (popRightM p₂ v st).ret := by
  induction st with
  | nil => simp [popRightM]
  | cons s rest ih =>
    by_cases h1 : p₁ - v * s.tS ≤ s.mS
    · have h2 : p₂ - v * s.tS ≤ s.mS := by linarith
      have hs1 : (popRightM p₁ v (s :: rest)).ret = (popRightM p₁ v rest).ret := by
        simp [popRightM, h1]
      have hs2 : (popRightM p₂ v (s :: rest)).ret = (popRightM p₂ v rest).ret := by
        simp [popRightM, h2]
      rw [hs1, hs2]; exact ih
    · have hs1 : (popRightM p₁ v (s :: rest)).ret = s :: rest := by simp [popRightM, h1]
      rw [hs1]

/-- `popLeftM` skips any prefix `popped` all of whose segments satisfy `s.mS ≤ p + v * s.tS`. -/
theorem popLeftM_append (p v : ℝ) {popped rest : List HBSeg}
    (hpop : ∀ s ∈ popped, s.mS ≤ p + v * s.tS) :
    (popLeftM p v (popped ++ rest)).ret = (popLeftM p v rest).ret := by
  induction popped with
  | nil => rfl
  | cons s p' ih =>
    rw [List.cons_append]
    have hs : s.mS ≤ p + v * s.tS := hpop s List.mem_cons_self
    have hstep : (popLeftM p v (s :: (p' ++ rest))).ret = (popLeftM p v (p' ++ rest)).ret := by
      simp [popLeftM, hs]
    rw [hstep]
    exact ih (fun x hx ↦ hpop x (List.mem_cons_of_mem _ hx))

/-- Soundness invariant on `st`: every segment `s ∈ st` is achievable at every `t ≥ s.tS` by a
nonempty `Nodup` `ValidPlan` in `S` of speeds `≤ s.vel` with exact `L.x1 = p - v * L.t1` on `R_+`,
and `s.chain` records the exact `Fin.val` robot indices participating in that plan. -/
def HBStackSound {n : ℕ} (r : Fin n → Robot) (S : List (Fin n)) (st : List HBSeg) : Prop :=
  ∀ s ∈ st, s.chain.Nodup ∧ (∀ k ∈ s.chain, ∃ i ∈ S, i.val = k) ∧
    ∀ t : ℝ, s.tS ≤ t →
      ∃ legs : List (RelayLeg n), ∃ t₀ : ℝ,
        ValidPlan r legs 0 t₀ (evalHBSeg s t) t ∧
        legs ≠ [] ∧
        (∀ L ∈ legs, L.rob ∈ S ∧ (r L.rob).speed ≤ s.vel ∧
          (0 ≤ (r L.rob).pos → L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1)) ∧
        (legs.map (·.rob)).Nodup ∧
        (∀ u : Fin n, u.val ∈ s.chain ↔ ∃ L ∈ legs, L.rob = u)

/-- Unfolding of `HBStackSound`. -/
theorem hbStackSound_iff {n : ℕ} {r : Fin n → Robot} {S : List (Fin n)} {st : List HBSeg} :
    HBStackSound r S st ↔
      ∀ s ∈ st, s.chain.Nodup ∧ (∀ k ∈ s.chain, ∃ i ∈ S, i.val = k) ∧
        ∀ t : ℝ, s.tS ≤ t →
          ∃ legs : List (RelayLeg n), ∃ t₀ : ℝ,
            ValidPlan r legs 0 t₀ (evalHBSeg s t) t ∧
            legs ≠ [] ∧
            (∀ L ∈ legs, L.rob ∈ S ∧ (r L.rob).speed ≤ s.vel ∧
              (0 ≤ (r L.rob).pos → L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1)) ∧
            (legs.map (·.rob)).Nodup ∧
            (∀ u : Fin n, u.val ∈ s.chain ↔ ∃ L ∈ legs, L.rob = u) :=
  Iff.rfl

/-- Empty stack trivially satisfies `HBStackSound`. -/
theorem hbStackSound_nil {n : ℕ} (r : Fin n → Robot) : HBStackSound r [] [] :=
  fun _ hm ↦ nomatch hm

/-- Completeness invariant on `st`: every nonempty strictly-increasing-speed `ValidPlan` in `S`
reaching `(m, t)` with `0 ≤ m` is dominated by some segment in `st`. -/
def HBStackDom {n : ℕ} (r : Fin n → Robot) (S : List (Fin n)) (st : List HBSeg) : Prop :=
  ∀ (legs : List (RelayLeg n)) (t₀ m t : ℝ),
    ValidPlan r legs 0 t₀ m t → legs ≠ [] → 0 ≤ m →
    (∀ L ∈ legs, L.rob ∈ S) →
    (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) →
    ∃ s ∈ st, m ≤ evalHBSeg s t

/-- Unfolding of `HBStackDom`. -/
theorem hbStackDom_iff {n : ℕ} {r : Fin n → Robot} {S : List (Fin n)} {st : List HBSeg} :
    HBStackDom r S st ↔
      ∀ (legs : List (RelayLeg n)) (t₀ m t : ℝ),
        ValidPlan r legs 0 t₀ m t → legs ≠ [] → 0 ≤ m →
        (∀ L ∈ legs, L.rob ∈ S) →
        (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) →
        ∃ s ∈ st, m ≤ evalHBSeg s t :=
  Iff.rfl

/-- Empty robot set trivially satisfies `HBStackDom`. -/
theorem hbStackDom_nil {n : ℕ} (r : Fin n → Robot) : HBStackDom r [] [] := by
  intro legs _ _ _ _ hne _ hmem _
  cases legs with
  | nil => exact False.elim (hne rfl)
  | cons L _ => exact False.elim (List.not_mem_nil (hmem L List.mem_cons_self))

/-- Querying a right-side robot `(p, v)` (`0 ≤ p`, `0 < v`, faster than all segments in `st`)
against `st` satisfies exact geometry, chain extension, and dominance against all segments in `st`.
-/
theorem meetRight_spec {p v : ℝ} (hp : 0 ≤ p) (hv : 0 < v) {st : List HBSeg}
    (hch : HBChainInv st) (hvel : ∀ s ∈ st, s.vel < v) :
    let st' := (popRightM p v st).ret
    let pt := meetRight p v st'
    0 ≤ pt.1 ∧ 0 ≤ pt.2 ∧ p - v * pt.1 = pt.2 ∧
    HBChainInv ({ tS := pt.1, mS := pt.2, vel := v } :: st') ∧
    (∀ s ∈ st, ∀ t : ℝ, 0 ≤ evalHBSeg s t → p - v * t ≤ evalHBSeg s t →
      pt.1 ≤ t ∧ evalHBSeg s t - v * t ≤ pt.2 - v * pt.1) ∧
    (∀ s ∈ st, ∀ t : ℝ, pt.1 ≤ t → evalHBSeg s t - v * t ≤ pt.2 - v * pt.1) := by
  obtain ⟨popped, hsplit, hpop, htop⟩ := popRightM_split p v st
  set st' := (popRightM p v st).ret
  have hch' : HBChainInv st' := HBChainInv.suffix (by rw [← hsplit]; exact hch)
  cases hst' : st' with
  | nil =>
    dsimp only
    simp only [meetRight]
    have htp : 0 ≤ p / v := div_nonneg hp hv.le
    have heq : p - v * (p / v) = 0 := by field_simp [hv.ne']; ring
    refine ⟨htp, le_rfl, heq, .single _ hv htp rfl, ?_, ?_⟩
    · intro s hs t hev _
      have hne : st ≠ [] := List.ne_nil_of_mem hs
      have hbot_mem : st.getLast hne ∈ popped := by
        have hm : st.getLast hne ∈ popped ++ st' := by rw [← hsplit]; exact List.getLast_mem hne
        rw [hst', List.append_nil] at hm; exact hm
      have hbot_pop := hpop _ hbot_mem
      have hbot_m0 : (st.getLast hne).mS = 0 := hch.last_mS_eq_zero hne
      have hpt_le_bot : p / v ≤ (st.getLast hne).tS := by rw [div_le_iff₀ hv]; linarith
      have hbot_le_t : (st.getLast hne).tS ≤ t := by
        by_contra hlt
        linarith [hch.eval_neg_of_lt_bot hne (not_le.mp hlt) s hs]
      have hle_bot := hch.eval_le_zero_at_last hne s hs
      have hsv : s.vel < v := hvel s hs
      have hmon : evalHBSeg s t - v * t ≤
          evalHBSeg s (st.getLast hne).tS - v * (st.getLast hne).tS := by
        simp only [evalHBSeg]; nlinarith
      exact ⟨le_trans hpt_le_bot hbot_le_t, by linarith⟩
    · intro s hs t ht
      have hne : st ≠ [] := List.ne_nil_of_mem hs
      have hbot_mem : st.getLast hne ∈ popped := by
        have hm : st.getLast hne ∈ popped ++ st' := by rw [← hsplit]; exact List.getLast_mem hne
        rw [hst', List.append_nil] at hm; exact hm
      have hbot_pop := hpop _ hbot_mem
      have hbot_m0 : (st.getLast hne).mS = 0 := hch.last_mS_eq_zero hne
      have hle_bot := hch.eval_le_zero_at_last hne s hs
      rcases le_total (st.getLast hne).tS t with hge | hle
      · have hsv : s.vel < v := hvel s hs
        have hmon : evalHBSeg s t - v * t ≤
            evalHBSeg s (st.getLast hne).tS - v * (st.getLast hne).tS := by
          simp only [evalHBSeg]; nlinarith
        linarith
      · have hs_pos : 0 < s.vel := hch.vel_pos s hs
        have hmon : evalHBSeg s t ≤ evalHBSeg s (st.getLast hne).tS := by
          simp only [evalHBSeg]; nlinarith
        have hvt : p ≤ v * t := by
          have := mul_le_mul_of_nonneg_left ht hv.le
          rwa [mul_div_cancel₀ _ hv.ne'] at this
        linarith
  | cons top tail =>
    dsimp only
    simp only [meetRight]
    have htop_mem : top ∈ st := by
      rw [hsplit, hst']; exact List.mem_append_right _ List.mem_cons_self
    have htop_v : top.vel < v := hvel top htop_mem
    have htop_vpos : 0 < top.vel := hch.vel_pos top htop_mem
    have htop_t : 0 ≤ top.tS := hch.tS_nonneg top htop_mem
    have htop_m : 0 ≤ top.mS := hch.mS_nonneg top htop_mem
    have htop_lt : top.mS < p - v * top.tS := htop top tail hst'
    set tm := (p - top.mS + top.vel * top.tS) / (v + top.vel)
    set mm := top.mS + top.vel * (tm - top.tS)
    have hden : 0 < v + top.vel := by linarith
    have htm_gt : top.tS < tm := by
      rw [show tm = (p - top.mS + top.vel * top.tS) / (v + top.vel) from rfl, lt_div_iff₀ hden]
      linarith
    have htm_nn : 0 ≤ tm := le_trans htop_t htm_gt.le
    have hmm_nn : 0 ≤ mm := by simp only [mm]; nlinarith
    have hray_eq : p - v * tm = mm := by simp only [mm, tm]; field_simp [hden.ne']; ring
    have hch_ext : HBChainInv ({ tS := tm, mS := mm, vel := v } :: top :: tail) :=
      .cons _ top tail (hst' ▸ hch') htop_v htm_gt.le rfl
    have hpop_t_ge : ∀ x ∈ popped, tm ≤ x.tS :=
      HBChainInv.popped_right_tS_ge (by rw [← hst', ← hsplit]; exact hch) hv hpop
    have hall_at_tm : ∀ s ∈ st, evalHBSeg s tm ≤ mm := by
      intro s hs
      rw [hsplit, hst'] at hs
      rcases List.mem_append.mp hs with hsp | hsr
      · exact HBChainInv.popped_le_head (by rw [← hst', ← hsplit]; exact hch) hpop_t_ge s hsp
      · exact HBChainInv.eval_le_head_of_tS_le (hst' ▸ hch') htm_gt.le s hsr
    refine ⟨htm_nn, hmm_nn, hray_eq, hch_ext, ?_, ?_⟩
    · intro s hs t _ hray
      have hs_vpos : 0 < s.vel := hch.vel_pos s hs
      have hs_vlt : s.vel < v := hvel s hs
      have hat := hall_at_tm s hs
      have htm_le : tm ≤ t := by
        by_contra hlt
        have hlt' : t < tm := not_le.mp hlt
        have hinc : evalHBSeg s t + v * t < evalHBSeg s tm + v * tm := by
          simp only [evalHBSeg]; nlinarith
        linarith
      have hdec : evalHBSeg s t - v * t ≤ evalHBSeg s tm - v * tm := by
        simp only [evalHBSeg]; nlinarith
      exact ⟨htm_le, by linarith⟩
    · intro s hs t ht
      have hs_vlt : s.vel < v := hvel s hs
      have hat := hall_at_tm s hs
      have hdec : evalHBSeg s t - v * t ≤ evalHBSeg s tm - v * tm := by
        simp only [evalHBSeg]; nlinarith
      linarith

/-- Querying a left-side robot `(p, v)` (`p < 0`, `0 < v`, faster than all segments in `st`)
against `st` satisfies exact geometry, chain extension, and dominance against all segments in `st`.
-/
theorem meetLeft_spec {p v : ℝ} (hp : p < 0) (hv : 0 < v) {st : List HBSeg}
    (hch : HBChainInv st) (hvel : ∀ s ∈ st, s.vel < v) :
    let st' := (popLeftM p v st).ret
    let pt := meetLeft p v st'
    0 ≤ pt.1 ∧ 0 ≤ pt.2 ∧ p + v * pt.1 = pt.2 ∧
    HBChainInv ({ tS := pt.1, mS := pt.2, vel := v } :: st') ∧
    (∀ s ∈ st, ∀ t : ℝ, 0 ≤ evalHBSeg s t →
      evalHBSeg s t ≤ evalHBSeg { tS := pt.1, mS := pt.2, vel := v } t ∨
      ∃ s' ∈ st', evalHBSeg s t ≤ evalHBSeg s' t) := by
  obtain ⟨popped, hsplit, hpop, htop⟩ := popLeftM_split p v st
  set st' := (popLeftM p v st).ret
  have hch' : HBChainInv st' := HBChainInv.suffix (by rw [← hsplit]; exact hch)
  cases hst' : st' with
  | nil =>
    dsimp only
    simp only [meetLeft]
    have htp : 0 ≤ -p / v := div_nonneg (by linarith) hv.le
    have heq : p + v * (-p / v) = 0 := by field_simp [hv.ne']; ring
    refine ⟨htp, le_rfl, heq, .single _ hv htp rfl, ?_⟩
    intro s hs t hev
    left
    have hne : st ≠ [] := List.ne_nil_of_mem hs
    have hbot_mem : st.getLast hne ∈ popped := by
      have hm : st.getLast hne ∈ popped ++ st' := by rw [← hsplit]; exact List.getLast_mem hne
      rw [hst', List.append_nil] at hm; exact hm
    have hbot_pop := hpop _ hbot_mem
    have hbot_m0 : (st.getLast hne).mS = 0 := hch.last_mS_eq_zero hne
    have hbot_le_t : (st.getLast hne).tS ≤ t := by
      by_contra hlt
      linarith [hch.eval_neg_of_lt_bot hne (not_le.mp hlt) s hs]
    have hle_bot := hch.eval_le_zero_at_last hne s hs
    have hsv : s.vel < v := hvel s hs
    have hmon : evalHBSeg s t - v * t ≤
        evalHBSeg s (st.getLast hne).tS - v * (st.getLast hne).tS := by
      simp only [evalHBSeg]; nlinarith
    change evalHBSeg s t ≤ 0 + v * (t - -p / v)
    have hmul : v * (t - -p / v) = p + v * t := by field_simp [hv.ne']; ring
    linarith
  | cons top tail =>
    dsimp only
    simp only [meetLeft]
    have htop_mem : top ∈ st := by
      rw [hsplit, hst']; exact List.mem_append_right _ List.mem_cons_self
    have htop_v : top.vel < v := hvel top htop_mem
    have htop_vpos : 0 < top.vel := hch.vel_pos top htop_mem
    have htop_t : 0 ≤ top.tS := hch.tS_nonneg top htop_mem
    have htop_m : 0 ≤ top.mS := hch.mS_nonneg top htop_mem
    have htop_lt : p + v * top.tS < top.mS := htop top tail hst'
    set tm := (top.mS - top.vel * top.tS - p) / (v - top.vel)
    set mm := p + v * tm
    have hden : 0 < v - top.vel := by linarith
    have htm_gt : top.tS < tm := by
      rw [show tm = (top.mS - top.vel * top.tS - p) / (v - top.vel) from rfl, lt_div_iff₀ hden]
      linarith
    have htm_nn : 0 ≤ tm := le_trans htop_t htm_gt.le
    have hmm_eq_top : mm = evalHBSeg top tm := by
      simp only [mm, tm, evalHBSeg]; field_simp [hden.ne']; ring
    have hmm_nn : 0 ≤ mm := by rw [hmm_eq_top, evalHBSeg]; nlinarith
    have hch_ext : HBChainInv ({ tS := tm, mS := mm, vel := v } :: top :: tail) :=
      .cons _ top tail (hst' ▸ hch') htop_v htm_gt.le hmm_eq_top
    have hpop_t_ge : ∀ x ∈ popped, tm ≤ x.tS :=
      HBChainInv.popped_left_tS_ge (by rw [← hst', ← hsplit]; exact hch) htop_v hpop
    refine ⟨htm_nn, hmm_nn, trivial, hch_ext, ?_⟩
    intro s hs t _
    rcases le_total tm t with hge | hle
    · left
      have hat : evalHBSeg s tm ≤ mm := by
        rw [hmm_eq_top]
        rw [hsplit, hst'] at hs
        rcases List.mem_append.mp hs with hsp | hsr
        · exact HBChainInv.popped_le_head (by rw [← hst', ← hsplit]; exact hch)
            hpop_t_ge s hsp
        · exact HBChainInv.eval_le_head_of_tS_le (hst' ▸ hch') htm_gt.le s hsr
      have hsv : s.vel < v := hvel s hs
      have hdec : evalHBSeg s t - v * t ≤ evalHBSeg s tm - v * tm := by
        simp only [evalHBSeg]; nlinarith
      change evalHBSeg s t ≤ mm + v * (t - tm); linarith
    · right
      rw [hsplit, hst'] at hs
      rcases List.mem_append.mp hs with hsp | hsr
      · refine ⟨top, List.mem_cons_self, ?_⟩
        exact HBChainInv.popped_le_head (by rw [← hst', ← hsplit]; exact hch)
          (fun x hx ↦ le_trans hle (hpop_t_ge x hx)) s hsp
      · exact ⟨s, hsr, le_rfl⟩

/-- Exact specification of `processTierRM` on a single decreasing-position equal-speed right
tier. -/
theorem processTierRM_spec {n : ℕ} {r : Fin n → Robot} {v : ℝ}
    {tierR : List (Fin n)} {st : List HBSeg}
    (hspeed : ∀ w ∈ tierR, (r w).speed = v)
    (hpos : ∀ w ∈ tierR, 0 ≤ (r w).pos)
    (hsort : tierR.Pairwise (fun a b ↦ (r b).pos ≤ (r a).pos)) :
    let out := (processTierRM r tierR st).ret
    out.2.1.map Prod.fst = tierR ∧
    (∀ p ∈ out.2.1,
      let stP := (popRightM (r p.1).pos v st).ret
      p.2.1 = meetRight (r p.1).pos v stP ∧ p.2.2 = stackChain stP) ∧
    (match tierR.getLast? with
      | none => out.1 = st ∧ out.2.2 = none
      | some wLast =>
        out.1 = (popRightM (r wLast).pos v st).ret ∧
        out.2.2 = some (wLast, meetRight (r wLast).pos v out.1, stackChain out.1)) := by
  induction tierR generalizing st with
  | nil => simp [processTierRM]
  | cons w ws ih =>
    have hw_v : (r w).speed = v := hspeed w List.mem_cons_self
    have hsort_c := List.pairwise_cons.mp hsort
    set st1 := (popRightM (r w).pos v st).ret
    have hih := ih (st := st1)
      (fun x hx ↦ hspeed x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      hsort_c.2
    have hpop_eq : ∀ x ∈ ws, (popRightM (r x).pos v st1).ret = (popRightM (r x).pos v st).ret :=
      fun x hx ↦ popRightM_mono (hsort_c.1 x hx) st
    dsimp only [st1] at hih hpop_eq
    simp only [processTierRM, hw_v, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨by simp [hih.1], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨rfl, rfl⟩
      · have hpmem : p.1 ∈ ws := by
          have := List.mem_map_of_mem (f := Prod.fst) hp'
          rwa [hih.1] at this
        have h2 := hih.2.1 p hp'
        rw [hpop_eq p.1 hpmem] at h2
        exact h2
    · cases hws : ws with
      | nil =>
        have hih0 := hih.2.2
        simp only [hws, List.getLast?_nil] at hih0
        simp [hih0.1, hih0.2]
      | cons w2 ws2 =>
        have hlast_eq : (w :: w2 :: ws2).getLast? = (w2 :: ws2).getLast? := by simp
        have hih0 := hih.2.2
        rw [hws] at hih0
        cases hl : (w2 :: ws2).getLast? with
        | none => simp at hl
        | some wLast =>
          rw [hl] at hih0
          have hwL_mem : wLast ∈ ws := by rw [hws]; exact List.mem_of_getLast? hl
          simp only [hlast_eq, hl, hih0.2]
          exact ⟨hih0.1.trans (hpop_eq wLast hwL_mem), trivial⟩

/-- Pushing a right-side winning robot `w ∈ tier` preserves `HBStackSound`. -/
theorem stackSound_push_right {n : ℕ} {r : Fin n → Robot} {S tier : List (Fin n)}
    {st st' : List HBSeg} {w : Fin n} {v : ℝ}
    (hsnd : HBStackSound r S st) (hch : HBChainInv st)
    (hS_v : ∀ i ∈ S, (r i).speed < v) (hst_v : ∀ s ∈ st, s.vel < v)
    (hw_mem : w ∈ tier) (hw_pos : 0 ≤ (r w).pos) (hw_v : (r w).speed = v)
    (hst'_eq : st' = (popRightM (r w).pos v st).ret) :
    HBStackSound r (S ++ tier)
      ({ tS := (meetRight (r w).pos v st').1,
         mS := (meetRight (r w).pos v st').2, vel := v,
         chain := w.val :: stackChain st' } :: st') := by
  have hv_pos : 0 < v := hw_v ▸ (r w).speed_pos
  obtain ⟨popped, hsplit, _, _⟩ := popRightM_split (r w).pos v st
  have hsub : ∀ s ∈ st', s ∈ st := fun s hs ↦ by
    rw [hsplit, ← hst'_eq]; exact List.mem_append_right _ hs
  have hms := meetRight_spec hw_pos hv_pos hch hst_v
  rw [← hst'_eq] at hms
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · cases hst'_case : st' with
    | nil =>
      refine ⟨List.nodup_singleton _, fun k hk ↦ ⟨w, List.mem_append_right _ hw_mem,
        (List.mem_singleton.mp hk).symm⟩, ?_⟩
      intro t ht
      simp only [meetRight, evalHBSeg] at ht ⊢
      let L : RelayLeg n :=
        { rob := w, t1 := (r w).pos / v, t2 := t, x1 := 0,
          x2 := 0 + v * (t - (r w).pos / v) }
      have hL : ValidLeg r L := by
        rw [validLeg_iff]
        refine ⟨div_nonneg hw_pos hv_pos.le, ht, ?_, ?_⟩
        · simp only [L, hw_v, zero_sub, abs_neg, abs_of_nonneg hw_pos]
          rw [mul_div_cancel₀ _ hv_pos.ne']
        · simp only [L, hw_v, sub_zero, zero_add,
            abs_of_nonneg (mul_nonneg hv_pos.le (sub_nonneg.mpr ht))]
          exact le_rfl
      refine ⟨[L], (r w).pos / v,
        .cons rfl rfl hL (.nil rfl rfl (le_trans (validLeg_iff.mp hL).1 (validLeg_iff.mp hL).2.1)),
        List.cons_ne_nil _ _, ?_, by simp, ?_⟩
      · intro M hM
        rw [List.mem_singleton.mp hM]
        refine ⟨List.mem_append_right _ hw_mem, hw_v.le, ?_⟩
        intro _; simp only [L, hw_v]; rw [mul_div_cancel₀ _ hv_pos.ne']; ring
      · intro u
        simp only [stackChain, List.mem_singleton, exists_eq_left, L]
        exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ congrArg Fin.val h.symm⟩
    | cons top tail =>
      have htop_st : top ∈ st := hsub top (hst'_case ▸ List.mem_cons_self)
      have htop_snd := hsnd top htop_st
      have htop_v : top.vel < v := hst_v top htop_st
      have htop_t_le : top.tS ≤ (meetRight (r w).pos v (top :: tail)).1 := by
        have hch_ext := hms.2.2.2.1
        rw [hst'_case] at hch_ext
        cases hch_ext with | cons _ _ _ _ _ ht0 _ => exact ht0
      have hw_not_ch : w.val ∉ top.chain := by
        intro hm
        obtain ⟨i, hiS, hival⟩ := htop_snd.2.1 w.val hm
        have hiw : i = w := Fin.ext hival
        linarith [hS_v i hiS, hiw ▸ hw_v]
      refine ⟨List.nodup_cons.mpr ⟨hw_not_ch, htop_snd.1⟩, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact ⟨w, List.mem_append_right _ hw_mem, rfl⟩
        · obtain ⟨i, hiS, hival⟩ := htop_snd.2.1 k hk'
          exact ⟨i, List.mem_append_left _ hiS, hival⟩
      · intro t ht
        obtain ⟨legsP, t₀, hplanP, _, hmemP, hndP, hchP⟩ :=
          htop_snd.2.2 (meetRight (r w).pos v (top :: tail)).1 htop_t_le
        set pt := meetRight (r w).pos v (top :: tail)
        have hpt_eq : pt.2 = evalHBSeg top pt.1 := rfl
        have hpt_ray : (r w).pos - v * pt.1 = pt.2 := by simpa [hst'_case, pt] using hms.2.2.1
        have hpt_nn : 0 ≤ pt.1 := by simpa [hst'_case, pt] using hms.1
        have ht' : pt.1 ≤ t := by simpa [hst'_case, pt] using ht
        let Lw : RelayLeg n :=
          { rob := w, t1 := pt.1, t2 := t, x1 := pt.2, x2 := pt.2 + v * (t - pt.1) }
        have hLw : ValidLeg r Lw := by
          rw [validLeg_iff]
          refine ⟨hpt_nn, ht', ?_, ?_⟩
          · simp only [Lw, hw_v]
            have hsub_eq : pt.2 - (r w).pos = -(v * pt.1) := by linarith
            rw [hsub_eq, abs_neg, abs_of_nonneg (mul_nonneg hv_pos.le hpt_nn)]
          · simp only [Lw, hw_v]
            have hsub_eq : pt.2 + v * (t - pt.1) - pt.2 = v * (t - pt.1) := by ring
            rw [hsub_eq, abs_of_nonneg (mul_nonneg hv_pos.le (sub_nonneg.mpr ht'))]
        have hplan : ValidPlan r (legsP ++ [Lw]) 0 t₀ (pt.2 + v * (t - pt.1)) t :=
          (hpt_eq ▸ hplanP).append (.cons rfl rfl hLw (.nil rfl rfl (le_trans hpt_nn ht')))
        refine ⟨legsP ++ [Lw], t₀, by simpa [hst'_case, pt, evalHBSeg] using hplan, by simp,
          ?_, ?_, ?_⟩
        · intro M hM
          rcases List.mem_append.mp hM with h1 | h2
          · have hm := hmemP M h1
            exact ⟨List.mem_append_left _ hm.1, le_trans hm.2.1 htop_v.le, hm.2.2⟩
          · rw [List.mem_singleton.mp h2]
            refine ⟨List.mem_append_right _ hw_mem, hw_v.le, ?_⟩
            intro _; simp only [Lw, hw_v]; linarith
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hndP, List.nodup_singleton _, ?_⟩
          intro a ha b hb heq
          rw [List.mem_singleton.mp hb] at heq
          obtain ⟨M, hM, rfl⟩ := List.mem_map.mp ha
          have hlt : (r M.rob).speed < v := hS_v M.rob (hmemP M hM).1
          rw [heq] at hlt
          simp only [Lw, hw_v, lt_self_iff_false] at hlt
        · intro u
          simp only [stackChain, List.mem_cons]
          rw [hchP u]
          constructor
          · rintro (heq | ⟨L, hL, rfl⟩)
            · exact ⟨Lw, List.mem_append_right _ List.mem_cons_self, Fin.ext heq.symm⟩
            · exact ⟨L, List.mem_append_left _ hL, rfl⟩
          · rintro ⟨L, hL, hLu⟩
            rcases List.mem_append.mp hL with h1 | h2
            · exact Or.inr ⟨L, h1, hLu⟩
            · rw [List.mem_singleton.mp h2] at hLu
              exact Or.inl (congrArg Fin.val hLu.symm)
  · have hs_snd := hsnd s (hsub s hs')
    refine ⟨hs_snd.1, fun k hk ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨i, hiS, hival⟩ := hs_snd.2.1 k hk
      exact ⟨i, List.mem_append_left _ hiS, hival⟩
    · obtain ⟨legsP, t₀, hplanP, hneP, hmemP, hndP, hchP⟩ := hs_snd.2.2 t ht
      refine ⟨legsP, t₀, hplanP, hneP, ?_, hndP, hchP⟩
      intro M hM
      have hm := hmemP M hM
      exact ⟨List.mem_append_left _ hm.1, hm.2.1, hm.2.2⟩

/-- Pushing a left-side winning robot `l ∈ tier` preserves `HBStackSound`. -/
theorem stackSound_push_left {n : ℕ} {r : Fin n → Robot} {S tier : List (Fin n)}
    {st st' : List HBSeg} {l : Fin n} {v : ℝ}
    (hsnd : HBStackSound r S st) (hch : HBChainInv st)
    (hS_v : ∀ i ∈ S, (r i).speed < v) (hst_v : ∀ s ∈ st, s.vel < v)
    (hl_mem : l ∈ tier) (hl_neg : (r l).pos < 0) (hl_v : (r l).speed = v)
    (hst'_eq : st' = (popLeftM (r l).pos v st).ret) :
    HBStackSound r (S ++ tier)
      ({ tS := (meetLeft (r l).pos v st').1,
         mS := (meetLeft (r l).pos v st').2, vel := v,
         chain := l.val :: stackChain st' } :: st') := by
  have hv_pos : 0 < v := hl_v ▸ (r l).speed_pos
  obtain ⟨popped, hsplit, _, _⟩ := popLeftM_split (r l).pos v st
  have hsub : ∀ s ∈ st', s ∈ st := fun s hs ↦ by
    rw [hsplit, ← hst'_eq]; exact List.mem_append_right _ hs
  have hms := meetLeft_spec hl_neg hv_pos hch hst_v
  rw [← hst'_eq] at hms
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · cases hst'_case : st' with
    | nil =>
      refine ⟨List.nodup_singleton _, fun k hk ↦ ⟨l, List.mem_append_right _ hl_mem,
        (List.mem_singleton.mp hk).symm⟩, ?_⟩
      intro t ht
      simp only [meetLeft, evalHBSeg] at ht ⊢
      let L : RelayLeg n :=
        { rob := l, t1 := -(r l).pos / v, t2 := t, x1 := 0,
          x2 := 0 + v * (t - -(r l).pos / v) }
      have hL : ValidLeg r L := by
        rw [validLeg_iff]
        refine ⟨div_nonneg (by linarith) hv_pos.le, ht, ?_, ?_⟩
        · simp only [L, hl_v, zero_sub, abs_neg, abs_of_neg hl_neg]
          rw [mul_div_cancel₀ _ hv_pos.ne']
        · simp only [L, hl_v, sub_zero, zero_add,
            abs_of_nonneg (mul_nonneg hv_pos.le (sub_nonneg.mpr ht))]
          exact le_rfl
      refine ⟨[L], -(r l).pos / v,
        .cons rfl rfl hL (.nil rfl rfl (le_trans (validLeg_iff.mp hL).1 (validLeg_iff.mp hL).2.1)),
        List.cons_ne_nil _ _, ?_, by simp, ?_⟩
      · intro M hM
        rw [List.mem_singleton.mp hM]
        refine ⟨List.mem_append_right _ hl_mem, hl_v.le, ?_⟩
        intro hp; exact False.elim (not_lt.mpr hp hl_neg)
      · intro u
        simp only [stackChain, List.mem_singleton, exists_eq_left, L]
        exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ congrArg Fin.val h.symm⟩
    | cons top tail =>
      have htop_st : top ∈ st := hsub top (hst'_case ▸ List.mem_cons_self)
      have htop_snd := hsnd top htop_st
      have htop_v : top.vel < v := hst_v top htop_st
      have hch_ext := hms.2.2.2.1
      rw [hst'_case] at hch_ext
      have htop_t_le : top.tS ≤ (meetLeft (r l).pos v (top :: tail)).1 := by
        cases hch_ext with | cons _ _ _ _ _ ht0 _ => exact ht0
      have hpt_eq_top : (meetLeft (r l).pos v (top :: tail)).2 =
          evalHBSeg top (meetLeft (r l).pos v (top :: tail)).1 := by
        cases hch_ext with | cons _ _ _ _ _ _ hm => exact hm
      have hl_not_ch : l.val ∉ top.chain := by
        intro hm
        obtain ⟨i, hiS, hival⟩ := htop_snd.2.1 l.val hm
        have hil : i = l := Fin.ext hival
        linarith [hS_v i hiS, hil ▸ hl_v]
      refine ⟨List.nodup_cons.mpr ⟨hl_not_ch, htop_snd.1⟩, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact ⟨l, List.mem_append_right _ hl_mem, rfl⟩
        · obtain ⟨i, hiS, hival⟩ := htop_snd.2.1 k hk'
          exact ⟨i, List.mem_append_left _ hiS, hival⟩
      · intro t ht
        obtain ⟨legsP, t₀, hplanP, _, hmemP, hndP, hchP⟩ :=
          htop_snd.2.2 (meetLeft (r l).pos v (top :: tail)).1 htop_t_le
        set pt := meetLeft (r l).pos v (top :: tail)
        have hpt_ray : (r l).pos + v * pt.1 = pt.2 := by simpa [hst'_case, pt] using hms.2.2.1
        have hpt_nn : 0 ≤ pt.1 := by simpa [hst'_case, pt] using hms.1
        have ht' : pt.1 ≤ t := by simpa [hst'_case, pt] using ht
        let Ll : RelayLeg n :=
          { rob := l, t1 := pt.1, t2 := t, x1 := pt.2, x2 := pt.2 + v * (t - pt.1) }
        have hLl : ValidLeg r Ll := by
          rw [validLeg_iff]
          refine ⟨hpt_nn, ht', ?_, ?_⟩
          · simp only [Ll, hl_v]
            have hsub_eq : pt.2 - (r l).pos = v * pt.1 := by linarith
            rw [hsub_eq, abs_of_nonneg (mul_nonneg hv_pos.le hpt_nn)]
          · simp only [Ll, hl_v]
            have hsub_eq : pt.2 + v * (t - pt.1) - pt.2 = v * (t - pt.1) := by ring
            rw [hsub_eq, abs_of_nonneg (mul_nonneg hv_pos.le (sub_nonneg.mpr ht'))]
        have hplan : ValidPlan r (legsP ++ [Ll]) 0 t₀ (pt.2 + v * (t - pt.1)) t :=
          (hpt_eq_top ▸ hplanP).append (.cons rfl rfl hLl (.nil rfl rfl (le_trans hpt_nn ht')))
        refine ⟨legsP ++ [Ll], t₀, by simpa [hst'_case, pt, evalHBSeg] using hplan, by simp,
          ?_, ?_, ?_⟩
        · intro M hM
          rcases List.mem_append.mp hM with h1 | h2
          · have hm := hmemP M h1
            exact ⟨List.mem_append_left _ hm.1, le_trans hm.2.1 htop_v.le, hm.2.2⟩
          · rw [List.mem_singleton.mp h2]
            refine ⟨List.mem_append_right _ hl_mem, hl_v.le, ?_⟩
            intro hp; exact False.elim (not_lt.mpr hp hl_neg)
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hndP, List.nodup_singleton _, ?_⟩
          intro a ha b hb heq
          rw [List.mem_singleton.mp hb] at heq
          obtain ⟨M, hM, rfl⟩ := List.mem_map.mp ha
          have hlt : (r M.rob).speed < v := hS_v M.rob (hmemP M hM).1
          rw [heq] at hlt
          simp only [Ll, hl_v, lt_self_iff_false] at hlt
        · intro u
          simp only [stackChain, List.mem_cons]
          rw [hchP u]
          constructor
          · rintro (heq | ⟨L, hL, rfl⟩)
            · exact ⟨Ll, List.mem_append_right _ List.mem_cons_self, Fin.ext heq.symm⟩
            · exact ⟨L, List.mem_append_left _ hL, rfl⟩
          · rintro ⟨L, hL, hLu⟩
            rcases List.mem_append.mp hL with h1 | h2
            · exact Or.inr ⟨L, h1, hLu⟩
            · rw [List.mem_singleton.mp h2] at hLu
              exact Or.inl (congrArg Fin.val hLu.symm)
  · have hs_snd := hsnd s (hsub s hs')
    refine ⟨hs_snd.1, fun k hk ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨i, hiS, hival⟩ := hs_snd.2.1 k hk
      exact ⟨i, List.mem_append_left _ hiS, hival⟩
    · obtain ⟨legsP, t₀, hplanP, hneP, hmemP, hndP, hchP⟩ := hs_snd.2.2 t ht
      refine ⟨legsP, t₀, hplanP, hneP, ?_, hndP, hchP⟩
      intro M hM
      have hm := hmemP M hM
      exact ⟨List.mem_append_left _ hm.1, hm.2.1, hm.2.2⟩

end Papers.arxiv_2105_03545
