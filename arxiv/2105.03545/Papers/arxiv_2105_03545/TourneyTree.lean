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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Ring

/-!
# Complete Binary Tournament Tree Min-Priority Queue

This helper module implements a complete binary tournament tree over `WithTop ℝ` inside
`Cslib.Algorithms.Lean.TimeM ℕ`, providing `O(2^d)` initialization (`initM`) and `O(d)` point
update (`updateM`) and extract-min (`popMinM`) operations. It is shared by the `O(n log n)`
offline Pony Express algorithm (`PonyExpressOffline`) and the `O(n^2 log n log(1 / ε))` offline
Broadcast algorithm (`BroadcastOffline`).

## Main definitions

- `TourneyTree`: complete binary tournament tree of depth `d` storing `2 ^ d` keyed slots.
- `TourneyTree.initM`: build a tournament tree from an index-to-key map in `2^(d + 1) - 1` ticks.
- `TourneyTree.updateM`: update one slot in `d + 1` ticks.
- `TourneyTree.popMinM`: extract the minimum `(idx, key)` and clear its slot in `d + 2` ticks.
- `TourneyTree.Valid`: structural invariant relating node summaries to an underlying key function.

## Main results

- `TourneyTree.initM_time`, `TourneyTree.updateM_time`, `TourneyTree.popMinM_time`: exact tick
  counts in `TimeM ℕ`.
- `TourneyTree.initM_valid`, `TourneyTree.updateM_valid`, `TourneyTree.valid_congr`: invariant
  preservation.
- `TourneyTree.minEntry_spec`: `minEntry` returns an index attaining the global minimum key.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-- A complete binary tournament tree of depth `d` storing `2 ^ d` keyed slots in `WithTop ℝ`,
maintaining the minimum `(idx, key)` at every internal node. -/
inductive TourneyTree : ℕ → Type
  | leaf (idx : ℕ) (key : WithTop ℝ) : TourneyTree 0
  | node {d : ℕ} (bestIdx : ℕ) (bestKey : WithTop ℝ)
      (left right : TourneyTree d) : TourneyTree (d + 1)

namespace TourneyTree

/-- Extract the minimum `(idx, key)` stored in the tournament tree in `O(1)` time. -/
@[expose] def minEntry : {d : ℕ} → TourneyTree d → ℕ × WithTop ℝ
  | 0, .leaf idx key => (idx, key)
  | _ + 1, .node bi bk _ _ => (bi, bk)

/-- Combine two child trees into a parent node choosing the smaller key. -/
noncomputable def mkNode {d : ℕ} (l r : TourneyTree d) : TourneyTree (d + 1) :=
  let (li, lk) := l.minEntry
  let (ri, rk) := r.minEntry
  if lk ≤ rk then .node li lk l r else .node ri rk l r

/-- Initialize a depth-`d` tournament tree covering indices `[base, base + 2 ^ d)` with key
function `f`, accounting 1 tick per node built. -/
noncomputable def initM : (d : ℕ) → ℕ → (ℕ → WithTop ℝ) → TimeM ℕ (TourneyTree d)
  | 0, base, f => TimeM.tick 1 >>= fun _ ↦ pure (.leaf base (f base))
  | d + 1, base, f =>
      initM d base f >>= fun l ↦
      initM d (base + 2 ^ d) f >>= fun r ↦
      TimeM.tick 1 >>= fun _ ↦
      pure (mkNode l r)

/-- Update slot at relative offset `offset < 2 ^ d` to key `val`, taking exactly `d + 1` ticks. -/
noncomputable def updateM : {d : ℕ} → TourneyTree d → ℕ → WithTop ℝ → TimeM ℕ (TourneyTree d)
  | 0, .leaf idx _, _, val => TimeM.tick 1 >>= fun _ ↦ pure (.leaf idx val)
  | d + 1, .node _ _ l r, offset, val =>
      if offset < 2 ^ d then
        updateM l offset val >>= fun l' ↦
        TimeM.tick 1 >>= fun _ ↦
        pure (mkNode l' r)
      else
        updateM r (offset - 2 ^ d) val >>= fun r' ↦
        TimeM.tick 1 >>= fun _ ↦
        pure (mkNode l r')

/-- Pop the minimum entry `(idx, key)` and reset its slot to `⊤`, taking `d + 2` ticks. -/
noncomputable def popMinM {d : ℕ} (t : TourneyTree d) :
    TimeM ℕ ((ℕ × WithTop ℝ) × TourneyTree d) :=
  TimeM.tick 1 >>= fun _ ↦
  let entry := t.minEntry
  updateM t entry.1 ⊤ >>= fun t' ↦
  pure (entry, t')

/-- Exact tick count of `initM`. -/
theorem initM_time (d base : ℕ) (f : ℕ → WithTop ℝ) :
    (initM d base f).time = 2 ^ (d + 1) - 1 := by
  induction d generalizing base with
  | zero => simp [initM, TimeM.time_tick]
  | succ d ih =>
    simp only [initM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih]
    have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
    omega

/-- Exact tick count of `updateM`. -/
theorem updateM_time {d : ℕ} (t : TourneyTree d) (offset : ℕ) (val : WithTop ℝ) :
    (updateM t offset val).time = d + 1 := by
  induction t generalizing offset with
  | leaf idx key => simp [updateM, TimeM.time_tick]
  | @node d' bi bk l r ihl ihr =>
    simp only [updateM]
    split_ifs <;>
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ihl, ihr]

/-- Exact tick count of `popMinM`. -/
theorem popMinM_time {d : ℕ} (t : TourneyTree d) :
    (popMinM t).time = d + 2 := by
  simp only [popMinM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, updateM_time]
  omega

/-- Exact return value of `popMinM`: `(t.minEntry, (updateM t t.minEntry.1 ⊤).ret)`. -/
theorem popMinM_ret {d : ℕ} (t : TourneyTree d) :
    (popMinM t).ret = (t.minEntry, (updateM t t.minEntry.1 ⊤).ret) := by
  simp [popMinM]

/-- Structural validity invariant of a tournament tree relative to index function `f`. -/
def Valid : {d : ℕ} → ℕ → (ℕ → WithTop ℝ) → TourneyTree d → Prop
  | 0, base, f, .leaf idx key => idx = base ∧ key = f base
  | d + 1, base, f, .node bi bk l r =>
      Valid base f l ∧ Valid (base + 2 ^ d) f r ∧
      (bi = l.minEntry.1 ∧ bk = l.minEntry.2 ∧ l.minEntry.2 ≤ r.minEntry.2 ∨
       bi = r.minEntry.1 ∧ bk = r.minEntry.2 ∧ r.minEntry.2 ≤ l.minEntry.2)

private theorem mkNode_valid {d : ℕ} {base : ℕ} {f : ℕ → WithTop ℝ} {l r : TourneyTree d}
    (hl : Valid base f l) (hr : Valid (base + 2 ^ d) f r) :
    Valid base f (mkNode l r) := by
  unfold mkNode
  dsimp only
  by_cases hle : l.minEntry.2 ≤ r.minEntry.2
  · simp only [hle, ↓reduceIte]
    exact ⟨hl, hr, Or.inl ⟨rfl, rfl, hle⟩⟩
  · simp only [hle, ↓reduceIte]
    exact ⟨hl, hr, Or.inr ⟨rfl, rfl, (not_le.mp hle).le⟩⟩

/-- `initM` produces a valid tournament tree for `f`. -/
theorem initM_valid (d base : ℕ) (f : ℕ → WithTop ℝ) :
    Valid base f (initM d base f).ret := by
  induction d generalizing base with
  | zero => simp [initM, Valid]
  | succ d ih =>
    simp only [initM, TimeM.ret_bind, TimeM.ret_pure]
    exact mkNode_valid (ih base) (ih (base + 2 ^ d))

/-- Congruence of `Valid` when two key functions agree on `[base, base + 2 ^ d)`. -/
theorem valid_congr {d : ℕ} {base : ℕ} {f g : ℕ → WithTop ℝ} {t : TourneyTree d}
    (ht : Valid base f t) (hfg : ∀ j, base ≤ j → j < base + 2 ^ d → f j = g j) :
    Valid base g t := by
  induction t generalizing base with
  | leaf idx key =>
    rcases ht with ⟨rfl, rfl⟩
    exact ⟨rfl, hfg idx le_rfl (by omega)⟩
  | @node d' bi bk l r ihl ihr =>
    rcases ht with ⟨hl, hr, hmin⟩
    have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
    refine ⟨ihl hl (fun j h1 h2 ↦ hfg j h1 (by omega)),
      ihr hr (fun j h1 h2 ↦ hfg j (by omega) (by omega)), hmin⟩

/-- `updateM` preserves `Valid` with `Function.update f (base + offset) val`. -/
theorem updateM_valid {d : ℕ} {base : ℕ} {f : ℕ → WithTop ℝ} {t : TourneyTree d}
    (ht : Valid base f t) {offset : ℕ} (hoff : offset < 2 ^ d) (val : WithTop ℝ) :
    Valid base (Function.update f (base + offset) val) (updateM t offset val).ret := by
  induction t generalizing base offset with
  | leaf idx key =>
    rcases ht with ⟨rfl, _⟩
    have ho0 : offset = 0 := by omega
    subst ho0
    simp [updateM, Valid]
  | @node d' bi bk l r ihl ihr =>
    rcases ht with ⟨hl, hr, _⟩
    simp only [updateM]
    by_cases hlt : offset < 2 ^ d'
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      refine mkNode_valid (ihl hl hlt) ?_
      apply valid_congr hr
      intro j hj1 _
      have hne : j ≠ base + offset := by omega
      simp [Function.update, hne]
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
      have hoff' : offset - 2 ^ d' < 2 ^ d' := by omega
      have hidx : base + 2 ^ d' + (offset - 2 ^ d') = base + offset := by omega
      refine mkNode_valid ?_ (hidx ▸ ihr hr hoff')
      apply valid_congr hl
      intro j _ hj2
      have hne : j ≠ base + offset := by omega
      simp [Function.update, hne]

/-- Correctness of `minEntry`: it returns an index in `[base, base + 2 ^ d)` attaining the exact
minimum of `f` over that range. -/
theorem minEntry_spec {d : ℕ} {base : ℕ} {f : ℕ → WithTop ℝ} {t : TourneyTree d}
    (ht : Valid base f t) :
    base ≤ t.minEntry.1 ∧ t.minEntry.1 < base + 2 ^ d ∧
    t.minEntry.2 = f t.minEntry.1 ∧
    ∀ j, base ≤ j → j < base + 2 ^ d → t.minEntry.2 ≤ f j := by
  induction t generalizing base with
  | leaf idx key =>
    rcases ht with ⟨rfl, rfl⟩
    refine ⟨le_rfl, by simp [minEntry], rfl, fun j h1 h2 ↦ ?_⟩
    have hj : j = idx := by omega
    subst hj; exact le_rfl
  | @node d' bi bk l r ihl ihr =>
    rcases ht with ⟨hl, hr, hmin⟩
    obtain ⟨hl1, hl2, hleq, hlmin⟩ := ihl hl
    obtain ⟨hr1, hr2, hreq, hrmin⟩ := ihr hr
    have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
    simp only [minEntry]
    rcases hmin with ⟨rfl, rfl, hlr⟩ | ⟨rfl, rfl, hrl⟩
    · refine ⟨hl1, by omega, hleq, fun j hj1 hj2 ↦ ?_⟩
      by_cases hlt : j < base + 2 ^ d'
      · exact hlmin j hj1 hlt
      · exact le_trans hlr (hrmin j (by omega) (by omega))
    · refine ⟨by omega, by omega, hreq, fun j hj1 hj2 ↦ ?_⟩
      by_cases hlt : j < base + 2 ^ d'
      · exact le_trans hrl (hlmin j hj1 hlt)
      · exact hrmin j (by omega) (by omega)

end TourneyTree

end Papers.arxiv_2105_03545
