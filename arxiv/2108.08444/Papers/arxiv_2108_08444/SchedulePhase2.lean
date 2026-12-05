module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08444.SchedulePhase1

/-!
# Section 3 (Phase 2): Remaining 14-Slot Schedules for `T₁` and `T₂`

This module defines the mirrored 14-slot Phase 2 schedules (`main.tex:401-480`) for:
* `T₁` (`2 * (2m - 3)` black teams): 7-slot decomposition into a 3-edge-coloring of the odd prism
  `C_B □ K₂` plus four bipartite perfect matchings (`F_{+1}, F_{-1}, F_{+2}, F_{-2}`), mirrored.
* `T₂` (`8` gray teams): exact 7-slot single round-robin table from Fig. `second2`
  (`main.tex:464-476`), mirrored.

## Main definitions

* `Papers.arxiv_2108_08444.second2Table`: 7-slot half-schedule for `T₂`.
* `Papers.arxiv_2108_08444.phase2T1Half`: 7-slot half-schedule for `T₁`.
* `Papers.arxiv_2108_08444.phase2Game`: combined 14-slot mirrored Phase 2 schedule.

## Main results

* `Papers.arxiv_2108_08444.second2_props`, `phase2T1Half_props`: irreflexivity, symmetry,
  no-repeater, boundary alternation, and no-three-consecutive-home/away verification.
-/

public section

namespace Papers.arxiv_2108_08444

/-! ### Phase 2 schedule definitions (`main.tex:401-480`) -/

/-- Exact 7-slot single round-robin schedule for the 8 gray teams `T₂` before mirroring
(Fig. `second2`, `main.tex:464-476`). -/
@[expose]
def second2Table (i : Fin 8) (s : Fin 7) : Fin 8 × Bool :=
  match i, s with
  | 0, 0 => (2, true)  | 0, 1 => (3, false) | 0, 2 => (4, true)  | 0, 3 => (1, false)
  | 0, 4 => (5, false) | 0, 5 => (7, true)  | 0, 6 => (6, true)
  | 1, 0 => (3, true)  | 1, 1 => (2, false) | 1, 2 => (5, false) | 1, 3 => (0, true)
  | 1, 4 => (4, true)  | 1, 5 => (6, false) | 1, 6 => (7, true)
  | 2, 0 => (0, false) | 2, 1 => (1, true)  | 2, 2 => (6, true)  | 2, 3 => (3, false)
  | 2, 4 => (7, false) | 2, 5 => (5, true)  | 2, 6 => (4, false)
  | 3, 0 => (1, false) | 3, 1 => (0, true)  | 3, 2 => (7, false) | 3, 3 => (2, true)
  | 3, 4 => (6, true)  | 3, 5 => (4, false) | 3, 6 => (5, false)
  | 4, 0 => (6, true)  | 4, 1 => (7, false) | 4, 2 => (0, false) | 4, 3 => (5, true)
  | 4, 4 => (1, false) | 4, 5 => (3, true)  | 4, 6 => (2, true)
  | 5, 0 => (7, true)  | 5, 1 => (6, false) | 5, 2 => (1, true)  | 5, 3 => (4, false)
  | 5, 4 => (0, true)  | 5, 5 => (2, false) | 5, 6 => (3, true)
  | 6, 0 => (4, false) | 6, 1 => (5, true)  | 6, 2 => (2, false) | 6, 3 => (7, true)
  | 6, 4 => (3, false) | 6, 5 => (1, true)  | 6, 6 => (0, false)
  | 7, 0 => (5, false) | 7, 1 => (4, true)  | 7, 2 => (3, true)  | 7, 3 => (6, false)
  | 7, 4 => (2, true)  | 7, 5 => (0, false) | 7, 6 => (1, false)

/-- Explicit 7-slot half-schedule for `T₁` (`2 * B` black teams, `B = 2m - 3 ≥ 5` odd):
slots `0, 1, 2` are a 3-edge-coloring of the odd prism `C_B □ K₂` (with irregular columns `0, 1`
and period-2 repeating tail `2, …, B - 1`), and slots `3, 4, 5, 6` are the four bipartite
perfect matchings `F_{+1}, F_{-1}, F_{+2}, F_{-2}` (`main.tex:420-446`). -/
@[expose]
def phase2T1Half (m : ℕ) (hm : 4 ≤ m) (s : Fin 7) (p : Fin (2 * m - 3)) (c : Bool) :
    Fin (2 * m - 3) × Bool × Bool :=
  let B := 2 * m - 3
  match s with
  | 0 =>
    if h0 : p.val = 0 then (⟨0, by omega⟩, !c, !c)
    else if hodd : p.val % 2 = 1 then (⟨p.val + 1, by omega⟩, c, !c)
    else (⟨p.val - 1, by omega⟩, c, c)
  | 1 =>
    if h1 : p.val = 1 then (⟨1, by omega⟩, !c, c)
    else if h0 : p.val = 0 then (⟨B - 1, by omega⟩, c, c)
    else if hL : p.val = B - 1 then (⟨0, by omega⟩, c, !c)
    else if hev : p.val % 2 = 0 then (⟨p.val + 1, by omega⟩, c, !c)
    else (⟨p.val - 1, by omega⟩, c, c)
  | 2 =>
    if h0 : p.val = 0 then (⟨1, by omega⟩, c, true)
    else if h1 : p.val = 1 then (⟨0, by omega⟩, c, false)
    else (p, !c, c)
  | 3 =>
    if !c then (⟨(p.val + 1) % B, Nat.mod_lt _ (by omega)⟩, true, true)
    else (⟨(p.val + B - 1) % B, Nat.mod_lt _ (by omega)⟩, false, false)
  | 4 =>
    if !c then (⟨(p.val + B - 1) % B, Nat.mod_lt _ (by omega)⟩, true, false)
    else (⟨(p.val + 1) % B, Nat.mod_lt _ (by omega)⟩, false, true)
  | 5 =>
    if !c then (⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩, true, true)
    else (⟨(p.val + B - 2) % B, Nat.mod_lt _ (by omega)⟩, false, false)
  | 6 =>
    if !c then (⟨(p.val + B - 2) % B, Nat.mod_lt _ (by omega)⟩, true, false)
    else (⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩, false, true)

/-- Phase 2 game assignment (`14` slots = `7` slots followed by their venue-flipped mirror) on
`Fin (4 * m + 2)`, scheduling `T₁` and `T₂` independently (`main.tex:401-480`). -/
@[expose]
def phase2Game (m : ℕ) (hm : 4 ≤ m) (s : Fin 14) (i : Fin (4 * m + 2)) : Fin (4 * m + 2) × Bool :=
  let halfSlot : Fin 7 := ⟨s.val % 7, Nat.mod_lt _ (by omega)⟩
  let mirror : Bool := decide (7 ≤ s.val)
  if hi : i.val < 4 * m - 6 then
    let p : Fin (2 * m - 3) := ⟨i.val / 2, by omega⟩
    let c : Bool := decide (i.val % 2 = 1)
    let res := phase2T1Half m hm halfSlot p c
    (blackTeam m res.1 res.2.1, xor res.2.2 mirror)
  else
    let j : Fin 8 := ⟨i.val - (4 * m - 6), by omega⟩
    let res := second2Table j halfSlot
    (grayTeam m res.1, xor res.2 mirror)


/-! ### Phase 2 properties (symmetry, no-self, no-repeater, and at-most-2 HAPs) -/

private theorem second2_norep : ∀ (i : Fin 8) (sf : Fin 6),
    (second2Table i ⟨sf.val, by omega⟩).1 ≠ (second2Table i ⟨sf.val + 1, by omega⟩).1 := by
  decide

private theorem second2_no3 : ∀ (i : Fin 8) (sf : Fin 12),
    let h (t : Fin 14) : Bool :=
      xor (second2Table i ⟨t.val % 7, Nat.mod_lt _ (by omega)⟩).2 (decide (7 ≤ t.val))
    ¬(h ⟨sf.val, by omega⟩ = h ⟨sf.val + 1, by omega⟩ ∧
      h ⟨sf.val + 1, by omega⟩ = h ⟨sf.val + 2, by omega⟩) := by
  decide

private def phase2T1Pat (cls : Fin 4) (c : Bool) (t : Fin 7) : Bool :=
  match cls, c, t with
  | 0, false, 0 => true  | 0, false, 1 => false | 0, false, 2 => true
  | 0, false, 3 => true  | 0, false, 4 => false | 0, false, 5 => true  | 0, false, 6 => false
  | 1, false, 0 => true  | 1, false, 1 => false | 1, false, 2 => false
  | 1, false, 3 => true  | 1, false, 4 => false | 1, false, 5 => true  | 1, false, 6 => false
  | 2, false, 0 => false | 2, false, 1 => true  | 2, false, 2 => false
  | 2, false, 3 => true  | 2, false, 4 => false | 2, false, 5 => true  | 2, false, 6 => false
  | 3, false, 0 => true  | 3, false, 1 => false | 3, false, 2 => false
  | 3, false, 3 => true  | 3, false, 4 => false | 3, false, 5 => true  | 3, false, 6 => false
  | 0, true,  0 => false | 0, true,  1 => true  | 0, true,  2 => true
  | 0, true,  3 => false | 0, true,  4 => true  | 0, true,  5 => false | 0, true,  6 => true
  | 1, true,  0 => false | 1, true,  1 => true  | 1, true,  2 => false
  | 1, true,  3 => false | 1, true,  4 => true  | 1, true,  5 => false | 1, true,  6 => true
  | 2, true,  0 => true  | 2, true,  1 => false | 2, true,  2 => true
  | 2, true,  3 => false | 2, true,  4 => true  | 2, true,  5 => false | 2, true,  6 => true
  | 3, true,  0 => false | 3, true,  1 => true  | 3, true,  2 => true
  | 3, true,  3 => false | 3, true,  4 => true  | 3, true,  5 => false | 3, true,  6 => true

private theorem phase2T1Pat_no3 : ∀ (cls : Fin 4) (c : Bool) (sf : Fin 12),
    let f (t : Fin 14) : Bool :=
      xor (phase2T1Pat cls c ⟨t.val % 7, Nat.mod_lt _ (by omega)⟩) (decide (7 ≤ t.val))
    ¬(f ⟨sf.val, by omega⟩ = f ⟨sf.val + 1, by omega⟩ ∧
      f ⟨sf.val + 1, by omega⟩ = f ⟨sf.val + 2, by omega⟩) := by
  decide

theorem second2_props :
    (∀ i s, (second2Table i s).1 ≠ i) ∧
    (∀ i s, (second2Table (second2Table i s).1 s).1 = i ∧
      (second2Table (second2Table i s).1 s).2 = !(second2Table i s).2) ∧
    (∀ i j, i ≠ j → ∃ s : Fin 7, (second2Table i s).1 = j) ∧
    (∀ i (s : ℕ) (hs : s + 1 < 7),
      (second2Table i ⟨s, by omega⟩).1 ≠ (second2Table i ⟨s + 1, hs⟩).1) ∧
    (∀ i, (second2Table i 6).1 ≠ (second2Table i 0).1) ∧
    (∀ i, (second2Table i 0).2 ≠ (second2Table i 1).2) ∧
    (∀ i (s : ℕ) (hs : s + 2 < 14),
      let h (t : Fin 14) : Bool :=
        xor (second2Table i ⟨t.val % 7, Nat.mod_lt _ (by omega)⟩).2 (decide (7 ≤ t.val))
      ¬(h ⟨s, by omega⟩ = h ⟨s + 1, by omega⟩ ∧
        h ⟨s + 1, by omega⟩ = h ⟨s + 2, by omega⟩)) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, ?_⟩
  · intro i s hs
    exact second2_norep i ⟨s, by omega⟩
  · intro i s hs
    exact second2_no3 i ⟨s, by omega⟩

theorem phase2T1Half_props {m : ℕ} (hm : 4 ≤ m) (p : Fin (2 * m - 3)) (c : Bool) :
    (∀ s : Fin 7, (phase2T1Half m hm s p c).1 ≠ p ∨ (phase2T1Half m hm s p c).2.1 ≠ c) ∧
    (∀ s : Fin 7,
      let q := phase2T1Half m hm s p c
      phase2T1Half m hm s q.1 q.2.1 = (p, c, !q.2.2)) ∧
    (∀ s : Fin 6,
      let q1 := phase2T1Half m hm ⟨s.val, by omega⟩ p c
      let q2 := phase2T1Half m hm ⟨s.val + 1, by omega⟩ p c
      q1.1 ≠ q2.1 ∨ q1.2.1 ≠ q2.2.1) ∧
    ((phase2T1Half m hm 6 p c).1 ≠ (phase2T1Half m hm 0 p c).1 ∨
      (phase2T1Half m hm 6 p c).2.1 ≠ (phase2T1Half m hm 0 p c).2.1) ∧
    (phase2T1Half m hm 0 p c).2.2 ≠ (phase2T1Half m hm 1 p c).2.2 ∧
    (∀ (s : ℕ) (hs : s + 2 < 14),
      let h (t : Fin 14) : Bool :=
        xor (phase2T1Half m hm ⟨t.val % 7, Nat.mod_lt _ (by omega)⟩ p c).2.2 (decide (7 ≤ t.val))
      ¬(h ⟨s, by omega⟩ = h ⟨s + 1, by omega⟩ ∧
        h ⟨s + 1, by omega⟩ = h ⟨s + 2, by omega⟩)) := by
  have hB : 5 ≤ 2 * m - 3 := by omega
  have hBodd : (2 * m - 3) % 2 = 1 := by omega
  have hp : p.val < 2 * m - 3 := p.isLt
  have fin7_cases : ∀ s : Fin 7,
      s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by decide
  have fin6_cases : ∀ s : Fin 6,
      s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by decide
  have hmod_ne : ∀ (a k : ℕ), 0 < k → k < 2 * m - 3 →
      (a + k) % (2 * m - 3) ≠ a % (2 * m - 3) := by
    intro a k hk1 hk2 heq
    have h1 : (a % (2 * m - 3) + k) % (2 * m - 3) = a % (2 * m - 3) := by
      rw [Nat.mod_add_mod]; exact heq
    have ha : a % (2 * m - 3) < 2 * m - 3 := Nat.mod_lt _ (by omega)
    by_cases hlt : a % (2 * m - 3) + k < 2 * m - 3
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hlt' : a % (2 * m - 3) + k - (2 * m - 3) < 2 * m - 3 := by omega
      rw [show a % (2 * m - 3) + k =
          (a % (2 * m - 3) + k - (2 * m - 3)) + (2 * m - 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt'] at h1
      omega
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_, fun s hs => ?_⟩
  · -- no self
    rcases fin7_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [phase2T1Half]
      split_ifs with h0 hodd
      · right; cases c <;> simp
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [phase2T1Half]
      split_ifs with h1 h0 hL hev
      · right; cases c <;> simp
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [phase2T1Half]
      split_ifs with h0 h1
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
      · left; intro h; have := congrArg Fin.val h; dsimp at this; omega
      · right; cases c <;> simp
    · simp only [phase2T1Half]; right; cases c <;> simp
    · simp only [phase2T1Half]; right; cases c <;> simp
    · simp only [phase2T1Half]; right; cases c <;> simp
    · simp only [phase2T1Half]; right; cases c <;> simp
  · -- symmetry & opposite home/away
    rcases fin7_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases h0 : p.val = 0
      · simp only [phase2T1Half, h0, ↓reduceDIte, Bool.not_not]
        exact Prod.ext (Fin.ext h0.symm) rfl
      · by_cases hodd : p.val % 2 = 1
        · have hne0 : p.val + 1 ≠ 0 := by omega
          have hev : ¬((p.val + 1) % 2 = 1) := by omega
          simp only [phase2T1Half, h0, hodd, hne0, hev, ↓reduceDIte, Bool.not_not]
          exact Prod.ext (Fin.ext (by simp)) rfl
        · have hne0 : p.val - 1 ≠ 0 := by omega
          have hodd' : (p.val - 1) % 2 = 1 := by omega
          simp only [phase2T1Half, h0, hodd, hne0, hodd', ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · by_cases h1 : p.val = 1
      · simp only [phase2T1Half, h1, ↓reduceDIte, Bool.not_not]
        exact Prod.ext (Fin.ext h1.symm) rfl
      · by_cases h0 : p.val = 0
        · have h01 : (0 : ℕ) ≠ 1 := by omega
          have hB1 : 2 * m - 3 - 1 ≠ 1 := by omega
          have hB0 : 2 * m - 3 - 1 ≠ 0 := by omega
          simp only [phase2T1Half, h0, h01, hB1, hB0, ↓reduceDIte]
          exact Prod.ext (Fin.ext h0.symm) rfl
        · by_cases hL : p.val = 2 * m - 3 - 1
          · have h01 : (0 : ℕ) ≠ 1 := by omega
            have hB1 : 2 * m - 3 - 1 ≠ 1 := by omega
            have hB0 : 2 * m - 3 - 1 ≠ 0 := by omega
            simp only [phase2T1Half, hL, h01, hB1, hB0, ↓reduceDIte, Bool.not_not]
            exact Prod.ext (Fin.ext hL.symm) rfl
          · by_cases hev : p.val % 2 = 0
            · have h1' : p.val + 1 ≠ 1 := by omega
              have h0' : p.val + 1 ≠ 0 := by omega
              have hL' : p.val + 1 ≠ 2 * m - 3 - 1 := by omega
              have hev' : ¬((p.val + 1) % 2 = 0) := by omega
              simp only [phase2T1Half, h1, h0, hL, hev, h1', h0', hL', hev', ↓reduceDIte,
                Bool.not_not]
              exact Prod.ext (Fin.ext (by simp)) rfl
            · have h1' : p.val - 1 ≠ 1 := by omega
              have h0' : p.val - 1 ≠ 0 := by omega
              have hL' : p.val - 1 ≠ 2 * m - 3 - 1 := by omega
              have hev' : (p.val - 1) % 2 = 0 := by omega
              simp only [phase2T1Half, h1, h0, hL, hev, h1', h0', hL', hev', ↓reduceDIte]
              exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · by_cases h0 : p.val = 0
      · have h10 : (1 : ℕ) ≠ 0 := by omega
        simp only [phase2T1Half, h0, h10, ↓reduceDIte, Bool.not_true]
        exact Prod.ext (Fin.ext h0.symm) rfl
      · by_cases h1 : p.val = 1
        · have h10 : (1 : ℕ) ≠ 0 := by omega
          simp only [phase2T1Half, h1, h10, ↓reduceDIte]
          exact Prod.ext (Fin.ext h1.symm) rfl
        · simp only [phase2T1Half, h0, h1, ↓reduceDIte, Bool.not_not]
    · cases c
      · simp only [phase2T1Half, Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        have h1 : (p.val + 1) % (2 * m - 3) + (2 * m - 3) - 1 =
            (p.val + 1) % (2 * m - 3) + (2 * m - 3 - 1) := by omega
        rw [h1, Nat.mod_add_mod,
          show p.val + 1 + (2 * m - 3 - 1) = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · simp only [phase2T1Half, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        rw [Nat.mod_add_mod,
          show p.val + (2 * m - 3) - 1 + 1 = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    · cases c
      · simp only [phase2T1Half, Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        rw [Nat.mod_add_mod,
          show p.val + (2 * m - 3) - 1 + 1 = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · simp only [phase2T1Half, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        have h1 : (p.val + 1) % (2 * m - 3) + (2 * m - 3) - 1 =
            (p.val + 1) % (2 * m - 3) + (2 * m - 3 - 1) := by omega
        rw [h1, Nat.mod_add_mod,
          show p.val + 1 + (2 * m - 3 - 1) = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    · cases c
      · simp only [phase2T1Half, Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        have h1 : (p.val + 2) % (2 * m - 3) + (2 * m - 3) - 2 =
            (p.val + 2) % (2 * m - 3) + (2 * m - 3 - 2) := by omega
        rw [h1, Nat.mod_add_mod,
          show p.val + 2 + (2 * m - 3 - 2) = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · simp only [phase2T1Half, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        rw [Nat.mod_add_mod,
          show p.val + (2 * m - 3) - 2 + 2 = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    · cases c
      · simp only [phase2T1Half, Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        rw [Nat.mod_add_mod,
          show p.val + (2 * m - 3) - 2 + 2 = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · simp only [phase2T1Half, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp
        have h1 : (p.val + 2) % (2 * m - 3) + (2 * m - 3) - 2 =
            (p.val + 2) % (2 * m - 3) + (2 * m - 3 - 2) := by omega
        rw [h1, Nat.mod_add_mod,
          show p.val + 2 + (2 * m - 3 - 2) = p.val + (2 * m - 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  · -- no repeater within slots 0..6
    rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    · -- slot 0 vs slot 1
      change (phase2T1Half m hm 0 p c).1 ≠ (phase2T1Half m hm 1 p c).1 ∨
        (phase2T1Half m hm 0 p c).2.1 ≠ (phase2T1Half m hm 1 p c).2.1
      left; simp only [phase2T1Half]
      split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
    · -- slot 1 vs slot 2
      change (phase2T1Half m hm 1 p c).1 ≠ (phase2T1Half m hm 2 p c).1 ∨
        (phase2T1Half m hm 1 p c).2.1 ≠ (phase2T1Half m hm 2 p c).2.1
      left; simp only [phase2T1Half]
      split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
    · -- slot 2 vs slot 3
      change (phase2T1Half m hm 2 p c).1 ≠ (phase2T1Half m hm 3 p c).1 ∨
        (phase2T1Half m hm 2 p c).2.1 ≠ (phase2T1Half m hm 3 p c).2.1
      simp only [phase2T1Half]
      by_cases h0 : p.val = 0
      · simp only [h0, ↓reduceDIte]; right; cases c <;> simp
      · by_cases h1 : p.val = 1
        · simp only [h1, ↓reduceDIte]; right; cases c <;> simp
        · simp only [h0, h1, ↓reduceDIte]; left
          cases c
          · simp only [Bool.not_false, ↓reduceIte]
            intro h; have hv := congrArg Fin.val h; dsimp at hv
            by_cases hlast : p.val + 1 < 2 * m - 3
            · rw [Nat.mod_eq_of_lt hlast] at hv; omega
            · rw [show p.val + 1 = 2 * m - 3 by omega, Nat.mod_self] at hv; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            intro h; have hv := congrArg Fin.val h; dsimp at hv
            have hlt' : p.val - 1 < 2 * m - 3 := by omega
            rw [show p.val + (2 * m - 3) - 1 = (p.val - 1) + (2 * m - 3) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt'] at hv
            omega
    · -- slot 3 vs slot 4: (p+1)%B ≠ (p+B-1)%B since B ≥ 5
      change (phase2T1Half m hm 3 p c).1 ≠ (phase2T1Half m hm 4 p c).1 ∨
        (phase2T1Half m hm 3 p c).2.1 ≠ (phase2T1Half m hm 4 p c).2.1
      left
      have heq2 : (p.val + (2 * m - 3) - 1 + 2) % (2 * m - 3) = (p.val + 1) % (2 * m - 3) := by
        rw [show p.val + (2 * m - 3) - 1 + 2 = (p.val + 1) + (2 * m - 3) by omega,
          Nat.add_mod_right]
      cases c <;> simp only [phase2T1Half, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      · intro h; have hv := congrArg Fin.val h; dsimp at hv
        exact hmod_ne (p.val + (2 * m - 3) - 1) 2 (by omega) (by omega) (heq2.trans hv)
      · intro h; have hv := congrArg Fin.val h; dsimp at hv
        exact hmod_ne (p.val + (2 * m - 3) - 1) 2 (by omega) (by omega) (heq2.trans hv.symm)
    · -- slot 4 vs slot 5: (p+B-1)%B ≠ (p+2)%B and (p+1)%B ≠ (p+B-2)%B since B ≥ 5
      change (phase2T1Half m hm 4 p c).1 ≠ (phase2T1Half m hm 5 p c).1 ∨
        (phase2T1Half m hm 4 p c).2.1 ≠ (phase2T1Half m hm 5 p c).2.1
      left
      cases c <;> simp only [phase2T1Half, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      · intro h; have hv := congrArg Fin.val h; dsimp at hv
        have heq3 : (p.val + (2 * m - 3) - 1 + 3) % (2 * m - 3) = (p.val + 2) % (2 * m - 3) := by
          rw [show p.val + (2 * m - 3) - 1 + 3 = (p.val + 2) + (2 * m - 3) by omega,
            Nat.add_mod_right]
        exact hmod_ne (p.val + (2 * m - 3) - 1) 3 (by omega) (by omega) (heq3.trans hv.symm)
      · intro h; have hv := congrArg Fin.val h; dsimp at hv
        have heq3 : (p.val + (2 * m - 3) - 2 + 3) % (2 * m - 3) = (p.val + 1) % (2 * m - 3) := by
          rw [show p.val + (2 * m - 3) - 2 + 3 = (p.val + 1) + (2 * m - 3) by omega,
            Nat.add_mod_right]
        exact hmod_ne (p.val + (2 * m - 3) - 2) 3 (by omega) (by omega) (heq3.trans hv)
    · -- slot 5 vs slot 6: (p+2)%B ≠ (p+B-2)%B since B ≥ 5
      change (phase2T1Half m hm 5 p c).1 ≠ (phase2T1Half m hm 6 p c).1 ∨
        (phase2T1Half m hm 5 p c).2.1 ≠ (phase2T1Half m hm 6 p c).2.1
      left
      have heq4 : (p.val + (2 * m - 3) - 2 + 4) % (2 * m - 3) = (p.val + 2) % (2 * m - 3) := by
        rw [show p.val + (2 * m - 3) - 2 + 4 = (p.val + 2) + (2 * m - 3) by omega,
          Nat.add_mod_right]
      cases c <;> simp only [phase2T1Half, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      · intro h; have hv := congrArg Fin.val h; dsimp at hv
        exact hmod_ne (p.val + (2 * m - 3) - 2) 4 (by omega) (by omega) (heq4.trans hv)
      · intro h; have hv := congrArg Fin.val h; dsimp at hv
        exact hmod_ne (p.val + (2 * m - 3) - 2) 4 (by omega) (by omega) (heq4.trans hv.symm)
  · -- slot 6 vs slot 0 (mirror boundary)
    simp only [phase2T1Half]
    by_cases h0 : p.val = 0
    · left; cases c
      · simp only [h0, ↓reduceDIte, Bool.not_false, ↓reduceIte]
        intro h; have hv := congrArg Fin.val h; dsimp at hv
        have hlt' : 2 * m - 3 - 2 < 2 * m - 3 := by omega
        rw [show 0 + (2 * m - 3) - 2 = 2 * m - 3 - 2 by omega, Nat.mod_eq_of_lt hlt'] at hv
        omega
      · simp only [h0, ↓reduceDIte, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        intro h; have hv := congrArg Fin.val h; dsimp at hv
        have hlt' : 2 < 2 * m - 3 := by omega
        rw [Nat.mod_eq_of_lt hlt'] at hv
        omega
    · right; cases c <;>
        simp only [h0, ↓reduceDIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] <;>
        split_ifs <;> simp
  · -- slots 0 and 1 alternate (compatible with Phase 1 end!)
    simp only [phase2T1Half]
    split_ifs <;> first | omega | (cases c <;> simp)
  · -- no 3 consecutive H or A in the 14 mirrored slots
    -- Classify (p, c) into one of the 8 finite HAP7 classes!
    have hbool : ∀ t : Fin 7, (phase2T1Half m hm t p c).2.2 =
        phase2T1Pat (if p.val = 0 then (0 : Fin 4) else if p.val = 1 then 1
          else if p.val % 2 = 0 then 2 else 3) c t := by
      intro t
      rcases fin7_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases h0 : p.val = 0
        · cases c <;> simp [phase2T1Half, phase2T1Pat, h0]
        · by_cases h1 : p.val = 1
          · cases c <;> simp [phase2T1Half, phase2T1Pat, h1]
          · by_cases hev : p.val % 2 = 0
            · cases c <;> simp [phase2T1Half, phase2T1Pat, h0, h1, hev]
            · have hodd : p.val % 2 = 1 := by omega
              cases c <;> simp [phase2T1Half, phase2T1Pat, h0, h1, hodd]
      · by_cases h0 : p.val = 0
        · cases c <;> simp [phase2T1Half, phase2T1Pat, h0]
        · by_cases h1 : p.val = 1
          · cases c <;> simp [phase2T1Half, phase2T1Pat, h1]
          · by_cases hev : p.val % 2 = 0
            · by_cases hL : p.val = 2 * m - 3 - 1
              · have hB1 : 2 * m - 3 ≠ 2 := by omega
                have hB0 : 2 * m - 3 - 1 ≠ 0 := by omega
                have hBev : (2 * m - 3 - 1) % 2 = 0 := by omega
                cases c <;> simp [phase2T1Half, phase2T1Pat, hL, hB1, hB0, hBev]
              · cases c <;> simp [phase2T1Half, phase2T1Pat, h0, h1, hev, hL]
            · have hneL : p.val ≠ 2 * m - 3 - 1 := by omega
              cases c <;> simp [phase2T1Half, phase2T1Pat, h0, h1, hev, hneL]
      · by_cases h0 : p.val = 0
        · cases c <;> simp [phase2T1Half, phase2T1Pat, h0]
        · by_cases h1 : p.val = 1
          · cases c <;> simp [phase2T1Half, phase2T1Pat, h1]
          · split_ifs <;> cases c <;> simp [phase2T1Half, phase2T1Pat, h0, h1]
      · split_ifs <;> cases c <;> simp [phase2T1Half, phase2T1Pat]
      · split_ifs <;> cases c <;> simp [phase2T1Half, phase2T1Pat]
      · split_ifs <;> cases c <;> simp [phase2T1Half, phase2T1Pat]
      · split_ifs <;> cases c <;> simp [phase2T1Half, phase2T1Pat]
    dsimp only
    rw [hbool, hbool, hbool]
    generalize (if p.val = 0 then (0 : Fin 4) else if p.val = 1 then 1
                else if p.val % 2 = 0 then 2 else 3) = cls
    exact phase2T1Pat_no3 cls c ⟨s, by omega⟩

/-! ### Semantic API lemmas for `phase2Game` and `phase2T1Half` -/

theorem phase2Game_black (m : ℕ) (hm : 4 ≤ m) (s : Fin 14) (p : Fin (2 * m - 3)) (c : Bool) :
    let res := phase2T1Half m hm ⟨s.val % 7, Nat.mod_lt _ (by omega)⟩ p c
    phase2Game m hm s (blackTeam m p c) =
      (blackTeam m res.1 res.2.1, xor res.2.2 (decide (7 ≤ s.val))) := by
  unfold phase2Game
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two]

theorem phase2Game_gray (m : ℕ) (hm : 4 ≤ m) (s : Fin 14) (j : Fin 8) :
    let res := second2Table j ⟨s.val % 7, Nat.mod_lt _ (by omega)⟩
    phase2Game m hm s (grayTeam m j) =
      (grayTeam m res.1, xor res.2 (decide (7 ≤ s.val))) := by
  unfold phase2Game
  have hge : ¬((grayTeam m j).val < 4 * m - 6) := by rw [grayTeam_val hm]; omega
  have hsub : (⟨(grayTeam m j).val - (4 * m - 6), by omega⟩ : Fin 8) = j :=
    Fin.ext (by dsimp; rw [grayTeam_val hm]; omega)
  simp only [hge, ↓reduceDIte, hsub]

theorem phase2Game_mirror_fst (m : ℕ) (hm : 4 ≤ m) (s7 : Fin 7) (i : Fin (4 * m + 2)) :
    (phase2Game m hm ⟨7 + s7.val, by omega⟩ i).1 =
      (phase2Game m hm ⟨s7.val, by omega⟩ i).1 := by
  unfold phase2Game
  have hmod : (7 + s7.val) % 7 = s7.val % 7 := by omega
  simp only [hmod]
  split_ifs <;> rfl

theorem phase2Game_mirror_snd (m : ℕ) (hm : 4 ≤ m) (s7 : Fin 7) (i : Fin (4 * m + 2)) :
    (phase2Game m hm ⟨7 + s7.val, by omega⟩ i).2 =
      !(phase2Game m hm ⟨s7.val, by omega⟩ i).2 := by
  unfold phase2Game
  have hmod : (7 + s7.val) % 7 = s7.val % 7 := by omega
  have hge7 : 7 ≤ 7 + s7.val := by omega
  have hlt7 : ¬(7 ≤ s7.val) := by omega
  simp only [hmod, hge7, hlt7, decide_true, decide_false, Bool.xor_true, Bool.xor_false]
  split_ifs <;> rfl

theorem phase2Game_no_self {m : ℕ} (hm : 4 ≤ m) (s : Fin 14) (i : Fin (4 * m + 2)) :
    (phase2Game m hm s i).1 ≠ i := by
  unfold phase2Game
  by_cases hi : i.val < 4 * m - 6
  · simp only [hi, ↓reduceDIte]
    let p : Fin (2 * m - 3) := ⟨i.val / 2, by omega⟩
    let ci : Bool := decide (i.val % 2 = 1)
    let s7 : Fin 7 := ⟨s.val % 7, Nat.mod_lt _ (by omega)⟩
    have hi_eq : i = blackTeam m p ci := by
      apply Fin.ext; simp only [blackTeam_val, p, ci]
      by_cases hm1 : i.val % 2 = 1 <;> simp [hm1] <;> omega
    intro heq
    obtain ⟨hp, hc⟩ := blackTeam_inj (heq.trans hi_eq)
    rcases (phase2T1Half_props hm p ci).1 s7 with hne | hne
    · exact hne hp
    · exact hne hc
  · simp only [hi, ↓reduceDIte]
    let j : Fin 8 := ⟨i.val - (4 * m - 6), by omega⟩
    have hi_eq : i = grayTeam m j := Fin.ext (by simp only [grayTeam_val hm, j]; omega)
    intro heq
    exact second2_props.1 j _ (grayTeam_inj hm (heq.trans hi_eq))

theorem phase2Game_symm {m : ℕ} (hm : 4 ≤ m) (s : Fin 14) (i : Fin (4 * m + 2)) :
    (phase2Game m hm s (phase2Game m hm s i).1).1 = i ∧
    (phase2Game m hm s (phase2Game m hm s i).1).2 = !(phase2Game m hm s i).2 := by
  let s7 : Fin 7 := ⟨s.val % 7, Nat.mod_lt _ (by omega)⟩
  let mir : Bool := decide (7 ≤ s.val)
  by_cases hi : i.val < 4 * m - 6
  · let p : Fin (2 * m - 3) := ⟨i.val / 2, by omega⟩
    let ci : Bool := decide (i.val % 2 = 1)
    let q := phase2T1Half m hm s7 p ci
    have h1 : phase2Game m hm s i = (blackTeam m q.1 q.2.1, xor q.2.2 mir) := by
      unfold phase2Game; simp only [hi, ↓reduceDIte]; rfl
    rw [h1]
    have h2 : phase2Game m hm s (blackTeam m q.1 q.2.1) =
        (blackTeam m (phase2T1Half m hm s7 q.1 q.2.1).1 (phase2T1Half m hm s7 q.1 q.2.1).2.1,
         xor (phase2T1Half m hm s7 q.1 q.2.1).2.2 mir) := by
      rw [phase2Game_black]
    rw [h2, (phase2T1Half_props hm p ci).2.1 s7]
    refine ⟨?_, ?_⟩
    · apply Fin.ext; simp only [blackTeam_val, p, ci]
      by_cases hm1 : i.val % 2 = 1 <;> simp [hm1] <;> omega
    · cases q.2.2 <;> cases mir <;> rfl
  · let j : Fin 8 := ⟨i.val - (4 * m - 6), by omega⟩
    have h1 : phase2Game m hm s i =
        (grayTeam m (second2Table j s7).1, xor (second2Table j s7).2 mir) := by
      unfold phase2Game; simp only [hi, ↓reduceDIte]; rfl
    rw [h1]
    have h2 : phase2Game m hm s (grayTeam m (second2Table j s7).1) =
        (grayTeam m (second2Table (second2Table j s7).1 s7).1,
         xor (second2Table (second2Table j s7).1 s7).2 mir) := by
      rw [phase2Game_gray]
    rw [h2, (second2_props.2.1 j s7).1, (second2_props.2.1 j s7).2]
    refine ⟨Fin.ext (by simp only [grayTeam_val hm, j]; omega), ?_⟩
    cases (second2Table j s7).2 <;> cases mir <;> rfl

theorem phase2Game_no_three_eq {m : ℕ} (hm : 4 ≤ m) (i : Fin (4 * m + 2))
    (u : ℕ) (hu : u + 2 < 14) :
    ¬((phase2Game m hm ⟨u, by omega⟩ i).2 = (phase2Game m hm ⟨u + 1, by omega⟩ i).2 ∧
      (phase2Game m hm ⟨u + 1, by omega⟩ i).2 = (phase2Game m hm ⟨u + 2, hu⟩ i).2) := by
  intro ⟨heq1, heq2⟩
  unfold phase2Game at heq1 heq2
  by_cases hi : i.val < 4 * m - 6
  · simp only [hi, ↓reduceDIte] at heq1 heq2
    exact (phase2T1Half_props hm ⟨i.val / 2, by omega⟩ (decide (i.val % 2 = 1))).2.2.2.2.2
      u hu ⟨heq1, heq2⟩
  · simp only [hi, ↓reduceDIte] at heq1 heq2
    exact second2_props.2.2.2.2.2.2 ⟨i.val - (4 * m - 6), by omega⟩ u hu ⟨heq1, heq2⟩

theorem phase2Game_zero_one_snd_ne {m : ℕ} (hm : 4 ≤ m) (i : Fin (4 * m + 2)) :
    (phase2Game m hm 0 i).2 ≠ (phase2Game m hm 1 i).2 := by
  intro heq
  unfold phase2Game at heq
  by_cases hi : i.val < 4 * m - 6
  · simp only [hi, ↓reduceDIte] at heq
    have halt := (phase2T1Half_props hm ⟨i.val / 2, by omega⟩
      (decide (i.val % 2 = 1))).2.2.2.2.1
    exact halt (by simpa using heq)
  · simp only [hi, ↓reduceDIte] at heq
    have halt := second2_props.2.2.2.2.2.1 ⟨i.val - (4 * m - 6), by omega⟩
    exact halt (by simpa using heq)

theorem phase2Game_no_repeater {m : ℕ} (hm : 4 ≤ m) (i : Fin (4 * m + 2))
    (u : ℕ) (hu : u + 1 < 14) :
    (phase2Game m hm ⟨u, by omega⟩ i).1 ≠ (phase2Game m hm ⟨u + 1, hu⟩ i).1 := by
  unfold phase2Game
  by_cases hi : i.val < 4 * m - 6
  · simp only [hi, ↓reduceDIte]
    intro heq
    obtain ⟨hp, hc⟩ := blackTeam_inj heq
    by_cases hu6 : u = 6
    · have hm0 : (u + 1) % 7 = 0 := by omega
      have h6 : (⟨u % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 := Fin.ext (by dsimp; omega)
      have h0 : (⟨(u + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := Fin.ext hm0
      rw [h6, h0] at hp hc
      rcases (phase2T1Half_props hm ⟨i.val / 2, by omega⟩
        (decide (i.val % 2 = 1))).2.2.2.1 with hne | hne
      · exact hne hp
      · exact hne hc
    · have hm1 : (u + 1) % 7 = u % 7 + 1 := by omega
      have hlt6 : u % 7 < 6 := by omega
      have hs1 : (⟨(u + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨u % 7 + 1, by omega⟩ :=
        Fin.ext hm1
      rw [hs1] at hp hc
      rcases (phase2T1Half_props hm ⟨i.val / 2, by omega⟩
        (decide (i.val % 2 = 1))).2.2.1 ⟨u % 7, hlt6⟩ with hne | hne
      · exact hne hp
      · exact hne hc
  · simp only [hi, ↓reduceDIte]
    intro heq
    have hj := grayTeam_inj hm heq
    by_cases hu6 : u = 6
    · have h6 : (⟨u % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 := Fin.ext (by dsimp; omega)
      have h0 : (⟨(u + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := Fin.ext (by dsimp; omega)
      rw [h6, h0] at hj
      exact second2_props.2.2.2.2.1 ⟨i.val - (4 * m - 6), by omega⟩ hj
    · have hm1 : (u + 1) % 7 = u % 7 + 1 := by omega
      have hlt6 : u % 7 + 1 < 7 := by omega
      have hs1 : (⟨(u + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨u % 7 + 1, hlt6⟩ :=
        Fin.ext hm1
      rw [hs1] at hj
      exact second2_props.2.2.2.1 ⟨i.val - (4 * m - 6), by omega⟩ (u % 7) hlt6 hj

theorem phase2T1Half_zero_diff {m : ℕ} (hm : 4 ≤ m) (q : Fin (2 * m - 3)) (c : Bool) :
    let B := 2 * m - 3
    ((phase2T1Half m hm 0 q c).1.val + B - q.val) % B ≤ 1 ∨
    ((phase2T1Half m hm 0 q c).1.val + B - q.val) % B = B - 1 := by
  intro B
  simp only [phase2T1Half]
  have hq := q.isLt
  split_ifs with h0 hodd
  · left; rw [h0]; simp
  · left; dsimp
    rw [show q.val + 1 + B - q.val = 1 + B by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · right; dsimp
    rw [show q.val - 1 + B - q.val = B - 1 by omega, Nat.mod_eq_of_lt (by omega)]

theorem phase2T1Half_slot012_perm {m : ℕ} (hm : 4 ≤ m) (p : Fin (2 * m - 3)) (c : Bool) :
    let B := 2 * m - 3
    let nxt1 : Fin B := ⟨(p.val + 1) % B, Nat.mod_lt _ (by omega)⟩
    let prv1 : Fin B := ⟨(p.val + B - 1) % B, Nat.mod_lt _ (by omega)⟩
    let opp (s : Fin 7) : Fin B × Bool :=
      ((phase2T1Half m hm s p c).1, (phase2T1Half m hm s p c).2.1)
    [opp 0, opp 1, opp 2].Perm [(p, !c), (nxt1, c), (prv1, c)] := by
  intro B nxt1 prv1 opp
  have hB : 5 ≤ B := by omega
  have hp := p.isLt
  by_cases hp0 : p.val = 0
  · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
    have hn1 : nxt1 = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [nxt1]; rw [hp0, Nat.mod_eq_of_lt (by omega)])
    have hp1 : prv1 = ⟨B - 1, by omega⟩ :=
      Fin.ext (by dsimp [prv1]; rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    have h0 : opp 0 = (p, !c) := by
      dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
      exact Prod.ext hp_eq.symm rfl
    have h1 : opp 1 = (prv1, c) := by
      dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs <;> (try omega)
      exact Prod.ext hp1.symm rfl
    have h2 : opp 2 = (nxt1, c) := by
      dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
      exact Prod.ext hn1.symm rfl
    rw [h0, h1, h2]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])
  · by_cases hp1 : p.val = 1
    · have hp_eq : p = ⟨1, by omega⟩ := Fin.ext hp1
      have hn1 : nxt1 = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp [nxt1]; rw [hp1, Nat.mod_eq_of_lt (by omega)])
      have hp0' : prv1 = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp [prv1]; rw [hp1, show 1 + B - 1 = B by omega, Nat.mod_self])
      have h0 : opp 0 = (nxt1, c) := by
        dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs <;> (try omega)
        exact Prod.ext (Fin.ext (by rw [hn1]; dsimp; omega)) rfl
      have h1 : opp 1 = (p, !c) := by
        dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
        exact Prod.ext hp_eq.symm rfl
      have h2 : opp 2 = (prv1, c) := by
        dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
        exact Prod.ext hp0'.symm rfl
      rw [h0, h1, h2]
      exact List.Perm.swap _ _ _
    · by_cases hpL : p.val = B - 1
      · have hn1 : nxt1 = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp [nxt1]; rw [hpL, show B - 1 + 1 = B by omega, Nat.mod_self])
        have hp_prev : prv1 = ⟨p.val - 1, by omega⟩ := Fin.ext (by
          dsimp [prv1]; rw [show p.val + B - 1 = (p.val - 1) + B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have h0 : opp 0 = (prv1, c) := by
          dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs <;> (try omega)
          exact Prod.ext hp_prev.symm rfl
        have h1 : opp 1 = (nxt1, c) := by
          dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
          exact Prod.ext hn1.symm rfl
        have h2 : opp 2 = (p, !c) := by
          dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
          rfl
        rw [h0, h1, h2]
        exact ((List.Perm.swap _ _ _).trans
          (List.Perm.cons _ (List.Perm.swap _ _ []))).trans (List.Perm.swap _ _ _)
      · have hn1 : nxt1 = ⟨p.val + 1, by omega⟩ :=
          Fin.ext (by dsimp [nxt1]; exact Nat.mod_eq_of_lt (by omega))
        have hp_prev : prv1 = ⟨p.val - 1, by omega⟩ := Fin.ext (by
          dsimp [prv1]; rw [show p.val + B - 1 = (p.val - 1) + B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have h2 : opp 2 = (p, !c) := by
          dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
          rfl
        by_cases hodd : p.val % 2 = 1
        · have h0 : opp 0 = (nxt1, c) := by
            dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
            exact Prod.ext hn1.symm rfl
          have h1 : opp 1 = (prv1, c) := by
            dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs <;> (try omega)
            exact Prod.ext hp_prev.symm rfl
          rw [h0, h1, h2]
          exact (List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _)
        · have h0 : opp 0 = (prv1, c) := by
            dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs
            exact Prod.ext hp_prev.symm rfl
          have h1 : opp 1 = (nxt1, c) := by
            dsimp only [opp]; unfold phase2T1Half; dsimp only; split_ifs <;> (try omega)
            exact Prod.ext hn1.symm rfl
          rw [h0, h1, h2]
          exact ((List.Perm.swap _ _ _).trans
            (List.Perm.cons _ (List.Perm.swap _ _ []))).trans (List.Perm.swap _ _ _)

theorem phase2T1Half_exists_same_pair {m : ℕ} (hm : 4 ≤ m) (p : Fin (2 * m - 3)) (c : Bool) :
    ∃ s7 : Fin 7, (phase2T1Half m hm s7 p c).1 = p ∧ (phase2T1Half m hm s7 p c).2.1 = !c := by
  have hmem : (p, !c) ∈ [((phase2T1Half m hm 0 p c).1, (phase2T1Half m hm 0 p c).2.1),
      ((phase2T1Half m hm 1 p c).1, (phase2T1Half m hm 1 p c).2.1),
      ((phase2T1Half m hm 2 p c).1, (phase2T1Half m hm 2 p c).2.1)] :=
    (phase2T1Half_slot012_perm hm p c).mem_iff.mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · exact ⟨0, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · exact ⟨1, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · exact ⟨2, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

theorem phase2T1Half_exists_next_same {m : ℕ} (hm : 4 ≤ m) (p : Fin (2 * m - 3)) (c : Bool) :
    let B := 2 * m - 3
    ∃ s7 : Fin 7,
      (phase2T1Half m hm s7 p c).1 = ⟨(p.val + 1) % B, Nat.mod_lt _ (by omega)⟩ ∧
      (phase2T1Half m hm s7 p c).2.1 = c := by
  intro B
  let nxt1 : Fin B := ⟨(p.val + 1) % B, Nat.mod_lt _ (by omega)⟩
  have hmem : (nxt1, c) ∈ [((phase2T1Half m hm 0 p c).1, (phase2T1Half m hm 0 p c).2.1),
      ((phase2T1Half m hm 1 p c).1, (phase2T1Half m hm 1 p c).2.1),
      ((phase2T1Half m hm 2 p c).1, (phase2T1Half m hm 2 p c).2.1)] :=
    (phase2T1Half_slot012_perm hm p c).mem_iff.mpr (by simp [nxt1, B])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · exact ⟨0, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · exact ⟨1, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · exact ⟨2, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

theorem phase2T1Half_exists_prev_same {m : ℕ} (hm : 4 ≤ m) (p : Fin (2 * m - 3)) (c : Bool) :
    let B := 2 * m - 3
    ∃ s7 : Fin 7,
      (phase2T1Half m hm s7 p c).1 = ⟨(p.val + B - 1) % B, Nat.mod_lt _ (by omega)⟩ ∧
      (phase2T1Half m hm s7 p c).2.1 = c := by
  intro B
  let prv1 : Fin B := ⟨(p.val + B - 1) % B, Nat.mod_lt _ (by omega)⟩
  have hmem : (prv1, c) ∈ [((phase2T1Half m hm 0 p c).1, (phase2T1Half m hm 0 p c).2.1),
      ((phase2T1Half m hm 1 p c).1, (phase2T1Half m hm 1 p c).2.1),
      ((phase2T1Half m hm 2 p c).1, (phase2T1Half m hm 2 p c).2.1)] :=
    (phase2T1Half_slot012_perm hm p c).mem_iff.mpr (by simp [prv1, B])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · exact ⟨0, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · exact ⟨1, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · exact ⟨2, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

theorem phase2T1Half_slot3456_perm {m : ℕ} (hm : 4 ≤ m) (p : Fin (2 * m - 3)) (c : Bool) :
    let B := 2 * m - 3
    let nxt (k : ℕ) : Fin B := ⟨(p.val + k) % B, Nat.mod_lt _ (by omega)⟩
    let prv (k : ℕ) : Fin B := ⟨(p.val + B - k) % B, Nat.mod_lt _ (by omega)⟩
    let opp (s : Fin 7) : Fin B × Bool :=
      ((phase2T1Half m hm s p c).1, (phase2T1Half m hm s p c).2.1)
    [opp 3, opp 4, opp 5, opp 6].Perm [(nxt 1, !c), (prv 1, !c), (nxt 2, !c), (prv 2, !c)] := by
  intro B nxt prv opp
  cases c
  · exact List.Perm.refl _
  · exact (List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))

end Papers.arxiv_2108_08444
