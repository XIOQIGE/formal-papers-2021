/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.BlockTypeDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local 2-Block Window `Lemma 5`, Swap-Chain, Path, and 7-Tree Engine

This module provides computable 2-block window predicates (`checkWinLB`, `checkWinIsoS`,
`checkWinIsoU`, `checkWinAddSwap`, `checkWinSubSwap`, `checkWinPath3`, `checkWinTree7`)
and proves their soundness against `Lemma 5`, `Lemma 6`,
`Claim 9`, `Claim 4`, and `Claim 5` on `H_{2k+1}`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

section WindowEngine

/-- Vertices visible in the 2-block window `(i, i + 1)` together with its immediate external
attachments and `.center`. -/
inductive WinEnd
  | blk (s : BlockSlot) (right : Bool)
  | center | bp | gp | an2 | fn2
  deriving Repr

/-- Explicit decidable equality on `WinEnd` (exposed for kernel `decide`). -/
@[expose] def WinEnd.decEq (x y : WinEnd) : Decidable (x = y) :=
  match x, y with
  | .blk s1 r1, .blk s2 r2 =>
    if hs : s1 = s2 then
      if hr : r1 = r2 then isTrue (by subst hs; subst hr; rfl)
      else isFalse (fun h ↦ by cases h; exact hr rfl)
    else isFalse (fun h ↦ by cases h; exact hs rfl)
  | .center, .center => isTrue rfl
  | .bp, .bp => isTrue rfl
  | .gp, .gp => isTrue rfl
  | .an2, .an2 => isTrue rfl
  | .fn2, .fn2 => isTrue rfl
  | .blk _ _, .center | .blk _ _, .bp | .blk _ _, .gp | .blk _ _, .an2 | .blk _ _, .fn2
  | .center, .blk _ _ | .center, .bp | .center, .gp | .center, .an2 | .center, .fn2
  | .bp, .blk _ _ | .bp, .center | .bp, .gp | .bp, .an2 | .bp, .fn2
  | .gp, .blk _ _ | .gp, .center | .gp, .bp | .gp, .an2 | .gp, .fn2
  | .an2, .blk _ _ | .an2, .center | .an2, .bp | .an2, .gp | .an2, .fn2
  | .fn2, .blk _ _ | .fn2, .center | .fn2, .bp | .fn2, .gp | .fn2, .an2 =>
    isFalse (fun h ↦ by cases h)

instance instDecidableEqWinEnd : DecidableEq WinEnd := WinEnd.decEq

/-- Equivalence between `WinEnd` and `Fin 19`. -/
@[expose] def winEndEquivFin : WinEnd ≃ Fin 19 where
  toFun
    | .blk s false => ⟨(blockSlotEquivFin s).1, by omega⟩
    | .blk s true => ⟨7 + (blockSlotEquivFin s).1, by omega⟩
    | .center => 14 | .bp => 15 | .gp => 16 | .an2 => 17 | .fn2 => 18
  invFun i :=
    if h1 : i.1 < 7 then .blk (blockSlotEquivFin.symm ⟨i.1, h1⟩) false
    else if h2 : i.1 < 14 then .blk (blockSlotEquivFin.symm ⟨i.1 - 7, by omega⟩) true
    else match i.1 with | 14 => .center | 15 => .bp | 16 => .gp | 17 => .an2 | _ => .fn2
  left_inv x := by
    rcases x with ⟨s, b⟩ | _ | _ | _ | _ | _
    · cases b <;> cases s <;> rfl
    all_goals rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeWinEnd : Fintype WinEnd := Fintype.ofEquiv _ winEndEquivFin.symm

/-- Map a `WinEnd` to `ReducedVertex k` around block `i`. -/
@[expose] def WinEnd.toVertex {k : ℕ} (i : ZMod (2 * k + 1)) : WinEnd → ReducedVertex k
  | .blk s false => .block s i
  | .blk s true => .block s (i + 1)
  | .center => .center
  | .bp => .block .b (i - 1)
  | .gp => .block .g (i - 1)
  | .an2 => .block .a (i + 2)
  | .fn2 => .block .f (i + 2)

private theorem zmod_one_ne_zero_eng {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 * k + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  change ((1 : ℕ) : ZMod (2 * k + 1)).val = (0 : ZMod (2 * k + 1)).val at hv
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem zmod_two_ne_zero_eng {k : ℕ} (hk : 1 ≤ k) : (2 : ZMod (2 * k + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  change ((2 : ℕ) : ZMod (2 * k + 1)).val = (0 : ZMod (2 * k + 1)).val at hv
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem winEnd_toVertex_inj {k : ℕ} (hk : 1 ≤ k) (i : ZMod (2 * k + 1)) :
    Function.Injective (WinEnd.toVertex (k := k) i) := by
  have h1 : (1 : ZMod (2 * k + 1)) ≠ 0 := zmod_one_ne_zero_eng hk
  have h2 : (2 : ZMod (2 * k + 1)) ≠ 0 := zmod_two_ne_zero_eng hk
  have h01 : i ≠ i + 1 := fun h ↦ h1 (add_left_cancel (a := i) (by simpa using h.symm))
  have hm10 : i - 1 ≠ i := fun h ↦ h1 (by
    have hs : i - (i - 1) = 0 := sub_eq_zero.mpr h.symm
    have h1' : i - (i - 1) = (1 : ZMod (2 * k + 1)) := by ring
    exact h1'.symm.trans hs)
  have hm11 : i - 1 ≠ i + 1 := fun h ↦ h2 (by
    have hs : i + 1 - (i - 1) = 0 := sub_eq_zero.mpr h.symm
    have h2' : i + 1 - (i - 1) = (2 : ZMod (2 * k + 1)) := by ring
    exact h2'.symm.trans hs)
  have h20 : i + 2 ≠ i := fun h ↦ h2 (add_left_cancel (a := i) (by simpa using h))
  have h21 : i + 2 ≠ i + 1 := fun h ↦ h1 (by
    have hs : i + 2 - (i + 1) = 0 := sub_eq_zero.mpr h
    have h1' : i + 2 - (i + 1) = (1 : ZMod (2 * k + 1)) := by ring
    exact h1'.symm.trans hs)
  intro x y hxy
  rcases x with ⟨sx, _ | _⟩ | _ | _ | _ | _ <;> rcases y with ⟨sy, _ | _⟩ | _ | _ | _ | _
  all_goals
    simp only [WinEnd.toVertex, ReducedVertex.block.injEq, reduceCtorEq] at hxy
    try (exfalso; first
      | exact hxy.1
      | exact h01 hxy.2 | exact h01 hxy.2.symm
      | exact hm10 hxy.2 | exact hm10 hxy.2.symm
      | exact hm11 hxy.2 | exact hm11 hxy.2.symm
      | exact h20 hxy.2 | exact h20 hxy.2.symm
      | exact h21 hxy.2 | exact h21 hxy.2.symm)
  · obtain ⟨rfl, _⟩ := hxy; rfl
  · obtain ⟨rfl, _⟩ := hxy; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The 24 edge slots incident to blocks `i` and `i + 1`, indexed as `(slot, offset, end1, end2)`
where `offset ∈ {0, 1, 2}` encodes `i`, `i + 1`, and `i - 1`. -/
@[expose] def winEdgeSpecs : List (ReducedEdgeSlot × Fin 3 × WinEnd × WinEnd) :=
  [ (.ab, 0, .blk .a false, .blk .b false), (.ae, 0, .blk .a false, .blk .e false),
    (.bc, 0, .blk .b false, .blk .c false), (.cd, 0, .blk .c false, .blk .d false),
    (.de, 0, .blk .d false, .blk .e false), (.cf, 0, .blk .c false, .blk .f false),
    (.eg, 0, .blk .e false, .blk .g false), (.fg, 0, .blk .f false, .blk .g false),
    (.dh, 0, .blk .d false, .center),
    (.ba, 0, .blk .b false, .blk .a true),  (.gf, 0, .blk .g false, .blk .f true),
    (.ab, 1, .blk .a true,  .blk .b true),  (.ae, 1, .blk .a true,  .blk .e true),
    (.bc, 1, .blk .b true,  .blk .c true),  (.cd, 1, .blk .c true,  .blk .d true),
    (.de, 1, .blk .d true,  .blk .e true),  (.cf, 1, .blk .c true,  .blk .f true),
    (.eg, 1, .blk .e true,  .blk .g true),  (.fg, 1, .blk .f true,  .blk .g true),
    (.dh, 1, .blk .d true,  .center),
    (.ba, 1, .blk .b true,  .an2),          (.gf, 1, .blk .g true,  .fn2),
    (.ba, 2, .bp,           .blk .a false), (.gf, 2, .gp,           .blk .f false) ]

/-- Map `offset ∈ Fin 3` to block index `{i, i + 1, i - 1}`. -/
@[expose] def offsetIdx {k : ℕ} (i : ZMod (2 * k + 1)) : Fin 3 → ZMod (2 * k + 1)
  | 0 => i
  | 1 => i + 1
  | 2 => i - 1

private theorem offsetIdx_inj {k : ℕ} (hk : 1 ≤ k) (i : ZMod (2 * k + 1)) :
    Function.Injective (offsetIdx i) := by
  have h1 := zmod_one_ne_zero_eng hk
  have h2 := zmod_two_ne_zero_eng hk
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp only [offsetIdx] at hab
  all_goals try rfl
  all_goals exfalso
  · exact h1 (add_left_cancel (a := i) (by simpa using hab.symm))
  · exact h1 (by
      have hs : i - (i - 1) = 0 := sub_eq_zero.mpr hab
      have h1' : i - (i - 1) = (1 : ZMod (2 * k + 1)) := by ring
      exact h1'.symm.trans hs)
  · exact h1 (add_left_cancel (a := i) (by simpa using hab))
  · exact h2 (by
      have hs : i + 1 - (i - 1) = 0 := sub_eq_zero.mpr hab
      have h2' : i + 1 - (i - 1) = (2 : ZMod (2 * k + 1)) := by ring
      exact h2'.symm.trans hs)
  · exact h1 (by
      have hs : i - (i - 1) = 0 := sub_eq_zero.mpr hab.symm
      have h1' : i - (i - 1) = (1 : ZMod (2 * k + 1)) := by ring
      exact h1'.symm.trans hs)
  · exact h2 (by
      have hs : i + 1 - (i - 1) = 0 := sub_eq_zero.mpr hab.symm
      have h2' : i + 1 - (i - 1) = (2 : ZMod (2 * k + 1)) := by ring
      exact h2'.symm.trans hs)

private theorem winEdgeSpecs_nodup :
    (winEdgeSpecs.map fun p ↦ (p.1, p.2.1)).Nodup := by
  decide

private theorem winEdgeSpecs_ends {k : ℕ} (i : ZMod (2 * k + 1))
    {es : ReducedEdgeSlot} {off : Fin 3} {u v : WinEnd}
    (hmem : (es, off, u, v) ∈ winEdgeSpecs) :
    reducedEnds (es, offsetIdx i off) = (u.toVertex i, v.toVertex i) := by
  simp only [winEdgeSpecs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [offsetIdx, WinEnd.toVertex, add_assoc]
  all_goals norm_num

private theorem winEdgeSpecs_isLink {k : ℕ} (i : ZMod (2 * k + 1))
    {es : ReducedEdgeSlot} {off : Fin 3} {u v : WinEnd}
    (hmem : (es, off, u, v) ∈ winEdgeSpecs) :
    (reducedGoldbergGraph k).IsLink (es, offsetIdx i off) (u.toVertex i) (v.toVertex i) := by
  rw [isLink_reducedGoldbergGraph_iff, winEdgeSpecs_ends i hmem]

private theorem reducedEdge_in_win_of_endpoint_in_blk {k : ℕ} (i : ZMod (2 * k + 1))
    (e : ReducedEdge k) (s : BlockSlot) (right : Bool)
    (hinc : (reducedEnds e).1 = (WinEnd.blk s right).toVertex i ∨
      (reducedEnds e).2 = (WinEnd.blk s right).toVertex i) :
    ∃ p ∈ winEdgeSpecs, e = (p.1, offsetIdx i p.2.1) := by
  rcases e with ⟨es, j⟩
  cases es <;> cases right <;> simp only [WinEnd.toVertex, reducedEnds_ab, reducedEnds_ba,
      reducedEnds_ae, reducedEnds_bc, reducedEnds_cd, reducedEnds_de, reducedEnds_cf,
      reducedEnds_eg, reducedEnds_fg, reducedEnds_gf, reducedEnds_dh,
      ReducedVertex.block.injEq, reduceCtorEq] at hinc
  all_goals
    rcases hinc with ⟨rfl, hj⟩ | h2
    · first
      | (subst hj; first
        | exact ⟨(.ab, 0, .blk .a false, .blk .b false), by decide, rfl⟩
        | exact ⟨(.ab, 1, .blk .a true, .blk .b true), by decide, rfl⟩
        | exact ⟨(.ba, 0, .blk .b false, .blk .a true), by decide, rfl⟩
        | exact ⟨(.ba, 1, .blk .b true, .an2), by decide, rfl⟩
        | exact ⟨(.ae, 0, .blk .a false, .blk .e false), by decide, rfl⟩
        | exact ⟨(.ae, 1, .blk .a true, .blk .e true), by decide, rfl⟩
        | exact ⟨(.bc, 0, .blk .b false, .blk .c false), by decide, rfl⟩
        | exact ⟨(.bc, 1, .blk .b true, .blk .c true), by decide, rfl⟩
        | exact ⟨(.cd, 0, .blk .c false, .blk .d false), by decide, rfl⟩
        | exact ⟨(.cd, 1, .blk .c true, .blk .d true), by decide, rfl⟩
        | exact ⟨(.de, 0, .blk .d false, .blk .e false), by decide, rfl⟩
        | exact ⟨(.de, 1, .blk .d true, .blk .e true), by decide, rfl⟩
        | exact ⟨(.cf, 0, .blk .c false, .blk .f false), by decide, rfl⟩
        | exact ⟨(.cf, 1, .blk .c true, .blk .f true), by decide, rfl⟩
        | exact ⟨(.eg, 0, .blk .e false, .blk .g false), by decide, rfl⟩
        | exact ⟨(.eg, 1, .blk .e true, .blk .g true), by decide, rfl⟩
        | exact ⟨(.fg, 0, .blk .f false, .blk .g false), by decide, rfl⟩
        | exact ⟨(.fg, 1, .blk .f true, .blk .g true), by decide, rfl⟩
        | exact ⟨(.gf, 0, .blk .g false, .blk .f true), by decide, rfl⟩
        | exact ⟨(.gf, 1, .blk .g true, .fn2), by decide, rfl⟩
        | exact ⟨(.dh, 0, .blk .d false, .center), by decide, rfl⟩
        | exact ⟨(.dh, 1, .blk .d true, .center), by decide, rfl⟩)
    · first
      | exact False.elim h2
      | (obtain ⟨rfl, hj⟩ := h2
         first
         | (subst hj; first
           | exact ⟨(.ab, 0, .blk .a false, .blk .b false), by decide, rfl⟩
           | exact ⟨(.ab, 1, .blk .a true, .blk .b true), by decide, rfl⟩
           | exact ⟨(.ae, 0, .blk .a false, .blk .e false), by decide, rfl⟩
           | exact ⟨(.ae, 1, .blk .a true, .blk .e true), by decide, rfl⟩
           | exact ⟨(.bc, 0, .blk .b false, .blk .c false), by decide, rfl⟩
           | exact ⟨(.bc, 1, .blk .b true, .blk .c true), by decide, rfl⟩
           | exact ⟨(.cd, 0, .blk .c false, .blk .d false), by decide, rfl⟩
           | exact ⟨(.cd, 1, .blk .c true, .blk .d true), by decide, rfl⟩
           | exact ⟨(.de, 0, .blk .d false, .blk .e false), by decide, rfl⟩
           | exact ⟨(.de, 1, .blk .d true, .blk .e true), by decide, rfl⟩
           | exact ⟨(.cf, 0, .blk .c false, .blk .f false), by decide, rfl⟩
           | exact ⟨(.cf, 1, .blk .c true, .blk .f true), by decide, rfl⟩
           | exact ⟨(.eg, 0, .blk .e false, .blk .g false), by decide, rfl⟩
           | exact ⟨(.eg, 1, .blk .e true, .blk .g true), by decide, rfl⟩
           | exact ⟨(.fg, 0, .blk .f false, .blk .g false), by decide, rfl⟩
           | exact ⟨(.fg, 1, .blk .f true, .blk .g true), by decide, rfl⟩)
         | (have hj' : j = i - 1 := eq_sub_of_add_eq hj
            rw [hj']
            first
            | exact ⟨(.ba, 2, .bp, .blk .a false), by decide, rfl⟩
            | exact ⟨(.gf, 2, .gp, .blk .f false), by decide, rfl⟩)
         | (have hj' : j = i := add_right_cancel hj
            rw [hj']
            first
            | exact ⟨(.ba, 0, .blk .b false, .blk .a true), by decide, rfl⟩
            | exact ⟨(.gf, 0, .blk .g false, .blk .f true), by decide, rfl⟩))

/-- Membership of a `WinEnd` in a `List (BlockSlot × Bool)`. -/
@[expose] def WinEnd.inBlkList (T : List (BlockSlot × Bool)) : WinEnd → Bool
  | .blk s right => T.elem (s, right)
  | _ => false

/-- Cut-edge specifications of a window subset `T : List (BlockSlot × Bool)`. -/
@[expose] def winCutSpecs (T : List (BlockSlot × Bool)) :
    List (ReducedEdgeSlot × Fin 3 × WinEnd × WinEnd) :=
  winEdgeSpecs.filter fun p ↦ p.2.2.1.inBlkList T != p.2.2.2.inBlkList T

/-- Cut-edge specifications of `T` whose outside endpoint lies in `S`. -/
@[expose] def winSSpecs (knownS : WinEnd → Option Bool) (T : List (BlockSlot × Bool)) :
    List (ReducedEdgeSlot × Fin 3 × WinEnd × WinEnd) :=
  (winCutSpecs T).filter fun p ↦
    (if p.2.2.1.inBlkList T then knownS p.2.2.2 else knownS p.2.2.1) == some true

/-- Realization predicate tying a `WinEnd → Option Bool` table to `(S, i)`. -/
def WinKnows {k : ℕ} (knownS : WinEnd → Option Bool) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) : Prop :=
  ∀ w v, knownS w = some v → (w.toVertex i ∈ S ↔ v = true)

/-- Specification lemma for `WinKnows`. -/
theorem winKnows_def {k : ℕ} (knownS : WinEnd → Option Bool) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) :
    WinKnows knownS S i ↔ ∀ w v, knownS w = some v → (w.toVertex i ∈ S ↔ v = true) :=
  Iff.rfl

/-- Realization predicate tying a `(BlockSlot × Bool) → Bool` colouring to `(b, i)`. -/
def WinColors {k : ℕ} (col : BlockSlot × Bool → Bool) (b : ReducedVertex k → ℤ)
    (i : ZMod (2 * k + 1)) : Prop :=
  ∀ p : BlockSlot × Bool, blockColoringOf b (if p.2 then i + 1 else i) p.1 = col p

/-- Specification lemma for `WinColors`. -/
theorem winColors_def {k : ℕ} (col : BlockSlot × Bool → Bool) (b : ReducedVertex k → ℤ)
    (i : ZMod (2 * k + 1)) :
    WinColors col b i ↔
      ∀ p : BlockSlot × Bool, blockColoringOf b (if p.2 then i + 1 else i) p.1 = col p :=
  Iff.rfl

private theorem winColors_val {k : ℕ} {b : ReducedVertex k → ℤ}
    (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {i : ZMod (2 * k + 1)} {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    (p : BlockSlot × Bool) :
    b ((WinEnd.blk p.1 p.2).toVertex i) = if col p then 1 else -1 := by
  have h1 := hcol p
  have hpm : b ((WinEnd.blk p.1 p.2).toVertex i) = 1 ∨
      b ((WinEnd.blk p.1 p.2).toVertex i) = -1 := by
    cases p.2 with
    | false =>
      exact valuation_eq_one_or_neg_one_of_degree_three hb (by simp)
        (degree_reducedGoldbergGraph_block k p.1 i)
    | true =>
      exact valuation_eq_one_or_neg_one_of_degree_three hb (by simp)
        (degree_reducedGoldbergGraph_block k p.1 (i + 1))
  cases hc : col p with
  | true =>
    rw [hc] at h1
    have hc1 : blockColoringOf b (if p.2 then i + 1 else i) p.1 = true := h1
    change decide (b (.block p.1 (if p.2 then i + 1 else i)) = 1) = true at hc1
    have heq : b (.block p.1 (if p.2 then i + 1 else i)) = 1 := decide_eq_true_eq.mp hc1
    cases h2 : p.2 <;> simp_all [WinEnd.toVertex]
  | false =>
    rw [hc] at h1
    have hc0 : blockColoringOf b (if p.2 then i + 1 else i) p.1 = false := h1
    change decide (b (.block p.1 (if p.2 then i + 1 else i)) = 1) = false at hc0
    have hne : b (.block p.1 (if p.2 then i + 1 else i)) ≠ 1 := decide_eq_false_iff_not.mp hc0
    cases h2 : p.2 <;> simp_all [WinEnd.toVertex]

private theorem winSet_mem_iff {k : ℕ} (hk : 1 ≤ k) (i : ZMod (2 * k + 1))
    (T : List (BlockSlot × Bool)) (w : WinEnd) :
    let T_V : Finset (ReducedVertex k) :=
      T.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
    w.toVertex i ∈ (T_V : Set (ReducedVertex k)) ↔ w.inBlkList T = true := by
  intro T_V
  simp only [T_V, Finset.mem_coe, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨⟨s, r⟩, hr, h⟩
    have heq := winEnd_toVertex_inj hk i h
    subst heq
    simpa [WinEnd.inBlkList] using hr
  · intro h
    cases w with
    | blk s r => exact ⟨(s, r), by simpa [WinEnd.inBlkList] using h, rfl⟩
    | center | bp | gp | an2 | fn2 => simp [WinEnd.inBlkList] at h

private theorem winCut_facts {k : ℕ} (hk : 1 ≤ k) (i : ZMod (2 * k + 1))
    (T : List (BlockSlot × Bool)) (S : Set (ReducedVertex k))
    (knownS : WinEnd → Option Bool) (hkS : WinKnows knownS S i)
    (hspec_known : ∀ p ∈ winCutSpecs T,
      (knownS (if p.2.2.1.inBlkList T then p.2.2.2 else p.2.2.1)).isSome = true) :
    let T_V : Finset (ReducedVertex k) :=
      T.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
    ((reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k))).ncard =
        (winCutSpecs T).length ∧
      {e ∈ (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) |
        ∃ u v, (reducedGoldbergGraph k).IsLink e u v ∧ u ∈ (T_V : Set (ReducedVertex k)) ∧
          v ∉ (T_V : Set (ReducedVertex k)) ∧ v ∈ S}.ncard =
        (winSSpecs knownS T).length ∧
      (∀ e x y, (reducedGoldbergGraph k).IsLink e x y →
        x ∈ (T_V : Set (ReducedVertex k)) → y ∉ (T_V : Set (ReducedVertex k)) →
        ∃ p ∈ winCutSpecs T,
          (if p.2.2.1.inBlkList T then p.2.2.2 else p.2.2.1).toVertex i = y) := by
  intro T_V
  have hinjE : Function.Injective (fun p : ReducedEdgeSlot × Fin 3 ↦ (p.1, offsetIdx i p.2)) := by
    rintro ⟨e₁, o₁⟩ ⟨e₂, o₂⟩ h
    obtain ⟨rfl, ho⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
    exact congrArg (e₁, ·) (offsetIdx_inj hk i ho)
  have hmemTV := winSet_mem_iff hk i T
  let toEdge (p : ReducedEdgeSlot × Fin 3 × WinEnd × WinEnd) : ReducedEdge k :=
    (p.1, offsetIdx i p.2.1)
  have hnodup_map : ∀ {L : List (ReducedEdgeSlot × Fin 3 × WinEnd × WinEnd)},
      L.Sublist winEdgeSpecs → (L.map toEdge).Nodup := by
    intro L hsub
    have hnod_key : (L.map fun p ↦ (p.1, p.2.1)).Nodup :=
      winEdgeSpecs_nodup.sublist (hsub.map fun p ↦ (p.1, p.2.1))
    have hmap_eq : L.map toEdge =
        (L.map fun p ↦ (p.1, p.2.1)).map fun q ↦ (q.1, offsetIdx i q.2) := by
      simp [List.map_map, toEdge, Function.comp_def]
    rw [hmap_eq]
    exact hnod_key.map hinjE
  have hcut_char : ∀ e, e ∈ (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) ↔
      ∃ p ∈ winCutSpecs T, toEdge p = e := by
    intro e
    rw [Graph.mem_edgeCut_iff]
    simp only [winCutSpecs, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      rw [isLink_reducedGoldbergGraph_iff] at huv
      obtain ⟨p₀, hp₀, rfl⟩ :
          ∃ p ∈ T, (WinEnd.blk p.1 p.2).toVertex i = u := by
        simpa [T_V] using hu
      rcases p₀ with ⟨su, bu⟩
      have hre := Sym2.eq_iff.mp huv
      have hinc : (reducedEnds e).1 = (WinEnd.blk su bu).toVertex i ∨
          (reducedEnds e).2 = (WinEnd.blk su bu).toVertex i := by
        rcases hre with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact .inl hu1.symm
        · exact .inr hu1.symm
      obtain ⟨p, hp, rfl⟩ := reducedEdge_in_win_of_endpoint_in_blk i e su bu hinc
      have hends := winEdgeSpecs_ends i hp
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rcases hre with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
      · have h1 : p.2.2.1.toVertex i = (WinEnd.blk su bu).toVertex i := by
          simpa [hends] using hu1.symm
        have h2 : p.2.2.2.toVertex i = v := by simpa [hends] using hv1.symm
        have h1T : p.2.2.1.inBlkList T = true := (hmemTV _).mp (h1 ▸ hu)
        have h2T : p.2.2.2.inBlkList T = false := by
          rw [Bool.eq_false_iff]; exact fun h ↦ hv (h2 ▸ (hmemTV _).mpr h)
        simp [h1T, h2T]
      · have h1 : p.2.2.2.toVertex i = (WinEnd.blk su bu).toVertex i := by
          simpa [hends] using hu1.symm
        have h2 : p.2.2.1.toVertex i = v := by simpa [hends] using hv1.symm
        have h1T : p.2.2.2.inBlkList T = true := (hmemTV _).mp (h1 ▸ hu)
        have h2T : p.2.2.1.inBlkList T = false := by
          rw [Bool.eq_false_iff]; exact fun h ↦ hv (h2 ▸ (hmemTV _).mpr h)
        simp [h1T, h2T]
    · rintro ⟨p, ⟨hp, hne⟩, rfl⟩
      have hends := winEdgeSpecs_ends i hp
      have hlink : (reducedGoldbergGraph k).IsLink (toEdge p)
          (p.2.2.1.toVertex i) (p.2.2.2.toVertex i) := by
        dsimp only [toEdge]
        rw [isLink_reducedGoldbergGraph_iff, hends]
      cases h1 : p.2.2.1.inBlkList T <;> cases h2 : p.2.2.2.inBlkList T
      · simp [h1, h2] at hne
      · exact ⟨p.2.2.2.toVertex i, p.2.2.1.toVertex i, hlink.symm,
          (hmemTV _).mpr h2, fun h ↦ Bool.false_ne_true (h1.symm.trans ((hmemTV _).mp h))⟩
      · exact ⟨p.2.2.1.toVertex i, p.2.2.2.toVertex i, hlink,
          (hmemTV _).mpr h1, fun h ↦ Bool.false_ne_true (h2.symm.trans ((hmemTV _).mp h))⟩
      · simp [h1, h2] at hne
  have hcut_eq : (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) =
      (((winCutSpecs T).map toEdge).toFinset : Set (ReducedEdge k)) := by
    ext e
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_map] using hcut_char e
  have hnod_cut : ((winCutSpecs T).map toEdge).Nodup := hnodup_map List.filter_sublist
  have hcut_len : ((reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k))).ncard =
      (winCutSpecs T).length := by
    rw [hcut_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod_cut, List.length_map]
  have hs_eq : {e ∈ (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) |
        ∃ u v, (reducedGoldbergGraph k).IsLink e u v ∧ u ∈ (T_V : Set (ReducedVertex k)) ∧
          v ∉ (T_V : Set (ReducedVertex k)) ∧ v ∈ S} =
      (((winSSpecs knownS T).map toEdge).toFinset : Set (ReducedEdge k)) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map,
      winSSpecs, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨he, u, v, huv, hu, hv, hvS⟩
      obtain ⟨p, hp, rfl⟩ := (hcut_char e).mp he
      have hp_edge : p ∈ winEdgeSpecs := (List.mem_filter.mp hp).1
      have hlink := winEdgeSpecs_isLink i hp_edge
      have hends := Sym2.eq_iff.mp ((isLink_reducedGoldbergGraph_iff _ _ _).mp huv |>.trans
        ((isLink_reducedGoldbergGraph_iff _ _ _).mp hlink).symm)
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have hkn := hspec_known p hp
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : p.2.2.1.inBlkList T = true := (hmemTV _).mp hu
        simp only [h1, ↓reduceIte] at hkn ⊢
        cases hkv : knownS p.2.2.2 with
        | none => simp [hkv] at hkn
        | some b =>
          have hbv := (hkS p.2.2.2 b hkv).mp hvS
          simp [hbv]
      · have h1 : p.2.2.1.inBlkList T = false := by
          rw [Bool.eq_false_iff]; exact fun h ↦ hv ((hmemTV _).mpr h)
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hkn ⊢
        cases hkv : knownS p.2.2.1 with
        | none => simp [hkv] at hkn
        | some b =>
          have hbv := (hkS p.2.2.1 b hkv).mp hvS
          simp [hbv]
    · rintro ⟨p, ⟨hp, htrue⟩, rfl⟩
      have hp_edge : p ∈ winEdgeSpecs := (List.mem_filter.mp hp).1
      have hne := (List.mem_filter.mp hp).2
      simp only [bne_iff_ne, ne_eq] at hne
      have hlink := winEdgeSpecs_isLink i hp_edge
      refine ⟨(hcut_char (toEdge p)).mpr ⟨p, hp, rfl⟩, ?_⟩
      cases h1 : p.2.2.1.inBlkList T <;> cases h2 : p.2.2.2.inBlkList T
      · exact absurd (h1.trans h2.symm) hne
      · have hv_mem : p.2.2.1.toVertex i ∈ S := (hkS _ true (by simpa [h1] using htrue)).mpr rfl
        exact ⟨p.2.2.2.toVertex i, p.2.2.1.toVertex i, hlink.symm, (hmemTV _).mpr h2,
          fun h ↦ Bool.false_ne_true (h1.symm.trans ((hmemTV _).mp h)), hv_mem⟩
      · have hv_mem : p.2.2.2.toVertex i ∈ S := (hkS _ true (by simpa [h1] using htrue)).mpr rfl
        exact ⟨p.2.2.1.toVertex i, p.2.2.2.toVertex i, hlink, (hmemTV _).mpr h1,
          fun h ↦ Bool.false_ne_true (h2.symm.trans ((hmemTV _).mp h)), hv_mem⟩
      · exact absurd (h1.trans h2.symm) hne
  have hnod_s : ((winSSpecs knownS T).map toEdge).Nodup :=
    hnodup_map (List.filter_sublist.trans List.filter_sublist)
  have hs_len : {e ∈ (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) |
        ∃ u v, (reducedGoldbergGraph k).IsLink e u v ∧ u ∈ (T_V : Set (ReducedVertex k)) ∧
          v ∉ (T_V : Set (ReducedVertex k)) ∧ v ∈ S}.ncard =
      (winSSpecs knownS T).length := by
    rw [hs_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod_s, List.length_map]
  refine ⟨hcut_len, hs_len, fun e x y hxy hx hy ↦ ?_⟩
  have he : e ∈ (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) :=
    Graph.mem_edgeCut_iff.mpr ⟨x, y, hxy, hx, hy⟩
  obtain ⟨p, hp, rfl⟩ := (hcut_char e).mp he
  have hlink := winEdgeSpecs_isLink i (List.mem_filter.mp hp).1
  have hends := Sym2.eq_iff.mp ((isLink_reducedGoldbergGraph_iff _ _ _).mp hxy |>.trans
    ((isLink_reducedGoldbergGraph_iff _ _ _).mp hlink).symm)
  refine ⟨p, hp, ?_⟩
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : p.2.2.1.inBlkList T = true := (hmemTV _).mp hx
    simp only [h1, ↓reduceIte]
  · have h1 : p.2.2.1.inBlkList T = false := by
      rw [Bool.eq_false_iff]; exact fun h ↦ hy ((hmemTV _).mpr h)
    simp only [h1, Bool.false_eq_true, ↓reduceIte]

private theorem vertexSum_winList {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (i : ZMod (2 * k + 1)) {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {T : List (BlockSlot × Bool)} (hnod : T.Nodup) :
    let T_V : Finset (ReducedVertex k) :=
      T.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
    (reducedGoldbergGraph k).vertexSum b (T_V : Set (ReducedVertex k)) =
      (T.map fun p ↦ if col p then (1 : ℤ) else -1).sum := by
  intro T_V
  have hsub : (T_V : Set (ReducedVertex k)) ⊆ V(reducedGoldbergGraph k) := by simp
  have hinj : Function.Injective (fun p : BlockSlot × Bool ↦ (WinEnd.blk p.1 p.2).toVertex i) := by
    intro p₁ p₂ h
    have h1 := winEnd_toVertex_inj hk i h
    cases p₁; cases p₂; cases h1; rfl
  let _ := Fintype.ofFinite V(reducedGoldbergGraph k)
  classical
  have hvsum : (reducedGoldbergGraph k).vertexSum b (T_V : Set (ReducedVertex k)) =
      ∑ v ∈ T_V, b v := by
    rw [Graph.vertexSum_def]
    refine Finset.sum_bij (fun v _ ↦ v.1)
      (fun v hv ↦ by simpa using hv)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hsub hv⟩, by simpa using hv, rfl⟩)
      fun _ _ ↦ rfl
  rw [hvsum, Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h)]
  have hsum_congr : (∑ p ∈ T.toFinset, b ((WinEnd.blk p.1 p.2).toVertex i)) =
      ∑ p ∈ T.toFinset, (if col p then (1 : ℤ) else -1) :=
    Finset.sum_congr rfl fun p _ ↦ winColors_val hb hcol p
  rw [hsum_congr, List.sum_toFinset _ hnod]

/-! ### Computable `Lemma 5`, Component, Swap-Chain, Path, and 7-Tree Checkers -/

/-- Endpoint `Lemma 5` violation check on a single oriented pair `(u, v)`. -/
@[expose] def checkEndpointLB (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool)
    (u v : WinEnd) : Bool :=
  match u, knownS u, knownS v with
  | .blk s r, some true, some false => !col (s, r)
  | .blk s r, some false, some true => col (s, r)
  | _, _, _ => false

/-- Equation lemma for `checkEndpointLB`. -/
theorem checkEndpointLB_def (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool)
    (u v : WinEnd) :
    checkEndpointLB col knownS u v =
      (match u, knownS u, knownS v with
      | .blk s r, some true, some false => !col (s, r)
      | .blk s r, some false, some true => col (s, r)
      | _, _, _ => false) :=
  rfl

/-- True iff some edge in `winEdgeSpecs` exhibits a `Lemma 5` contradiction. -/
@[expose] def checkWinLB (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool) : Bool :=
  winEdgeSpecs.any fun p ↦
    checkEndpointLB col knownS p.2.2.1 p.2.2.2 || checkEndpointLB col knownS p.2.2.2 p.2.2.1

/-- Equation lemma for `checkWinLB`. -/
theorem checkWinLB_def (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool) :
    checkWinLB col knownS =
      winEdgeSpecs.any fun p ↦
        checkEndpointLB col knownS p.2.2.1 p.2.2.2 || checkEndpointLB col knownS p.2.2.2 p.2.2.1 :=
  rfl

/-- True iff `C` is a nonempty subset of `S'` inside the window with cut `< 13` and no edges
to `S' \ C`. -/
@[expose] def checkWinIsoS (knownS : WinEnd → Option Bool) (C : List (BlockSlot × Bool)) : Bool :=
  !C.isEmpty &&
    C.all (fun p ↦ knownS (.blk p.1 p.2) == some true) &&
    (winCutSpecs C).all (fun p ↦
      knownS (if p.2.2.1.inBlkList C then p.2.2.2 else p.2.2.1) == some false) &&
    ((winCutSpecs C).length < 13)

/-- True iff `C` is a nonempty subset of `V \ S'` inside the window with cut `< 13` and no
edges to `(V \ S') \ C`. -/
@[expose] def checkWinIsoU (knownS : WinEnd → Option Bool) (C : List (BlockSlot × Bool)) : Bool :=
  !C.isEmpty &&
    C.all (fun p ↦ knownS (.blk p.1 p.2) == some false) &&
    (winCutSpecs C).all (fun p ↦
      knownS (if p.2.2.1.inBlkList C then p.2.2.2 else p.2.2.1) == some true) &&
    ((winCutSpecs C).length < 13)

/-- One BFS step expanding `R` inside `T` along `winEdgeSpecs`. -/
@[expose] def winAdjList (T : List (BlockSlot × Bool)) : List (BlockSlot × Bool) →
    List (BlockSlot × Bool) :=
  fun R ↦ R ++ T.filter fun q ↦ winEdgeSpecs.any fun p ↦
    (p.2.2.1 == .blk q.1 q.2 && match p.2.2.2 with | .blk s r => R.elem (s, r) | _ => false) ||
    (p.2.2.2 == .blk q.1 q.2 && match p.2.2.1 with | .blk s r => R.elem (s, r) | _ => false)

/-- True iff `T` is a valid `Lemma 6` addition to `S` connecting back to `S`. -/
@[expose] def checkWinAddSwap (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool)
    (T : List (BlockSlot × Bool)) : Bool :=
  let adj0 := T.filter fun q ↦ winEdgeSpecs.any fun p ↦
    (p.2.2.1 == .blk q.1 q.2 && knownS p.2.2.2 == some true) ||
    (p.2.2.2 == .blk q.1 q.2 && knownS p.2.2.1 == some true)
  let reach := Nat.iterate (winAdjList T) 14 adj0
  !T.isEmpty && T.Nodup &&
    T.all (fun p ↦ knownS (.blk p.1 p.2) == some false) &&
    ((T.map fun p ↦ if col p then (1 : ℤ) else -1).sum == 0) &&
    (winCutSpecs T).all (fun p ↦
      (knownS (if p.2.2.1.inBlkList T then p.2.2.2 else p.2.2.1)).isSome) &&
    (2 * (winSSpecs knownS T).length == (winCutSpecs T).length) &&
    T.all (fun q ↦ reach.elem q)

/-- Equation lemma for `checkWinAddSwap`. -/
theorem checkWinAddSwap_def (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool)
    (T : List (BlockSlot × Bool)) :
    checkWinAddSwap col knownS T =
      (let adj0 := T.filter fun q ↦ winEdgeSpecs.any fun p ↦
        (p.2.2.1 == .blk q.1 q.2 && knownS p.2.2.2 == some true) ||
        (p.2.2.2 == .blk q.1 q.2 && knownS p.2.2.1 == some true)
      let reach := Nat.iterate (winAdjList T) 14 adj0
      !T.isEmpty && T.Nodup &&
        T.all (fun p ↦ knownS (.blk p.1 p.2) == some false) &&
        ((T.map fun p ↦ if col p then (1 : ℤ) else -1).sum == 0) &&
        (winCutSpecs T).all (fun p ↦
          (knownS (if p.2.2.1.inBlkList T then p.2.2.2 else p.2.2.1)).isSome) &&
        (2 * (winSSpecs knownS T).length == (winCutSpecs T).length) &&
        T.all (fun q ↦ reach.elem q)) :=
  rfl

/-- True iff `T` is a valid `Lemma 6` removal from `S'`. -/
@[expose] def checkWinSubSwap (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool)
    (T : List (BlockSlot × Bool)) : Bool :=
  T.Nodup &&
    T.all (fun p ↦ knownS (.blk p.1 p.2) == some true) &&
    ((T.map fun p ↦ if col p then (1 : ℤ) else -1).sum == 0) &&
    (winCutSpecs T).all (fun p ↦
      (knownS (if p.2.2.1.inBlkList T then p.2.2.2 else p.2.2.1)).isSome) &&
    (2 * (winSSpecs knownS T).length == (winCutSpecs T).length)

/-- Equation lemma for `checkWinSubSwap`. -/
theorem checkWinSubSwap_def (col : BlockSlot × Bool → Bool) (knownS : WinEnd → Option Bool)
    (T : List (BlockSlot × Bool)) :
    checkWinSubSwap col knownS T =
      (T.Nodup &&
        T.all (fun p ↦ knownS (.blk p.1 p.2) == some true) &&
        ((T.map fun p ↦ if col p then (1 : ℤ) else -1).sum == 0) &&
        (winCutSpecs T).all (fun p ↦
          (knownS (if p.2.2.1.inBlkList T then p.2.2.2 else p.2.2.1)).isSome) &&
        (2 * (winSSpecs knownS T).length == (winCutSpecs T).length)) :=
  rfl

/-- Updated `knownS` after removing `T` from `S'`. -/
@[expose] def updateSubKnown (knownS : WinEnd → Option Bool)
    (T : List (BlockSlot × Bool)) : WinEnd → Option Bool :=
  fun w ↦ if w.inBlkList T then some false else knownS w

/-- True iff `(u, v, w)` forms a monochromatic 3-vertex path inside the 2-block window. -/
@[expose] def checkWinPath3 (col : BlockSlot × Bool → Bool)
    (u v w : BlockSlot × Bool) : Bool :=
  let hasE (x y : BlockSlot × Bool) : Bool := winEdgeSpecs.any fun p ↦
    (p.2.2.1 == .blk x.1 x.2 && p.2.2.2 == .blk y.1 y.2) ||
    (p.2.2.2 == .blk x.1 x.2 && p.2.2.1 == .blk y.1 y.2)
  (u != v) && (v != w) && (u != w) &&
    hasE u v && hasE v w && (col u == col v) && (col v == col w)

/-- True iff `X` is a 7-vertex set inside the 2-block window inducing ≥ 6 edges with ≤ 1 vertex
of one colour (`Claim 5`). -/
@[expose] def checkWinTree7 (col : BlockSlot × Bool → Bool)
    (X : List (BlockSlot × Bool)) : Bool :=
  X.Nodup && (X.length == 7) &&
    (6 ≤ (winEdgeSpecs.filter fun p ↦ p.2.2.1.inBlkList X && p.2.2.2.inBlkList X).length) &&
    ((X.countP fun p ↦ !col p) ≤ 1 || (X.countP fun p ↦ col p) ≤ 1)

private theorem winLB_end_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {S S' : Set (ReducedVertex k)} (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') {i : ZMod (2 * k + 1)}
    {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    {u v : WinEnd} (hadj : (reducedGoldbergGraph k).Adj (u.toVertex i) (v.toVertex i))
    (hchk : checkEndpointLB col knownS u v = true) : False := by
  cases u with
  | center | bp | gp | an2 | fn2 => simp [checkEndpointLB] at hchk
  | blk s r =>
    have hval_u := winColors_val hb hcol (s, r)
    have hne : (WinEnd.blk s r).toVertex i ≠ .center := by
      cases r <;> simp [WinEnd.toVertex]
    cases hu : knownS (.blk s r) with
    | none => simp [checkEndpointLB, hu] at hchk
    | some bu =>
      cases hv : knownS v with
      | none => simp [checkEndpointLB, hu, hv] at hchk
      | some bv =>
        cases bu <;> cases bv <;> simp only [checkEndpointLB, hu, hv, Bool.false_eq_true] at hchk
        · have h1 := swapChain_valuation_eq_neg_one_of_not_mem_adj hk hb hS_cut hS_eq hchain
            hne (fun h ↦ Bool.false_ne_true ((hkS _ false hu).mp h))
            ⟨v.toVertex i, (hkS _ true hv).mpr rfl, hadj.symm⟩
          simp [hchk] at hval_u
          omega
        · have h1 := swapChain_valuation_eq_one_of_mem_adj hk hb hS_cut hS_eq hchain
            hne ((hkS _ true hu).mpr rfl)
            ⟨v.toVertex i, fun h ↦ Bool.false_ne_true ((hkS _ false hv).mp h), hadj.symm⟩
          have hc : col (s, r) = false := by simpa using hchk
          simp [hc] at hval_u
          omega

theorem winLB_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {S S' : Set (ReducedVertex k)} (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') {i : ZMod (2 * k + 1)}
    {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    (hchk : checkWinLB col knownS = true) : False := by
  simp only [checkWinLB, List.any_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨p, hp, h1 | h2⟩ := hchk
  · have hlink := winEdgeSpecs_isLink i hp
    exact winLB_end_contra hk hb hS_cut hS_eq hchain hcol hkS ⟨_, hlink⟩ h1
  · have hlink := winEdgeSpecs_isLink i hp
    exact winLB_end_contra hk hb hS_cut hS_eq hchain hcol hkS ⟨_, hlink.symm⟩ h2

theorem winIsoS_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {S S' : Set (ReducedVertex k)} (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') (hcS' : ReducedVertex.center ∈ S')
    {i : ZMod (2 * k + 1)} {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    {C : List (BlockSlot × Bool)} (hchk : checkWinIsoS knownS C = true) : False := by
  simp only [checkWinIsoS, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hC_ne, hC_in⟩, hcut_out⟩, hlt13⟩ := hchk
  let C_V : Finset (ReducedVertex k) := C.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
  have hCS' : (C_V : Set (ReducedVertex k)) ⊆ S' := by
    intro x hx
    simp only [C_V, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hkS _ true (hC_in p hp)).mpr rfl
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil C hC_ne
  have hC_V_ne : (C_V : Set (ReducedVertex k)).Nonempty :=
    ⟨(WinEnd.blk p₀.1 p₀.2).toVertex i, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨p₀, List.mem_toFinset.mpr hp₀, rfl⟩)⟩
  have hcenter_not : ReducedVertex.center ∉ (C_V : Set (ReducedVertex k)) := by
    intro hmem
    have h := (winSet_mem_iff hk i C .center).mp hmem
    simp [WinEnd.inBlkList] at h
  have hS'_diff : (S' \ (C_V : Set (ReducedVertex k))).Nonempty := ⟨.center, hcS', hcenter_not⟩
  have hspec_known : ∀ p ∈ winCutSpecs C,
      (knownS (if p.2.2.1.inBlkList C then p.2.2.2 else p.2.2.1)).isSome = true := fun p hp ↦ by
    rw [hcut_out p hp]; rfl
  obtain ⟨hcut_len, -, hcut_ends⟩ := winCut_facts hk i C S' knownS hkS hspec_known
  have hno : ∀ e x y, (reducedGoldbergGraph k).IsLink e x y →
      x ∈ (C_V : Set (ReducedVertex k)) → y ∈ S' \ (C_V : Set (ReducedVertex k)) → False := by
    intro e x y hxy hx hy
    obtain ⟨p, hp, hpy⟩ := hcut_ends e x y hxy hx hy.2
    have hfalse := hkS _ false (hcut_out p hp)
    rw [hpy] at hfalse
    exact Bool.false_ne_true (hfalse.mp hy.1)
  have hge := ncard_edgeCut_ge_of_swapChain_component_S hk hb hval hS_cut hS_eq hchain
    hCS' hC_V_ne hS'_diff hno
  dsimp only [C_V] at hge
  omega

theorem winIsoU_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {S S' : Set (ReducedVertex k)} (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') {i : ZMod (2 * k + 1)}
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    {C : List (BlockSlot × Bool)} (hchk : checkWinIsoU knownS C = true) : False := by
  simp only [checkWinIsoU, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hC_ne, hC_out⟩, hcut_in⟩, hlt13⟩ := hchk
  let C_V : Finset (ReducedVertex k) := C.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
  have hCU : (C_V : Set (ReducedVertex k)) ⊆ V(reducedGoldbergGraph k) \ S' := by
    intro x hx
    simp only [C_V, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨by simp, fun h ↦ Bool.false_ne_true ((hkS _ false (hC_out p hp)).mp h)⟩
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil C hC_ne
  have hC_V_ne : (C_V : Set (ReducedVertex k)).Nonempty :=
    ⟨(WinEnd.blk p₀.1 p₀.2).toVertex i, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨p₀, List.mem_toFinset.mpr hp₀, rfl⟩)⟩
  have hspec_known : ∀ p ∈ winCutSpecs C,
      (knownS (if p.2.2.1.inBlkList C then p.2.2.2 else p.2.2.1)).isSome = true := fun p hp ↦ by
    rw [hcut_in p hp]; rfl
  obtain ⟨hcut_len, -, hcut_ends⟩ := winCut_facts hk i C S' knownS hkS hspec_known
  have hno : ∀ e x y, (reducedGoldbergGraph k).IsLink e x y →
      x ∈ (C_V : Set (ReducedVertex k)) →
      y ∈ (V(reducedGoldbergGraph k) \ S') \ (C_V : Set (ReducedVertex k)) → False := by
    intro e x y hxy hx hy
    obtain ⟨p, hp, hpy⟩ := hcut_ends e x y hxy hx hy.2
    have htrue := (hkS _ true (hcut_in p hp)).mpr rfl
    rw [hpy] at htrue
    exact hy.1.2 htrue
  have hge := ncard_edgeCut_ge_of_swapChain_component_compl hk hb hval hS_cut hS_eq hchain
    hCU hC_V_ne hno
  dsimp only [C_V] at hge
  omega

theorem winAddSwap_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    {i : ZMod (2 * k + 1)} {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S i)
    {T : List (BlockSlot × Bool)} (hchk : checkWinAddSwap col knownS T = true) : False := by
  obtain ⟨hb, -, hS_cut, hS_eq, hc, hS_conn, hS_max⟩ := (isOptimalMaximalCut_def b S).mp hcut
  dsimp only [checkWinAddSwap] at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hT_ne, hT_nod⟩, hT_out⟩, hsum0⟩, hspec_known⟩, hhalf⟩, hreach_all⟩ := hchk
  let T_V : Finset (ReducedVertex k) := T.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
  have hTU : (T_V : Set (ReducedVertex k)) ⊆ V(reducedGoldbergGraph k) \ S := by
    intro x hx
    simp only [T_V, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨by simp, fun h ↦ Bool.false_ne_true ((hkS _ false (hT_out p hp)).mp h)⟩
  have hbT : (reducedGoldbergGraph k).vertexSum b (T_V : Set (ReducedVertex k)) = 0 := by
    rw [vertexSum_winList hk hb i hcol hT_nod]
    exact hsum0
  obtain ⟨hcut_len, hs_len, -⟩ := winCut_facts hk i T S knownS hkS hspec_known
  have hhalf_V : 2 * {e ∈ (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) |
      ∃ u v, (reducedGoldbergGraph k).IsLink e u v ∧ u ∈ (T_V : Set (ReducedVertex k)) ∧
        v ∉ (T_V : Set (ReducedVertex k)) ∧ v ∈ S}.ncard =
      ((reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k))).ncard := by
    rw [hs_len, hcut_len]; exact hhalf
  obtain ⟨hU_cut, hU_eq⟩ := phiCut_union_eq_of_swap hS_cut hbT hTU hhalf_V
  let adj0 := T.filter fun q ↦ winEdgeSpecs.any fun p ↦
    (p.2.2.1 == .blk q.1 q.2 && knownS p.2.2.2 == some true) ||
    (p.2.2.2 == .blk q.1 q.2 && knownS p.2.2.1 == some true)
  have hreach_ind : ∀ n : ℕ, ∀ q ∈ Nat.iterate (winAdjList T) n adj0,
      q ∈ T ∧ ((reducedGoldbergGraph k).induce (S ∪ (T_V : Set (ReducedVertex k)))).Reachable
        ((WinEnd.blk q.1 q.2).toVertex i) .center := by
    have hS_reach : ∀ s ∈ S,
        ((reducedGoldbergGraph k).induce (S ∪ (T_V : Set (ReducedVertex k)))).Reachable
          s .center := fun s hs ↦ by
      have hle : (reducedGoldbergGraph k).induce S ≤
          (reducedGoldbergGraph k).induce (S ∪ (T_V : Set (ReducedVertex k))) :=
        Graph.isSubgraph_iff_le.mp ⟨Set.subset_union_left,
          fun _ _ _ h ↦ ⟨h.1, .inl h.2.1, .inl h.2.2⟩⟩
      exact (hS_conn.reachable (by simpa using hs) (by simpa using hc)).mono hle
    intro n
    induction n with
    | zero =>
      intro q hq
      simp only [Nat.iterate, adj0, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨hqT, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hq
      · have hlink := winEdgeSpecs_isLink i hp
        rw [h1] at hlink
        have hq_mem : (WinEnd.blk q.1 q.2).toVertex i ∈ S ∪ (T_V : Set (ReducedVertex k)) :=
          .inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hqT, rfl⟩))
        have hv_S : p.2.2.2.toVertex i ∈ S := (hkS _ true h2).mpr rfl
        have hstep : ((reducedGoldbergGraph k).induce
            (S ∪ (T_V : Set (ReducedVertex k)))).Reachable
            ((WinEnd.blk q.1 q.2).toVertex i) (p.2.2.2.toVertex i) :=
          Graph.IsLink.reachable ⟨hlink, hq_mem, .inl hv_S⟩
        exact ⟨hqT, hstep.trans (hS_reach _ hv_S)⟩
      · have hlink := winEdgeSpecs_isLink i hp
        rw [h1] at hlink
        have hq_mem : (WinEnd.blk q.1 q.2).toVertex i ∈ S ∪ (T_V : Set (ReducedVertex k)) :=
          .inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hqT, rfl⟩))
        have hv_S : p.2.2.1.toVertex i ∈ S := (hkS _ true h2).mpr rfl
        have hstep : ((reducedGoldbergGraph k).induce
            (S ∪ (T_V : Set (ReducedVertex k)))).Reachable
            ((WinEnd.blk q.1 q.2).toVertex i) (p.2.2.1.toVertex i) :=
          Graph.IsLink.reachable ⟨hlink.symm, hq_mem, .inl hv_S⟩
        exact ⟨hqT, hstep.trans (hS_reach _ hv_S)⟩
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply'] at hq
      dsimp only [winAdjList] at hq
      rw [List.mem_append] at hq
      rcases hq with hq | hq
      · exact ih q hq
      · simp only [List.mem_filter, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq] at hq
        obtain ⟨hqT, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hq
        · cases hw : p.2.2.2 with
          | center | bp | gp | an2 | fn2 => simp [hw] at h2
          | blk s r =>
            rw [hw] at h2
            have hr' : (s, r) ∈ Nat.iterate (winAdjList T) n adj0 :=
              List.mem_of_elem_eq_true h2
            obtain ⟨hsT, hsr⟩ := ih (s, r) hr'
            have hlink := winEdgeSpecs_isLink i hp
            rw [h1, hw] at hlink
            have hq_mem : (WinEnd.blk q.1 q.2).toVertex i ∈ S ∪ (T_V : Set (ReducedVertex k)) :=
              .inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hqT, rfl⟩))
            have hs_mem : (WinEnd.blk s r).toVertex i ∈ S ∪ (T_V : Set (ReducedVertex k)) :=
              .inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨(s, r), List.mem_toFinset.mpr hsT, rfl⟩))
            have hstep : ((reducedGoldbergGraph k).induce
                (S ∪ (T_V : Set (ReducedVertex k)))).Reachable
                ((WinEnd.blk q.1 q.2).toVertex i) ((WinEnd.blk s r).toVertex i) :=
              Graph.IsLink.reachable ⟨hlink, hq_mem, hs_mem⟩
            exact ⟨hqT, hstep.trans hsr⟩
        · cases hw : p.2.2.1 with
          | center | bp | gp | an2 | fn2 => simp [hw] at h2
          | blk s r =>
            rw [hw] at h2
            have hr' : (s, r) ∈ Nat.iterate (winAdjList T) n adj0 :=
              List.mem_of_elem_eq_true h2
            obtain ⟨hsT, hsr⟩ := ih (s, r) hr'
            have hlink := winEdgeSpecs_isLink i hp
            rw [h1, hw] at hlink
            have hq_mem : (WinEnd.blk q.1 q.2).toVertex i ∈ S ∪ (T_V : Set (ReducedVertex k)) :=
              .inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hqT, rfl⟩))
            have hs_mem : (WinEnd.blk s r).toVertex i ∈ S ∪ (T_V : Set (ReducedVertex k)) :=
              .inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨(s, r), List.mem_toFinset.mpr hsT, rfl⟩))
            have hstep : ((reducedGoldbergGraph k).induce
                (S ∪ (T_V : Set (ReducedVertex k)))).Reachable
                ((WinEnd.blk q.1 q.2).toVertex i) ((WinEnd.blk s r).toVertex i) :=
              Graph.IsLink.reachable ⟨hlink.symm, hq_mem, hs_mem⟩
            exact ⟨hqT, hstep.trans hsr⟩
  have hU_conn :
      ((reducedGoldbergGraph k).induce (S ∪ (T_V : Set (ReducedVertex k)))).Connected := by
    have htoC : ∀ x ∈ S ∪ (T_V : Set (ReducedVertex k)),
        ((reducedGoldbergGraph k).induce (S ∪ (T_V : Set (ReducedVertex k)))).Reachable
          x .center := by
      rintro x (hxS | hxT)
      · have hle : (reducedGoldbergGraph k).induce S ≤
            (reducedGoldbergGraph k).induce (S ∪ (T_V : Set (ReducedVertex k))) :=
          Graph.isSubgraph_iff_le.mp ⟨Set.subset_union_left,
            fun _ _ _ h ↦ ⟨h.1, .inl h.2.1, .inl h.2.2⟩⟩
        exact (hS_conn.reachable (by simpa using hxS) (by simpa using hc)).mono hle
      · simp only [T_V, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hxT
        obtain ⟨q, hqT, rfl⟩ := hxT
        exact (hreach_ind 14 q (List.mem_of_elem_eq_true (hreach_all q hqT))).2
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨⟨.center, by simp [hc]⟩, fun u v hu hv ↦
      (htoC u (by simpa using hu)).trans (htoC v (by simpa using hv)).symm⟩
  have hle := hS_max (S ∪ (T_V : Set (ReducedVertex k))) hU_cut
    (hU_eq.trans hS_eq) (.inl hc) hU_conn
  have hdisj : Disjoint S (T_V : Set (ReducedVertex k)) := by
    rw [Set.disjoint_left]; intro x hxS hxT; exact (hTU hxT).2 hxS
  have hnc_add : (S ∪ (T_V : Set (ReducedVertex k))).ncard =
      S.ncard + (T_V : Set (ReducedVertex k)).ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil T hT_ne
  have hTV_pos : 0 < (T_V : Set (ReducedVertex k)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨(WinEnd.blk q₀.1 q₀.2).toVertex i, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨q₀, List.mem_toFinset.mpr hq₀, rfl⟩)⟩
  omega

theorem winSubSwap_step {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {S S' : Set (ReducedVertex k)} (hchain : SwapChain k b S S')
    (hcS' : ReducedVertex.center ∈ S') {i : ZMod (2 * k + 1)}
    {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    {T : List (BlockSlot × Bool)} (hchk : checkWinSubSwap col knownS T = true) :
    let T_V : Finset (ReducedVertex k) :=
      T.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
    SwapChain k b S (S' \ (T_V : Set (ReducedVertex k))) ∧
      ReducedVertex.center ∈ S' \ (T_V : Set (ReducedVertex k)) ∧
      WinKnows (updateSubKnown knownS T) (S' \ (T_V : Set (ReducedVertex k))) i := by
  dsimp only [checkWinSubSwap] at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hT_nod, hT_in⟩, hsum0⟩, hspec_known⟩, hhalf⟩ := hchk
  intro T_V
  have hTS : (T_V : Set (ReducedVertex k)) ⊆ S' := by
    intro x hx
    simp only [T_V, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hkS _ true (hT_in p hp)).mpr rfl
  have hbT : (reducedGoldbergGraph k).vertexSum b (T_V : Set (ReducedVertex k)) = 0 := by
    rw [vertexSum_winList hk hb i hcol hT_nod]
    exact hsum0
  obtain ⟨hcut_len, hs_len, -⟩ := winCut_facts hk i T S' knownS hkS hspec_known
  have hhalf_V : 2 * {e ∈ (reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k)) |
      ∃ u v, (reducedGoldbergGraph k).IsLink e u v ∧ u ∈ (T_V : Set (ReducedVertex k)) ∧
        v ∉ (T_V : Set (ReducedVertex k)) ∧ v ∈ S'}.ncard =
      ((reducedGoldbergGraph k).edgeCut (T_V : Set (ReducedVertex k))).ncard := by
    rw [hs_len, hcut_len]; exact hhalf
  have hstep : SwapStep k b S' (S' \ (T_V : Set (ReducedVertex k))) :=
    SwapStep.sub hTS hbT hhalf_V
  have hcenter_not : ReducedVertex.center ∉ (T_V : Set (ReducedVertex k)) := by
    intro hmem
    have h := (winSet_mem_iff hk i T .center).mp hmem
    simp [WinEnd.inBlkList] at h
  refine ⟨hchain.tail hstep, ⟨hcS', hcenter_not⟩, fun w v hw ↦ ?_⟩
  dsimp only [updateSubKnown] at hw
  cases hin : w.inBlkList T with
  | true =>
    simp only [hin, ↓reduceIte] at hw
    cases hw
    constructor
    · intro hmem; exact absurd ((winSet_mem_iff hk i T w).mpr hin) hmem.2
    · intro h; exact absurd h Bool.false_ne_true
  | false =>
    simp only [hin, Bool.false_eq_true, ↓reduceIte] at hw
    have hnot : w.toVertex i ∉ (T_V : Set (ReducedVertex k)) := fun hmem ↦
      Bool.false_ne_true (hin.symm.trans ((winSet_mem_iff hk i T w).mp hmem))
    exact ⟨fun hm ↦ (hkS w v hw).mp hm.1, fun hv ↦ ⟨(hkS w v hw).mpr hv, hnot⟩⟩

theorem winSubSwapLB_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {S S' : Set (ReducedVertex k)} (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') (hcS' : ReducedVertex.center ∈ S') {i : ZMod (2 * k + 1)}
    {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    {T : List (BlockSlot × Bool)}
    (hsub : checkWinSubSwap col knownS T = true)
    (hlb : checkWinLB col (updateSubKnown knownS T) = true) : False := by
  obtain ⟨hc', -, hkS'⟩ := winSubSwap_step hk hb hchain hcS' hcol hkS hsub
  exact winLB_contra hk hb hS_cut hS_eq hc' hcol hkS' hlb

theorem winSubSwapIsoS_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {S S' : Set (ReducedVertex k)} (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') (hcS' : ReducedVertex.center ∈ S') {i : ZMod (2 * k + 1)}
    {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    {T C : List (BlockSlot × Bool)}
    (hsub : checkWinSubSwap col knownS T = true)
    (hiso : checkWinIsoS (updateSubKnown knownS T) C = true) : False := by
  obtain ⟨hc', hcen', hkS'⟩ := winSubSwap_step hk hb hchain hcS' hcol hkS hsub
  exact winIsoS_contra hk hb hval hS_cut hS_eq hc' hcen' hkS' hiso

theorem winSubSwapIsoU_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {S S' : Set (ReducedVertex k)} (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') (hcS' : ReducedVertex.center ∈ S') {i : ZMod (2 * k + 1)}
    {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {knownS : WinEnd → Option Bool} (hkS : WinKnows knownS S' i)
    {T C : List (BlockSlot × Bool)}
    (hsub : checkWinSubSwap col knownS T = true)
    (hiso : checkWinIsoU (updateSubKnown knownS T) C = true) : False := by
  obtain ⟨hc', -, hkS'⟩ := winSubSwap_step hk hb hchain hcS' hcol hkS hsub
  exact winIsoU_contra hk hb hval hS_cut hS_eq hc' hkS' hiso

theorem winPath3_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {i : ZMod (2 * k + 1)} {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {u v w : BlockSlot × Bool} (hchk : checkWinPath3 col u v w = true) : False := by
  have hval' : (reducedGoldbergGraph k).valuationFlowNumber b < 9 / 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  dsimp only [checkWinPath3] at hchk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨huv, hvw⟩, huw⟩, huv_e⟩, hvw_e⟩, hcu⟩, hcv⟩ := hchk
  have hinj : Function.Injective (fun p : BlockSlot × Bool ↦ (WinEnd.blk p.1 p.2).toVertex i) :=
    fun p₁ p₂ h ↦ by
      have h1 := winEnd_toVertex_inj hk i h
      cases p₁; cases p₂; cases h1; rfl
  have hadj_of : ∀ {x y : BlockSlot × Bool},
      (∃ p ∈ winEdgeSpecs, (p.2.2.1 = WinEnd.blk x.1 x.2 ∧ p.2.2.2 = WinEnd.blk y.1 y.2) ∨
        (p.2.2.2 = WinEnd.blk x.1 x.2 ∧ p.2.2.1 = WinEnd.blk y.1 y.2)) →
      (reducedGoldbergGraph k).Adj
        ((WinEnd.blk x.1 x.2).toVertex i) ((WinEnd.blk y.1 y.2).toVertex i) := by
    rintro x y ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hlink := winEdgeSpecs_isLink i hp
      rw [h1, h2] at hlink
      exact ⟨_, hlink⟩
    · have hlink := winEdgeSpecs_isLink i hp
      rw [h1, h2] at hlink
      exact ⟨_, hlink.symm⟩
  have hbu := winColors_val hb hcol u
  have hbv := winColors_val hb hcol v
  have hbw := winColors_val hb hcol w
  exact not_mono_three_path_of_lt hb hval'
    (fun h ↦ huv (hinj h)) (fun h ↦ hvw (hinj h)) (fun h ↦ huw (hinj h))
    (by rcases u with ⟨_, _ | _⟩ <;> simp [WinEnd.toVertex])
    (by rcases v with ⟨_, _ | _⟩ <;> simp [WinEnd.toVertex])
    (by rcases w with ⟨_, _ | _⟩ <;> simp [WinEnd.toVertex])
    (hadj_of huv_e) (hadj_of hvw_e)
    (by rw [hbu, hbv, hcu]) (by rw [hbv, hbw, hcv])

theorem winTree7_contra {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {i : ZMod (2 * k + 1)} {col : BlockSlot × Bool → Bool} (hcol : WinColors col b i)
    {X : List (BlockSlot × Bool)} (hchk : checkWinTree7 col X = true) : False := by
  have hval' : (reducedGoldbergGraph k).valuationFlowNumber b < 9 / 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  dsimp only [checkWinTree7] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hnod, hlen⟩, hedges_len⟩, hmin⟩ := hchk
  have hinj : Function.Injective (fun p : BlockSlot × Bool ↦ (WinEnd.blk p.1 p.2).toVertex i) :=
    fun p₁ p₂ h ↦ by
      have h1 := winEnd_toVertex_inj hk i h
      cases p₁; cases p₂; cases h1; rfl
  let X_V : Finset (ReducedVertex k) := X.toFinset.image fun p ↦ (WinEnd.blk p.1 p.2).toVertex i
  have hXV : (X_V : Set (ReducedVertex k)) ⊆ V(reducedGoldbergGraph k) := by simp
  have hcard : X_V.card = 7 := by
    rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnod, hlen]
  have hdeg : ∀ v ∈ X_V, (reducedGoldbergGraph k).degree v = 3 := by
    intro v hv
    simp only [X_V, Finset.mem_image, List.mem_toFinset] at hv
    obtain ⟨⟨s, r⟩, _, rfl⟩ := hv
    cases r
    · exact degree_reducedGoldbergGraph_block k s i
    · exact degree_reducedGoldbergGraph_block k s (i + 1)
  let edgeList := winEdgeSpecs.filter fun p ↦ p.2.2.1.inBlkList X && p.2.2.2.inBlkList X
  let toEdge (p : ReducedEdgeSlot × Fin 3 × WinEnd × WinEnd) : ReducedEdge k :=
    (p.1, offsetIdx i p.2.1)
  have hinjE : Function.Injective (fun p : ReducedEdgeSlot × Fin 3 ↦ (p.1, offsetIdx i p.2)) := by
    rintro ⟨e₁, o₁⟩ ⟨e₂, o₂⟩ h
    obtain ⟨rfl, ho⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
    exact congrArg (e₁, ·) (offsetIdx_inj hk i ho)
  have hnod_edges : (edgeList.map toEdge).Nodup := by
    have hnod_key : (edgeList.map fun p ↦ (p.1, p.2.1)).Nodup :=
      winEdgeSpecs_nodup.sublist (List.filter_sublist.map _)
    have hmap_eq : edgeList.map toEdge =
        (edgeList.map fun p ↦ (p.1, p.2.1)).map fun q ↦ (q.1, offsetIdx i q.2) := by
      simp [List.map_map, toEdge, Function.comp_def]
    rw [hmap_eq]
    exact hnod_key.map hinjE
  have hsub_ind : ((edgeList.map toEdge).toFinset : Set (ReducedEdge k)) ⊆
      E((reducedGoldbergGraph k).induce (X_V : Set (ReducedVertex k))) := by
    intro e he
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, edgeList, List.mem_filter,
      Bool.and_eq_true] at he
    obtain ⟨p, ⟨hp, h1, h2⟩, rfl⟩ := he
    rw [Graph.edgeSet_induce]
    exact ⟨p.2.2.1.toVertex i, p.2.2.2.toVertex i, winEdgeSpecs_isLink i hp,
      (winSet_mem_iff hk i X _).mpr h1, (winSet_mem_iff hk i X _).mpr h2⟩
  have hnc_ge : 6 ≤ E((reducedGoldbergGraph k).induce (X_V : Set (ReducedVertex k))).ncard := by
    calc 6 ≤ edgeList.length := hedges_len
      _ = (edgeList.map toEdge).length := (List.length_map _).symm
      _ = ((edgeList.map toEdge).toFinset).card := (List.toFinset_card_of_nodup hnod_edges).symm
      _ = (((edgeList.map toEdge).toFinset : Set (ReducedEdge k))).ncard :=
        (Set.ncard_coe_finset _).symm
      _ ≤ E((reducedGoldbergGraph k).induce (X_V : Set (ReducedVertex k))).ncard :=
        Set.ncard_le_ncard hsub_ind (Set.toFinite _)
  have hres := not_le_one_color_of_seven_set hb hval' hXV hcard hdeg hnc_ge
  have hcount : ∀ cval : Bool,
      (X_V.filter fun v ↦ b v = if cval then 1 else -1).card =
        X.countP (fun p ↦ col p == cval) := by
    intro cval
    have hbij : (X.toFinset.filter fun p ↦ col p == cval).card =
        (X_V.filter fun v ↦ b v = if cval then 1 else -1).card := by
      refine Finset.card_bij (fun p _ ↦ (WinEnd.blk p.1 p.2).toVertex i)
        (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ hinj h) (fun v hv ↦ ?_)
      · obtain ⟨hpX, hpc⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpX, rfl⟩, ?_⟩
        rw [winColors_val hb hcol p, beq_iff_eq.mp hpc]
      · obtain ⟨hvX, hbv⟩ := Finset.mem_filter.mp hv
        obtain ⟨p, hpX, rfl⟩ := Finset.mem_image.mp hvX
        refine ⟨p, Finset.mem_filter.mpr ⟨hpX, beq_iff_eq.mpr ?_⟩, rfl⟩
        rw [winColors_val hb hcol p] at hbv
        cases hc : col p <;> cases cval <;> simp_all
    rw [← hbij, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnod.filter _)]
    congr 1
    ext p
    simp
  have hcb : (fun p ↦ (col p == false)) = (fun p ↦ !col p) := by
    funext p; cases col p <;> rfl
  have hct : (fun p ↦ (col p == true)) = col := by
    funext p; cases col p <;> rfl
  rcases hmin with h | h
  · apply hres.1
    have hc := hcount false
    simp only [Bool.false_eq_true, ↓reduceIte, hcb] at hc
    rw [hc]
    exact h
  · apply hres.2
    have hc := hcount true
    simp only [↓reduceIte, hct] at hc
    rw [hc]
    exact h

end WindowEngine

end Papers.arxiv_2109_02921
