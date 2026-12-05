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

public import Papers.arxiv_2109_02921.ColoringAndBoundary

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Block Type Taxonomy and Symmetry Transfers (`revIso` and `twistIso`)

This module defines the 42 basic types (`BasicType`), all 84 block types (`BlockType`),
extended-block neighbor requirements (`ExtSlot`, `HasPreBlockType`, `HasBlockType`), and
symmetry transfers of maximal connected optimal cuts along `revIso` and `twistIso`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph

/-! ### Extended Slots, 42 Basic Types, and 84 Block Types -/

section BlockTypeDefs

/-- The four external block-adjacent slots of extended block `i`:
`bp` (`b_{i-1}`), `gp` (`g_{i-1}`), `an` (`a_{i+1}`), `fn` (`f_{i+1}`). -/
inductive ExtSlot
  | bp | gp | an | fn
  deriving DecidableEq, Repr

/-- Equivalence between `ExtSlot` and `Fin 4`. -/
@[expose] def extSlotEquivFin : ExtSlot ≃ Fin 4 where
  toFun | .bp => 0 | .gp => 1 | .an => 2 | .fn => 3
  invFun | 0 => .bp | 1 => .gp | 2 => .an | 3 => .fn
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeExtSlot : Fintype ExtSlot := Fintype.ofEquiv _ extSlotEquivFin.symm

/-- Action of block reversal (`revIso`) on `ExtSlot`. -/
@[expose] def ExtSlot.rev : ExtSlot → ExtSlot
  | .bp => .an | .gp => .fn | .an => .bp | .fn => .gp

@[simp] theorem ExtSlot.rev_rev (e : ExtSlot) : e.rev.rev = e := by cases e <;> rfl

/-- Action of block twisting (`twistIso`) on `ExtSlot`. -/
@[expose] def ExtSlot.twist : ExtSlot → ExtSlot
  | .bp => .fn | .gp => .an | .an => .gp | .fn => .bp

@[simp] theorem ExtSlot.twist_twist (e : ExtSlot) : e.twist.twist = e := by cases e <;> rfl

/-- The vertex of `H_{2k+1}` corresponding to external slot `e` around block `i`. -/
@[expose] def ExtSlot.toVertex {k : ℕ} (i : ZMod (2 * k + 1)) : ExtSlot → ReducedVertex k
  | .bp => .block .b (i - 1)
  | .gp => .block .g (i - 1)
  | .an => .block .a (i + 1)
  | .fn => .block .f (i + 1)

@[simp] theorem ExtSlot.toVertex_rev {k : ℕ} (i : ZMod (2 * k + 1)) (e : ExtSlot) :
    (e.toVertex i).rev = e.rev.toVertex (-i) := by
  cases e <;> simp [ExtSlot.toVertex, ExtSlot.rev, sub_eq_add_neg, add_comm]

@[simp] theorem ExtSlot.toVertex_twist {k : ℕ} (i : ZMod (2 * k + 1)) (e : ExtSlot) :
    (e.toVertex i).twist = e.twist.toVertex (-i) := by
  cases e <;> simp [ExtSlot.toVertex, ExtSlot.twist, sub_eq_add_neg, add_comm]

/-- The 42 basic block types (`A_1..N_1`, `A_2..H_2`, twisted `A_4..H_4`, and `A_3..L_3`). -/
inductive BasicType
  | A1 | B1 | C1 | D1 | E1 | F1 | G1 | H1 | I1 | J1 | K1 | L1 | M1 | N1
  | A2 | B2 | C2 | D2 | E2 | F2 | G2 | H2
  | A4 | B4 | C4 | D4 | E4 | F4 | G4 | H4
  | A3 | B3 | C3 | D3 | E3 | F3 | G3 | H3 | I3 | J3 | K3 | L3
  deriving DecidableEq, Repr

/-- Index `0..41` of a `BasicType`. -/
@[expose] def basicTypeToNat : BasicType → ℕ
  | .A1 => 0  | .B1 => 1  | .C1 => 2  | .D1 => 3  | .E1 => 4  | .F1 => 5  | .G1 => 6
  | .H1 => 7  | .I1 => 8  | .J1 => 9  | .K1 => 10 | .L1 => 11 | .M1 => 12 | .N1 => 13
  | .A2 => 14 | .B2 => 15 | .C2 => 16 | .D2 => 17 | .E2 => 18 | .F2 => 19 | .G2 => 20 | .H2 => 21
  | .A4 => 22 | .B4 => 23 | .C4 => 24 | .D4 => 25 | .E4 => 26 | .F4 => 27 | .G4 => 28 | .H4 => 29
  | .A3 => 30 | .B3 => 31 | .C3 => 32 | .D3 => 33 | .E3 => 34 | .F3 => 35 | .G3 => 36 | .H3 => 37
  | .I3 => 38 | .J3 => 39 | .K3 => 40 | .L3 => 41

/-- Inverse of `basicTypeToNat` on `Fin 42`. -/
@[expose] def natToBasicType (i : Fin 42) : BasicType :=
  match i.1 with
  | 0 => .A1  | 1 => .B1  | 2 => .C1  | 3 => .D1  | 4 => .E1  | 5 => .F1  | 6 => .G1
  | 7 => .H1  | 8 => .I1  | 9 => .J1  | 10 => .K1 | 11 => .L1 | 12 => .M1 | 13 => .N1
  | 14 => .A2 | 15 => .B2 | 16 => .C2 | 17 => .D2 | 18 => .E2 | 19 => .F2 | 20 => .G2 | 21 => .H2
  | 22 => .A4 | 23 => .B4 | 24 => .C4 | 25 => .D4 | 26 => .E4 | 27 => .F4 | 28 => .G4 | 29 => .H4
  | 30 => .A3 | 31 => .B3 | 32 => .C3 | 33 => .D3 | 34 => .E3 | 35 => .F3 | 36 => .G3 | 37 => .H3
  | 38 => .I3 | 39 => .J3 | 40 => .K3 | _ => .L3

/-- Equivalence between `BasicType` and `Fin 42`. -/
@[expose] def basicTypeEquivFin : BasicType ≃ Fin 42 where
  toFun b := ⟨basicTypeToNat b, by cases b <;> decide⟩
  invFun := natToBasicType
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeBasicType : Fintype BasicType := Fintype.ofEquiv _ basicTypeEquivFin.symm

/-- Twisting map swapping `X_2 ↔ X_4` on `BasicType`. -/
@[expose] def BasicType.twist : BasicType → BasicType
  | .A2 => .A4 | .B2 => .B4 | .C2 => .C4 | .D2 => .D4
  | .E2 => .E4 | .F2 => .F4 | .G2 => .G4 | .H2 => .H4
  | .A4 => .A2 | .B4 => .B2 | .C4 => .C2 | .D4 => .D2
  | .E4 => .E2 | .F4 => .F2 | .G4 => .G2 | .H4 => .H2
  | b => b

@[simp] theorem BasicType.twist_twist (b : BasicType) : b.twist.twist = b := by
  cases b <;> rfl

/-- Colouring (`true` = white `+1`, `false` = black `-1`) of a `BasicType`. -/
@[expose] def BasicType.col : BasicType → BlockSlot → Bool
  | .A1 | .B1 | .C1 | .D1 | .E1 => conf1
  | .F1 | .G1 | .H1 | .I1 | .J1 | .K1 | .L1 | .M1 | .N1 => conf1.flip
  | .A2 | .B2 | .C2 => conf2
  | .D2 | .E2 | .F2 | .G2 | .H2 => conf2.flip
  | .A4 | .B4 | .C4 => conf2.twist
  | .D4 | .E4 | .F4 | .G4 | .H4 => conf2.flip.twist
  | .A3 | .B3 | .C3 | .D3 | .E3 | .F3 | .G3 => conf3
  | .H3 | .I3 | .J3 | .K3 | .L3 => conf3.flip

/-- Base `S`-membership indicator on non-twisted `BasicType`s (and helper for `X_4`). -/
@[expose] def BasicType.baseInS : BasicType → BlockSlot → Bool
  | .A1, _ => true
  | .B1, .g => false | .B1, _ => true
  | .C1, .a => false | .C1, _ => true
  | .D1, .a => false | .D1, .g => false | .D1, _ => true
  | .E1, .d => true  | .E1, .e => true  | .E1, _ => false
  | .F1, _ => true
  | .G1, .f => false | .G1, _ => true
  | .H1, .b => false | .H1, _ => true
  | .I1, .a => true  | .I1, .b => true  | .I1, .c => true  | .I1, _ => false
  | .J1, .c => true  | .J1, .f => true  | .J1, .g => true  | .J1, _ => false
  | .K1, .a => true  | .K1, .g => true  | .K1, _ => false
  | .L1, .a => true  | .L1, _ => false
  | .M1, .g => true  | .M1, _ => false
  | .N1, _ => false
  | .A2, _ => true
  | .B2, .a => false | .B2, .e => false | .B2, _ => true
  | .C2, .d => true  | .C2, _ => false
  | .D2, _ => true
  | .E2, .f => false | .E2, .g => false | .E2, _ => true
  | .F2, .b => false | .F2, _ => true
  | .G2, .a => true  | .G2, .c => true  | .G2, .d => true  | .G2, .e => true  | .G2, _ => false
  | .H2, _ => false
  | .A3, _ => true
  | .B3, .a => false | .B3, .e => false | .B3, _ => true
  | .C3, .c => false | .C3, .f => false | .C3, _ => true
  | .D3, .b => true  | .D3, .d => true  | .D3, .g => true  | .D3, _ => false
  | .E3, .b => true  | .E3, .d => true  | .E3, _ => false
  | .F3, .d => true  | .F3, .g => true  | .F3, _ => false
  | .G3, .d => true  | .G3, _ => false
  | .H3, _ => true
  | .I3, .g => false | .I3, _ => true
  | .J3, .b => false | .J3, _ => true
  | .K3, .b => false | .K3, .g => false | .K3, _ => true
  | .L3, _ => false
  | _, _ => false

/-- `S`-membership indicator (`true` iff slot `s ∈ S`) of a `BasicType`. -/
@[expose] def BasicType.inS : BasicType → BlockSlot → Bool
  | .A4, s => BasicType.baseInS .A2 s.twist | .B4, s => BasicType.baseInS .B2 s.twist
  | .C4, s => BasicType.baseInS .C2 s.twist | .D4, s => BasicType.baseInS .D2 s.twist
  | .E4, s => BasicType.baseInS .E2 s.twist | .F4, s => BasicType.baseInS .F2 s.twist
  | .G4, s => BasicType.baseInS .G2 s.twist | .H4, s => BasicType.baseInS .H2 s.twist
  | t, s => BasicType.baseInS t s

/-- Base pre-`H_2` external constraints on non-twisted `BasicType`s. -/
@[expose] def BasicType.basePreExtReq : BasicType → ExtSlot → Option Bool
  | .A1, .bp => some true  | .A1, .fn => some true
  | .B1, .bp => some true  | .B1, .fn => some false
  | .C1, .bp => some false | .C1, .fn => some true
  | .D1, .bp => some false | .D1, .fn => some false
  | .E1, .gp => some false | .E1, .an => some false
  | .F1, .gp => some true  | .F1, .an => some true
  | .G1, .gp => some false | .G1, .an => some true
  | .H1, .gp => some true  | .H1, .an => some false
  | .I1, .bp => some true  | .I1, .gp => some false
  | .I1, .an => some true  | .I1, .fn => some false
  | .J1, .bp => some false | .J1, .gp => some true
  | .J1, .an => some false | .J1, .fn => some true
  | .K1, .bp => some true  | .K1, .fn => some true
  | .L1, .bp => some true  | .L1, .an => some false | .L1, .fn => some false
  | .M1, .bp => some false | .M1, .gp => some false | .M1, .fn => some true
  | .N1, .bp => some false | .N1, .fn => some false
  | .A2, .bp => some true
  | .B2, .bp => some false
  | .C2, .gp => some false | .C2, .an => some false | .C2, .fn => some false
  | .D2, .gp => some true  | .D2, .an => some true  | .D2, .fn => some true
  | .E2, .an => some true
  | .F2, .gp => some true  | .F2, .an => some false | .F2, .fn => some true
  | .G2, .bp => some true  | .G2, .an => some false
  | .A3, .bp => some true  | .A3, .gp => some true
  | .B3, .bp => some false | .B3, .gp => some true
  | .C3, .bp => some true  | .C3, .gp => some false
  | .D3, .bp => some false | .D3, .gp => some false
  | .D3, .an => some true  | .D3, .fn => some true
  | .E3, .an => some true  | .E3, .fn => some false
  | .F3, .an => some false | .F3, .fn => some true
  | .G3, .an => some false | .G3, .fn => some false
  | .H3, .an => some true  | .H3, .fn => some true
  | .I3, .an => some true  | .I3, .fn => some false
  | .J3, .an => some false | .J3, .fn => some true
  | .K3, .an => some false | .K3, .fn => some false
  | .L3, .bp => some false | .L3, .gp => some false
  | _, _ => none

/-- Pre-`H_2` external constraints (all single-block-provable `ExtSlot` requirements). -/
@[expose] def BasicType.preExtReq : BasicType → ExtSlot → Option Bool
  | .A4, e => BasicType.basePreExtReq .A2 e.twist
  | .B4, e => BasicType.basePreExtReq .B2 e.twist
  | .C4, e => BasicType.basePreExtReq .C2 e.twist
  | .D4, e => BasicType.basePreExtReq .D2 e.twist
  | .E4, e => BasicType.basePreExtReq .E2 e.twist
  | .F4, e => BasicType.basePreExtReq .F2 e.twist
  | .G4, e => BasicType.basePreExtReq .G2 e.twist
  | .H4, e => BasicType.basePreExtReq .H2 e.twist
  | t, e => BasicType.basePreExtReq t e

/-- Full external constraints from `Figures 3--5` (`gall1..55.mps`). -/
@[expose] def BasicType.extReq : BasicType → ExtSlot → Option Bool
  | .H2, .gp => some false | .H2, .an => some false | .H2, .fn => some false
  | .H4, .an => some false | .H4, .gp => some false | .H4, .bp => some false
  | t, e => t.preExtReq e

/-- All 84 block types: a `BasicType` together with a reversal flag (`X` vs `X^T`). -/
@[ext] structure BlockType where
  /-- Underlying basic type. -/
  basic : BasicType
  /-- Whether the block orientation is reversed (`X^T`). -/
  isRev : Bool
  deriving Repr

/-- Explicit decidable equality on `BlockType` (exposed for kernel `decide`). -/
@[expose] def BlockType.decEq (x y : BlockType) : Decidable (x = y) :=
  if hb : x.basic = y.basic then
    if hr : x.isRev = y.isRev then isTrue (by cases x; cases y; cases hb; cases hr; rfl)
    else isFalse (fun h ↦ hr (congrArg BlockType.isRev h))
  else isFalse (fun h ↦ hb (congrArg BlockType.basic h))

instance instDecidableEqBlockType : DecidableEq BlockType := BlockType.decEq

/-- Explicit list of all 42 `BasicType` values. -/
@[expose] def allBasicTypes : List BasicType :=
  [ .A1, .B1, .C1, .D1, .E1, .F1, .G1, .H1, .I1, .J1, .K1, .L1, .M1, .N1,
    .A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2,
    .A4, .B4, .C4, .D4, .E4, .F4, .G4, .H4,
    .A3, .B3, .C3, .D3, .E3, .F3, .G3, .H3, .I3, .J3, .K3, .L3 ]

theorem mem_allBasicTypes (bt : BasicType) : bt ∈ allBasicTypes := by
  cases bt <;> decide

/-- Explicit list of all 84 `BlockType` values. -/
@[expose] def allBlockTypes : List BlockType :=
  allBasicTypes.flatMap fun bt ↦ [⟨bt, false⟩, ⟨bt, true⟩]

theorem mem_allBlockTypes (t : BlockType) : t ∈ allBlockTypes := by
  rcases t with ⟨bt, r⟩
  rw [allBlockTypes, List.mem_flatMap]
  exact ⟨bt, mem_allBasicTypes bt, by cases r <;> simp⟩

/-- Equivalence between `BlockType` and `BasicType × Bool`. -/
@[expose] def blockTypeEquivProd : BlockType ≃ BasicType × Bool where
  toFun t := (t.basic, t.isRev)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBlockType : Fintype BlockType := Fintype.ofEquiv _ blockTypeEquivProd.symm

/-- Reversal involution `X ↦ X^T` on `BlockType`. -/
@[expose] def BlockType.rev (t : BlockType) : BlockType := ⟨t.basic, !t.isRev⟩

@[simp] theorem BlockType.rev_rev (t : BlockType) : t.rev.rev = t := by
  ext <;> simp [BlockType.rev]

/-- Twisting map on `BlockType` swapping `X_2 ↔ X_4` and `X_2^T ↔ X_4^T`. -/
@[expose] def BlockType.twist (t : BlockType) : BlockType := ⟨t.basic.twist, t.isRev⟩

@[simp] theorem BlockType.twist_twist (t : BlockType) : t.twist.twist = t := by
  ext <;> simp [BlockType.twist]

/-- Colouring (`true` = white `+1`, `false` = black `-1`) of a `BlockType`. -/
@[expose] def BlockType.col (t : BlockType) (s : BlockSlot) : Bool :=
  t.basic.col (if t.isRev then s.rev else s)

/-- `S`-membership indicator of a `BlockType`. -/
@[expose] def BlockType.inS (t : BlockType) (s : BlockSlot) : Bool :=
  t.basic.inS (if t.isRev then s.rev else s)

/-- Pre-`H_2` external constraints on a `BlockType`. -/
@[expose] def BlockType.preExtReq (t : BlockType) (e : ExtSlot) : Option Bool :=
  t.basic.preExtReq (if t.isRev then e.rev else e)

/-- Full external constraints on a `BlockType`. -/
@[expose] def BlockType.extReq (t : BlockType) (e : ExtSlot) : Option Bool :=
  t.basic.extReq (if t.isRev then e.rev else e)

@[simp] theorem BlockType.col_rev (t : BlockType) (s : BlockSlot) :
    t.rev.col s = t.col s.rev := by
  cases t with | mk b r => cases r <;> simp [BlockType.rev, BlockType.col]

@[simp] theorem BlockType.inS_rev (t : BlockType) (s : BlockSlot) :
    t.rev.inS s = t.inS s.rev := by
  cases t with | mk b r => cases r <;> simp [BlockType.rev, BlockType.inS]

@[simp] theorem BlockType.preExtReq_rev (t : BlockType) (e : ExtSlot) :
    t.rev.preExtReq e = t.preExtReq e.rev := by
  cases t with | mk b r => cases r <;> simp [BlockType.rev, BlockType.preExtReq]

@[simp] theorem BlockType.extReq_rev (t : BlockType) (e : ExtSlot) :
    t.rev.extReq e = t.extReq e.rev := by
  cases t with | mk b r => cases r <;> simp [BlockType.rev, BlockType.extReq]

/-- Pre-`H_2` realization predicate for `(b, S)` at block `i`. -/
def HasPreBlockType {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) (t : BlockType) : Prop :=
  (∀ s : BlockSlot, blockColoringOf b i s = t.col s) ∧
  (∀ s : BlockSlot, ReducedVertex.block s i ∈ S ↔ t.inS s = true) ∧
  (∀ e : ExtSlot, ∀ v : Bool, t.preExtReq e = some v → (e.toVertex i ∈ S ↔ v = true))

/-- Specification lemma for `HasPreBlockType`. -/
theorem hasPreBlockType_def {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) (t : BlockType) :
    HasPreBlockType b S i t ↔
      (∀ s : BlockSlot, blockColoringOf b i s = t.col s) ∧
      (∀ s : BlockSlot, ReducedVertex.block s i ∈ S ↔ t.inS s = true) ∧
      (∀ e : ExtSlot, ∀ v : Bool, t.preExtReq e = some v → (e.toVertex i ∈ S ↔ v = true)) :=
  Iff.rfl

/-- Full realization predicate for `(b, S)` at block `i` matching `Claim 10`. -/
def HasBlockType {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) (t : BlockType) : Prop :=
  (∀ s : BlockSlot, blockColoringOf b i s = t.col s) ∧
  (∀ s : BlockSlot, ReducedVertex.block s i ∈ S ↔ t.inS s = true) ∧
  (∀ e : ExtSlot, ∀ v : Bool, t.extReq e = some v → (e.toVertex i ∈ S ↔ v = true))

/-- Specification lemma for `HasBlockType`. -/
theorem hasBlockType_def {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) (t : BlockType) :
    HasBlockType b S i t ↔
      (∀ s : BlockSlot, blockColoringOf b i s = t.col s) ∧
      (∀ s : BlockSlot, ReducedVertex.block s i ∈ S ↔ t.inS s = true) ∧
      (∀ e : ExtSlot, ∀ v : Bool, t.extReq e = some v → (e.toVertex i ∈ S ↔ v = true)) :=
  Iff.rfl

theorem HasBlockType.toPre {k : ℕ} {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)}
    {i : ZMod (2 * k + 1)} {t : BlockType} (ht : HasBlockType b S i t) :
    HasPreBlockType b S i t := by
  refine ⟨ht.1, ht.2.1, fun e v he ↦ ht.2.2 e v ?_⟩
  rcases t with ⟨bt, r⟩
  dsimp only [BlockType.preExtReq] at he
  dsimp only [BlockType.extReq]
  cases bt <;> cases r <;> try exact he
  all_goals
    cases e <;> simp_all [BasicType.preExtReq, BasicType.basePreExtReq]

private theorem blockColoringOf_rev {k : ℕ} (b : ReducedVertex k → ℤ) (i : ZMod (2 * k + 1))
    (s : BlockSlot) :
    blockColoringOf (fun v ↦ b v.rev) (-i) s = blockColoringOf b i s.rev := by
  change decide (b (ReducedVertex.block s (-i)).rev = 1) = decide (b (.block s.rev i) = 1)
  rw [ReducedVertex.rev_block, neg_neg]

private theorem blockColoringOf_twist {k : ℕ} (b : ReducedVertex k → ℤ) (i : ZMod (2 * k + 1))
    (s : BlockSlot) :
    blockColoringOf (fun v ↦ b v.twist) (-i) s = blockColoringOf b i s.twist := by
  change decide (b (ReducedVertex.block s (-i)).twist = 1) = decide (b (.block s.twist i) = 1)
  rw [ReducedVertex.twist_block, neg_neg]

theorem hasPreBlockType_rev_iff {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) (t : BlockType) :
    HasPreBlockType b S i t.rev ↔
      HasPreBlockType (fun v ↦ b v.rev) (ReducedVertex.rev ⁻¹' S) (-i) t := by
  simp only [HasPreBlockType, BlockType.col_rev, BlockType.inS_rev, BlockType.preExtReq_rev]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun e v he ↦ ?_⟩
    · rw [blockColoringOf_rev]; simpa using h1 s.rev
    · have hs := h2 s.rev; simpa [Set.mem_preimage] using hs
    · have he' := h3 e.rev v (by simpa using he); simpa [Set.mem_preimage] using he'
  · refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun e v he ↦ ?_⟩
    · have hs := h1 s.rev; rw [blockColoringOf_rev, BlockSlot.rev_rev] at hs; exact hs
    · have hs := h2 s.rev; simpa [Set.mem_preimage] using hs
    · have he' := h3 e.rev v (by simpa using he); simpa [Set.mem_preimage] using he'

theorem hasBlockType_rev_iff {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) (t : BlockType) :
    HasBlockType b S i t.rev ↔
      HasBlockType (fun v ↦ b v.rev) (ReducedVertex.rev ⁻¹' S) (-i) t := by
  simp only [HasBlockType, BlockType.col_rev, BlockType.inS_rev, BlockType.extReq_rev]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun e v he ↦ ?_⟩
    · rw [blockColoringOf_rev]; simpa using h1 s.rev
    · have hs := h2 s.rev; simpa [Set.mem_preimage] using hs
    · have he' := h3 e.rev v (by simpa using he); simpa [Set.mem_preimage] using he'
  · refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun e v he ↦ ?_⟩
    · have hs := h1 s.rev; rw [blockColoringOf_rev, BlockSlot.rev_rev] at hs; exact hs
    · have hs := h2 s.rev; simpa [Set.mem_preimage] using hs
    · have he' := h3 e.rev v (by simpa using he); simpa [Set.mem_preimage] using he'

theorem basicType_twist_col (bt : BasicType)
    (h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType))
    (s : BlockSlot) : bt.twist.col s = bt.col s.twist := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;> rfl

theorem basicType_twist_inS (bt : BasicType)
    (h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType))
    (s : BlockSlot) : bt.twist.inS s = bt.inS s.twist := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;> rfl

theorem basicType_twist_preExtReq (bt : BasicType)
    (h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType))
    (e : ExtSlot) : bt.twist.preExtReq e = bt.preExtReq e.twist := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases e <;> rfl

theorem basicType_twist_extReq (bt : BasicType)
    (h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType))
    (e : ExtSlot) : bt.twist.extReq e = bt.extReq e.twist := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases e <;> rfl

theorem hasPreBlockType_twist_of_conf2 {k : ℕ} (b : ReducedVertex k → ℤ)
    (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1)) (bt : BasicType)
    (h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType))
    (ht : HasPreBlockType (fun v ↦ b v.twist) (ReducedVertex.twist ⁻¹' S) (-i) ⟨bt, false⟩) :
    HasPreBlockType b S i ⟨bt.twist, false⟩ := by
  obtain ⟨hc, hs, he⟩ := ht
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun e v hv ↦ ?_⟩
  · have h := hc s.twist
    rw [blockColoringOf_twist, BlockSlot.twist_twist] at h
    simpa [BlockType.col, basicType_twist_col bt h2] using h
  · have h := hs s.twist
    simp only [BlockType.inS, Set.mem_preimage, ReducedVertex.twist_block, neg_neg] at h
    simpa [BlockType.inS, basicType_twist_inS bt h2] using h
  · have hv' : (⟨bt, false⟩ : BlockType).preExtReq e.twist = some v := by
      simpa [BlockType.preExtReq, basicType_twist_preExtReq bt h2] using hv
    simpa [Set.mem_preimage] using he e.twist v hv'

theorem hasBlockType_twist_of_conf2 {k : ℕ} (b : ReducedVertex k → ℤ)
    (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1)) (bt : BasicType)
    (h2 : bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType))
    (ht : HasBlockType (fun v ↦ b v.twist) (ReducedVertex.twist ⁻¹' S) (-i) ⟨bt, false⟩) :
    HasBlockType b S i ⟨bt.twist, false⟩ := by
  obtain ⟨hc, hs, he⟩ := ht
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun e v hv ↦ ?_⟩
  · have h := hc s.twist
    rw [blockColoringOf_twist, BlockSlot.twist_twist] at h
    simpa [BlockType.col, basicType_twist_col bt h2] using h
  · have h := hs s.twist
    simp only [BlockType.inS, Set.mem_preimage, ReducedVertex.twist_block, neg_neg] at h
    simpa [BlockType.inS, basicType_twist_inS bt h2] using h
  · have hv' : (⟨bt, false⟩ : BlockType).extReq e.twist = some v := by
      simpa [BlockType.extReq, basicType_twist_extReq bt h2] using hv
    simpa [Set.mem_preimage] using he e.twist v hv'

theorem basicType_isConf2_of_col_eq {bt : BasicType} {s : BlockSlot → Bool}
    (h : ∀ x, s x = bt.col x) :
    bt ∈ ([.A2, .B2, .C2, .D2, .E2, .F2, .G2, .H2] : List BasicType) ∨
      ¬ ((∀ x, s x = conf2 x) ∨ (∀ x, s x = conf2.flip x)) := by
  have hs : s = bt.col := funext h
  subst hs
  cases bt
  all_goals first
    | (left; decide)
    | (right; decide)

end BlockTypeDefs

/-! ### Symmetry Transfers of Optimal Cuts (`revIso` and `twistIso`) -/

section SymmetryTransfers

/-- Bundled optimal-cut data (`goldberg.tex:188-190`) for an orientable balanced valuation `b`
with `φ(b) < 4 + 1 / (k + 1)` and maximal connected optimal cut `S` containing `.center`. -/
def IsOptimalMaximalCut {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k)) : Prop :=
  (reducedGoldbergGraph k).IsOrientableBalancedValuation b ∧
    (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1) ∧
    ((reducedGoldbergGraph k).edgeCut S).Nonempty ∧
    (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b ∧
    ReducedVertex.center ∈ S ∧
    ((reducedGoldbergGraph k).induce S).Connected ∧
    (∀ S' : Set (ReducedVertex k),
      ((reducedGoldbergGraph k).edgeCut S').Nonempty →
      (reducedGoldbergGraph k).phiCut b S' = (reducedGoldbergGraph k).valuationFlowNumber b →
      ReducedVertex.center ∈ S' →
      ((reducedGoldbergGraph k).induce S').Connected →
      S'.ncard ≤ S.ncard)

theorem isOptimalMaximalCut_def {k : ℕ} (b : ReducedVertex k → ℤ) (S : Set (ReducedVertex k)) :
    IsOptimalMaximalCut b S ↔
      (reducedGoldbergGraph k).IsOrientableBalancedValuation b ∧
        (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1) ∧
        ((reducedGoldbergGraph k).edgeCut S).Nonempty ∧
        (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b ∧
        ReducedVertex.center ∈ S ∧
        ((reducedGoldbergGraph k).induce S).Connected ∧
        (∀ S' : Set (ReducedVertex k),
          ((reducedGoldbergGraph k).edgeCut S').Nonempty →
          (reducedGoldbergGraph k).phiCut b S' = (reducedGoldbergGraph k).valuationFlowNumber b →
          ReducedVertex.center ∈ S' →
          ((reducedGoldbergGraph k).induce S').Connected →
          S'.ncard ≤ S.ncard) :=
  Iff.rfl

private theorem iso_optimalCut_transfer {k : ℕ}
    (f : (reducedGoldbergGraph k).Iso (reducedGoldbergGraph k))
    (hcenter_fix : (f.vertexEquiv ⟨.center, by simp⟩).1 = .center)
    {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)}
    (hcut : IsOptimalMaximalCut b S) :
    IsOptimalMaximalCut (fun v ↦ b (f.vertexEquiv ⟨v, by simp⟩).1) (f.symm.mapVertexSet S) := by
  obtain ⟨hb, hval, hS_cut, hS_eq, hc, hS_conn, hS_max⟩ := hcut
  have hV : V(reducedGoldbergGraph k) = Set.univ := vertexSet_reducedGoldbergGraph k
  have hb' := iso_isOrientableBalancedValuation_comap f hV hb
  have hval_eq := iso_valuationFlowNumber_comap f hV b
  have hval' : (reducedGoldbergGraph k).valuationFlowNumber
      (fun v ↦ b (f.vertexEquiv ⟨v, by simp⟩).1) < 4 + 1 / ((k : ℝ) + 1) := by
    simpa [hval_eq] using hval
  have hmapS : f.mapVertexSet (f.symm.mapVertexSet S) = S := by
    rw [← Graph.Iso.mapVertexSet_trans, f.symm_trans_self, Graph.Iso.mapVertexSet_refl, hV,
      Set.inter_univ]
  have hS'_cut : ((reducedGoldbergGraph k).edgeCut (f.symm.mapVertexSet S)).Nonempty := by
    have h1 :
        (f.mapEdgeSet ((reducedGoldbergGraph k).edgeCut (f.symm.mapVertexSet S))).Nonempty := by
      rw [f.mapEdgeSet_edgeCut, hmapS]; exact hS_cut
    exact (f.mapEdgeSet_nonempty_iff Graph.edgeCut_subset_edgeSet).mp h1
  have hS'_eq : (reducedGoldbergGraph k).phiCut (fun v ↦ b (f.vertexEquiv ⟨v, by simp⟩).1)
      (f.symm.mapVertexSet S) =
      (reducedGoldbergGraph k).valuationFlowNumber (fun v ↦ b (f.vertexEquiv ⟨v, by simp⟩).1) := by
    rw [iso_phiCut_comap f hV b, hmapS, hval_eq, hS_eq]
  have hc' : ReducedVertex.center ∈ f.symm.mapVertexSet S := by
    rw [f.symm.mem_mapVertexSet_iff S ⟨.center, by simp⟩, Graph.Iso.symm_vertexEquiv,
      Equiv.symm_symm, hcenter_fix]
    exact hc
  have hS'_conn : ((reducedGoldbergGraph k).induce (f.symm.mapVertexSet S)).Connected := by
    rw [iso_induce_connected_comap f hV, hmapS]; exact hS_conn
  have hnc_map : ∀ A : Set (ReducedVertex k), (f.mapVertexSet A).ncard = A.ncard := fun A ↦ by
    have hmem : ∀ (x : ReducedVertex k),
        x ∈ f.mapVertexSet A ↔ (f.vertexEquiv.symm ⟨x, by simp⟩).1 ∈ A := fun x ↦
      f.mem_mapVertexSet_iff A ⟨x, by simp⟩
    refine Set.ncard_congr (fun v _ ↦ (f.vertexEquiv.symm ⟨v, by simp⟩).1)
      (fun v hv ↦ (hmem v).mp hv)
      (fun u v _ _ huv ↦ congrArg Subtype.val (f.vertexEquiv.symm.injective (Subtype.ext huv)))
      fun w hw ↦ ⟨(f.vertexEquiv ⟨w, by simp⟩).1, (hmem _).mpr (by simpa using hw), by simp⟩
  refine ⟨hb', hval', hS'_cut, hS'_eq, hc', hS'_conn, fun T hTc hTeq hTcen hTcon ↦ ?_⟩
  have hTf_cut : ((reducedGoldbergGraph k).edgeCut (f.mapVertexSet T)).Nonempty := by
    rw [← f.mapEdgeSet_edgeCut]
    exact (f.mapEdgeSet_nonempty_iff Graph.edgeCut_subset_edgeSet).mpr hTc
  have hTf_eq : (reducedGoldbergGraph k).phiCut b (f.mapVertexSet T) =
      (reducedGoldbergGraph k).valuationFlowNumber b := by
    rw [← iso_phiCut_comap f hV b T, hTeq, hval_eq]
  have hTf_cen : ReducedVertex.center ∈ f.mapVertexSet T := by
    rw [f.mem_mapVertexSet_iff T ⟨.center, by simp⟩]
    have hinv : f.vertexEquiv.symm ⟨.center, by simp⟩ = ⟨.center, by simp⟩ :=
      f.vertexEquiv.symm_apply_eq.mpr (Subtype.ext hcenter_fix.symm)
    rw [hinv]
    exact hTcen
  have hTf_con : ((reducedGoldbergGraph k).induce (f.mapVertexSet T)).Connected :=
    (iso_induce_connected_comap f hV T).mp hTcon
  have hle := hS_max (f.mapVertexSet T) hTf_cut hTf_eq hTf_cen hTf_con
  rw [hnc_map T] at hle
  calc T.ncard ≤ S.ncard := hle
    _ = (f.mapVertexSet (f.symm.mapVertexSet S)).ncard := by rw [hmapS]
    _ = (f.symm.mapVertexSet S).ncard := hnc_map _

/-- Symmetry transfer of all optimal-cut assumptions along `revIso`. -/
theorem optimalCut_rev {k : ℕ} {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)}
    (hcut : IsOptimalMaximalCut b S) :
    IsOptimalMaximalCut (fun v ↦ b v.rev) (ReducedVertex.rev ⁻¹' S) := by
  have h := iso_optimalCut_transfer (revIso k) (by simp) hcut
  have hb_eq : (fun v : ReducedVertex k ↦ b ((revIso k).vertexEquiv ⟨v, by simp⟩).1) =
      fun v ↦ b v.rev := by funext v; simp
  have hS_pre : (revIso k).symm.mapVertexSet S = ReducedVertex.rev ⁻¹' S := by
    ext v
    rw [(revIso k).symm.mem_mapVertexSet_iff S ⟨v, by simp⟩,
      Graph.Iso.symm_vertexEquiv, Equiv.symm_symm, revIso_vertexEquiv_apply]
    rfl
  simpa only [hb_eq, hS_pre] using h

/-- Symmetry transfer of all optimal-cut assumptions along `twistIso`. -/
theorem optimalCut_twist {k : ℕ} {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)}
    (hcut : IsOptimalMaximalCut b S) :
    IsOptimalMaximalCut (fun v ↦ b v.twist) (ReducedVertex.twist ⁻¹' S) := by
  have h := iso_optimalCut_transfer (twistIso k) (by simp) hcut
  have hb_eq : (fun v : ReducedVertex k ↦ b ((twistIso k).vertexEquiv ⟨v, by simp⟩).1) =
      fun v ↦ b v.twist := by funext v; simp
  have hS_pre : (twistIso k).symm.mapVertexSet S = ReducedVertex.twist ⁻¹' S := by
    ext v
    rw [(twistIso k).symm.mem_mapVertexSet_iff S ⟨v, by simp⟩,
      Graph.Iso.symm_vertexEquiv, Equiv.symm_symm, twistIso_vertexEquiv_apply]
    rfl
  simpa only [hb_eq, hS_pre] using h

end SymmetryTransfers

end Papers.arxiv_2109_02921
