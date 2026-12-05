module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07374.Translations
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Foundations.Syntax.PrefixParser
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Mathlib.Tactic.Linarith

/-!
# Decision-Problem Encodings and Well-Formedness Checkers

This module defines the formal complexity-theoretic decision problems and bit-string encodings for
Section 5.1 (`main.tex:804-832`) of Xiang Long, *MatchKAT: An Algebraic Foundation For
Match-Action* (`arXiv:2102.07374`):

* Unindexed `RawNetKATTest` / `RawDupFreeNetKAT` bridging 1:1 with the `dup`-free fragment of
  binary NetKAT `NetKAT (fun _ : Fin n => Bool)`.
* Prefix-order token encodings `encMatchKATInst` and `encDupFreeNetKATInst` (packet width in unary,
  AST tokens as `(tag : encUnary, payload : encNat)` pairs, following `Cslib.Complexity.encQBF`).
* The two decision problems `MatchKATEquivProblem` and `DupFreeNetKATEquivProblem`.
* Polynomial-time instance projections and well-formedness checkers.

## Main definitions

* `Papers.«arxiv-2102.07374».RawNetKATTest`, `Papers.«arxiv-2102.07374».RawDupFreeNetKAT`:
  unindexed syntax for binary `dup`-free NetKAT.
* `Papers.«arxiv-2102.07374».MatchKATInst`, `Papers.«arxiv-2102.07374».DupFreeNetKATInst`:
  decision-problem instances `(width, lhs, rhs)`.
* `Papers.«arxiv-2102.07374».encMatchKATInst`, `Papers.«arxiv-2102.07374».encDupFreeNetKATInst`:
  injective bit-string encodings.
* `Papers.«arxiv-2102.07374».MatchKATEquivProblem`,
  `Papers.«arxiv-2102.07374».DupFreeNetKATEquivProblem`: equivalence decision problems.

## Main results

* `Papers.«arxiv-2102.07374».computableInPolyTime_matchKAT_checkWellFormed`: polynomial-time
  well-formedness checking for MatchKAT terms.
* `Papers.«arxiv-2102.07374».computableInPolyTime_rawDupFreeNetKAT_checkWellFormed`:
  polynomial-time well-formedness checking for `dup`-free NetKAT terms.
-/

public section

namespace Papers.arxiv_2102_07374

open _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Unindexed Binary `dup`-Free NetKAT Syntax -/

/-- Unindexed binary NetKAT test syntax over fields numbered by `ℕ`. -/
inductive RawNetKATTest where
  /-- False test `0`. -/
  | zero
  /-- True test `1`. -/
  | one
  /-- Bit test `f_i = b`. -/
  | eq (i : ℕ) (b : Bool)
  /-- Disjunction `a + b`. -/
  | add (a b : RawNetKATTest)
  /-- Conjunction `a · b`. -/
  | mul (a b : RawNetKATTest)
  /-- Negation `ā`. -/
  | compl (a : RawNetKATTest)
  deriving @[expose] DecidableEq

/-- Unindexed binary `dup`-free NetKAT policy syntax over fields numbered by `ℕ`. -/
inductive RawDupFreeNetKAT where
  /-- Test policy `b`. -/
  | test (b : RawNetKATTest)
  /-- Bit assignment `f_i ← b`. -/
  | assign (i : ℕ) (b : Bool)
  /-- Union `p + q`. -/
  | add (p q : RawDupFreeNetKAT)
  /-- Sequential composition `p · q`. -/
  | mul (p q : RawDupFreeNetKAT)
  /-- Kleene star `p*`. -/
  | star (p : RawDupFreeNetKAT)
  deriving @[expose] DecidableEq

namespace RawNetKATTest

/-- Well-formedness at packet width `n`: every referenced field index satisfies `i < n`. -/
@[expose] def WellFormed (n : ℕ) : RawNetKATTest → Prop
  | .zero => True
  | .one => True
  | .eq i _ => i < n
  | .add a b => a.WellFormed n ∧ b.WellFormed n
  | .mul a b => a.WellFormed n ∧ b.WellFormed n
  | .compl a => a.WellFormed n

theorem wellFormed_zero (n : ℕ) : RawNetKATTest.zero.WellFormed n := trivial
theorem wellFormed_one (n : ℕ) : RawNetKATTest.one.WellFormed n := trivial
theorem wellFormed_eq_iff (n i : ℕ) (b : Bool) : (RawNetKATTest.eq i b).WellFormed n ↔ i < n :=
  Iff.rfl
theorem wellFormed_add_iff (n : ℕ) (a b : RawNetKATTest) :
    (a.add b).WellFormed n ↔ a.WellFormed n ∧ b.WellFormed n := Iff.rfl
theorem wellFormed_mul_iff (n : ℕ) (a b : RawNetKATTest) :
    (a.mul b).WellFormed n ↔ a.WellFormed n ∧ b.WellFormed n := Iff.rfl
theorem wellFormed_compl_iff (n : ℕ) (a : RawNetKATTest) :
    a.compl.WellFormed n ↔ a.WellFormed n := Iff.rfl

/-- Computable Boolean well-formedness checker. -/
@[expose] def checkWellFormed (n : ℕ) : RawNetKATTest → Bool
  | .zero => true
  | .one => true
  | .eq i _ => decide (i < n)
  | .add a b => a.checkWellFormed n && b.checkWellFormed n
  | .mul a b => a.checkWellFormed n && b.checkWellFormed n
  | .compl a => a.checkWellFormed n

theorem checkWellFormed_eq_true_iff (n : ℕ) (b : RawNetKATTest) :
    b.checkWellFormed n = true ↔ b.WellFormed n := by
  induction b with
  | zero => simp [checkWellFormed, WellFormed]
  | one => simp [checkWellFormed, WellFormed]
  | eq i v => simp [checkWellFormed, WellFormed]
  | add a b iha ihb => simp [checkWellFormed, WellFormed, iha, ihb]
  | mul a b iha ihb => simp [checkWellFormed, WellFormed, iha, ihb]
  | compl a iha => exact iha

/-- Convert to typed `NetKATTest (fun _ : Fin n => Bool)`. -/
@[expose] def toNetKATTest (n : ℕ) : RawNetKATTest → NetKATTest (fun _ : Fin n => Bool)
  | .zero => .zero
  | .one => .one
  | .eq i b => if h : i < n then .eq ⟨i, h⟩ b else .one
  | .add a b => .add (a.toNetKATTest n) (b.toNetKATTest n)
  | .mul a b => .mul (a.toNetKATTest n) (b.toNetKATTest n)
  | .compl a => .compl (a.toNetKATTest n)

@[simp] theorem toNetKATTest_zero (n : ℕ) : RawNetKATTest.zero.toNetKATTest n = .zero := rfl
@[simp] theorem toNetKATTest_one (n : ℕ) : RawNetKATTest.one.toNetKATTest n = .one := rfl
@[simp] theorem toNetKATTest_eq (n i : ℕ) (b : Bool) :
    (RawNetKATTest.eq i b).toNetKATTest n = if h : i < n then .eq ⟨i, h⟩ b else .one := rfl
@[simp] theorem toNetKATTest_add (n : ℕ) (a b : RawNetKATTest) :
    (a.add b).toNetKATTest n = .add (a.toNetKATTest n) (b.toNetKATTest n) := rfl
@[simp] theorem toNetKATTest_mul (n : ℕ) (a b : RawNetKATTest) :
    (a.mul b).toNetKATTest n = .mul (a.toNetKATTest n) (b.toNetKATTest n) := rfl
@[simp] theorem toNetKATTest_compl (n : ℕ) (a : RawNetKATTest) :
    a.compl.toNetKATTest n = .compl (a.toNetKATTest n) := rfl

/-- Translate a raw binary NetKAT test to a width-`n` `MatchExpr`. -/
@[expose] def toMatchExpr (n : ℕ) : RawNetKATTest → MatchExpr
  | .zero => .bot n
  | .one => .top n
  | .eq i b => .bitTest n i b
  | .add a b => .add (a.toMatchExpr n) (b.toMatchExpr n)
  | .mul a b => .inter (a.toMatchExpr n) (b.toMatchExpr n)
  | .compl a => .compl (a.toMatchExpr n)

@[simp] theorem toMatchExpr_zero (n : ℕ) : RawNetKATTest.zero.toMatchExpr n = .bot n := rfl
@[simp] theorem toMatchExpr_one (n : ℕ) : RawNetKATTest.one.toMatchExpr n = .top n := rfl
@[simp] theorem toMatchExpr_eq (n i : ℕ) (b : Bool) :
    (RawNetKATTest.eq i b).toMatchExpr n = .bitTest n i b := rfl
@[simp] theorem toMatchExpr_add (n : ℕ) (a b : RawNetKATTest) :
    (a.add b).toMatchExpr n = .add (a.toMatchExpr n) (b.toMatchExpr n) := rfl
@[simp] theorem toMatchExpr_mul (n : ℕ) (a b : RawNetKATTest) :
    (a.mul b).toMatchExpr n = .inter (a.toMatchExpr n) (b.toMatchExpr n) := rfl
@[simp] theorem toMatchExpr_compl (n : ℕ) (a : RawNetKATTest) :
    a.compl.toMatchExpr n = .compl (a.toMatchExpr n) := rfl

theorem toMatchExpr_eq_binary {n : ℕ} {b : RawNetKATTest} (hb : b.WellFormed n) :
    b.toMatchExpr n = binaryNetKATTestToMatchExpr n (b.toNetKATTest n) := by
  induction b with
  | zero => rfl
  | one => rfl
  | eq i v =>
    have hi : i < n := hb
    simp [toMatchExpr, toNetKATTest, hi]
  | add _ _ iha ihb => simp [toMatchExpr, toNetKATTest, iha hb.1, ihb hb.2]
  | mul _ _ iha ihb => simp [toMatchExpr, toNetKATTest, iha hb.1, ihb hb.2]
  | compl _ iha => simp [toMatchExpr, toNetKATTest, iha hb]

end RawNetKATTest

namespace RawDupFreeNetKAT

/-- Well-formedness at packet width `n`. -/
@[expose] def WellFormed (n : ℕ) : RawDupFreeNetKAT → Prop
  | .test b => b.WellFormed n
  | .assign i _ => i < n
  | .add p q => p.WellFormed n ∧ q.WellFormed n
  | .mul p q => p.WellFormed n ∧ q.WellFormed n
  | .star p => p.WellFormed n

/-- Computable Boolean well-formedness checker. -/
@[expose] def checkWellFormed (n : ℕ) : RawDupFreeNetKAT → Bool
  | .test b => b.checkWellFormed n
  | .assign i _ => decide (i < n)
  | .add p q => p.checkWellFormed n && q.checkWellFormed n
  | .mul p q => p.checkWellFormed n && q.checkWellFormed n
  | .star p => p.checkWellFormed n

theorem checkWellFormed_eq_true_iff (n : ℕ) (p : RawDupFreeNetKAT) :
    p.checkWellFormed n = true ↔ p.WellFormed n := by
  induction p with
  | test b => exact b.checkWellFormed_eq_true_iff n
  | assign i v => simp [checkWellFormed, WellFormed]
  | add p q ihp ihq => simp [checkWellFormed, WellFormed, ihp, ihq]
  | mul p q ihp ihq => simp [checkWellFormed, WellFormed, ihp, ihq]
  | star p ihp => exact ihp

/-- Convert to typed `dup`-free binary `NetKAT (fun _ : Fin n => Bool)`. -/
@[expose] def toNetKAT (n : ℕ) : RawDupFreeNetKAT → NetKAT (fun _ : Fin n => Bool)
  | .test b => .test (b.toNetKATTest n)
  | .assign i b => if h : i < n then .assign ⟨i, h⟩ b else .test .one
  | .add p q => .add (p.toNetKAT n) (q.toNetKAT n)
  | .mul p q => .mul (p.toNetKAT n) (q.toNetKAT n)
  | .star p => .star (p.toNetKAT n)

@[simp] theorem toNetKAT_test (n : ℕ) (b : RawNetKATTest) :
    (RawDupFreeNetKAT.test b).toNetKAT n = .test (b.toNetKATTest n) := rfl
@[simp] theorem toNetKAT_assign (n i : ℕ) (b : Bool) :
    (RawDupFreeNetKAT.assign i b).toNetKAT n =
      if h : i < n then .assign ⟨i, h⟩ b else .test .one := rfl
@[simp] theorem toNetKAT_add (n : ℕ) (p q : RawDupFreeNetKAT) :
    (p.add q).toNetKAT n = .add (p.toNetKAT n) (q.toNetKAT n) := rfl
@[simp] theorem toNetKAT_mul (n : ℕ) (p q : RawDupFreeNetKAT) :
    (p.mul q).toNetKAT n = .mul (p.toNetKAT n) (q.toNetKAT n) := rfl
@[simp] theorem toNetKAT_star (n : ℕ) (p : RawDupFreeNetKAT) :
    p.star.toNetKAT n = .star (p.toNetKAT n) := rfl

theorem toNetKAT_isDupFree (n : ℕ) (p : RawDupFreeNetKAT) : (p.toNetKAT n).IsDupFree := by
  induction p with
  | test _ => trivial
  | assign i b => dsimp only [toNetKAT]; split_ifs <;> trivial
  | add _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | mul _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | star _ ihp => exact ihp

/-- Translate a raw `dup`-free NetKAT term to a width-`n` `MatchKAT` term (`⌊·⌋`). -/
@[expose] def toMatchKAT (n : ℕ) : RawDupFreeNetKAT → MatchKAT
  | .test b => .test (b.toMatchExpr n)
  | .assign i b => .assign i b
  | .add p q => .add (p.toMatchKAT n) (q.toMatchKAT n)
  | .mul p q => .mul (p.toMatchKAT n) (q.toMatchKAT n)
  | .star p => .star (p.toMatchKAT n)

@[simp] theorem toMatchKAT_test (n : ℕ) (b : RawNetKATTest) :
    (RawDupFreeNetKAT.test b).toMatchKAT n = .test (b.toMatchExpr n) := rfl
@[simp] theorem toMatchKAT_assign (n i : ℕ) (b : Bool) :
    (RawDupFreeNetKAT.assign i b).toMatchKAT n = .assign i b := rfl
@[simp] theorem toMatchKAT_add (n : ℕ) (p q : RawDupFreeNetKAT) :
    (p.add q).toMatchKAT n = .add (p.toMatchKAT n) (q.toMatchKAT n) := rfl
@[simp] theorem toMatchKAT_mul (n : ℕ) (p q : RawDupFreeNetKAT) :
    (p.mul q).toMatchKAT n = .mul (p.toMatchKAT n) (q.toMatchKAT n) := rfl
@[simp] theorem toMatchKAT_star (n : ℕ) (p : RawDupFreeNetKAT) :
    p.star.toMatchKAT n = .star (p.toMatchKAT n) := rfl

theorem toMatchKAT_eq_binary {n : ℕ} {p : RawDupFreeNetKAT} (hp : p.WellFormed n) :
    p.toMatchKAT n = binaryNetKATToMatchKAT n (p.toNetKAT n) := by
  induction p with
  | test b => simp [toMatchKAT, toNetKAT, b.toMatchExpr_eq_binary hp]
  | assign i b =>
    have hi : i < n := hp
    simp [toMatchKAT, toNetKAT, hi]
  | add _ _ ihp ihq => simp [toMatchKAT, toNetKAT, ihp hp.1, ihq hp.2]
  | mul _ _ ihp ihq => simp [toMatchKAT, toNetKAT, ihp hp.1, ihq hp.2]
  | star _ ihp => simp [toMatchKAT, toNetKAT, ihp hp]

end RawDupFreeNetKAT

/-- Unindexed translation `⌈a⌉_{off}` from `MatchExpr` to `RawNetKATTest`. -/
@[expose] def MatchExpr.toRawNetKATTest (off : ℕ) : MatchExpr → RawNetKATTest
  | .empty => .one
  | .bit b => .eq off b
  | .any => .one
  | .bot _ => .zero
  | .concat a₁ a₂ => .mul (a₁.toRawNetKATTest off) (a₂.toRawNetKATTest (off + a₁.width))
  | .add a₁ a₂ => .add (a₁.toRawNetKATTest off) (a₂.toRawNetKATTest off)
  | .inter a₁ a₂ => .mul (a₁.toRawNetKATTest off) (a₂.toRawNetKATTest off)
  | .compl a => .compl (a.toRawNetKATTest off)

@[simp] theorem MatchExpr.toRawNetKATTest_empty (off : ℕ) :
    MatchExpr.empty.toRawNetKATTest off = .one := rfl
@[simp] theorem MatchExpr.toRawNetKATTest_bit (off : ℕ) (b : Bool) :
    (MatchExpr.bit b).toRawNetKATTest off = .eq off b := rfl
@[simp] theorem MatchExpr.toRawNetKATTest_any (off : ℕ) :
    MatchExpr.any.toRawNetKATTest off = .one := rfl
@[simp] theorem MatchExpr.toRawNetKATTest_bot (off m : ℕ) :
    (MatchExpr.bot m).toRawNetKATTest off = .zero := rfl
@[simp] theorem MatchExpr.toRawNetKATTest_concat (off : ℕ) (a₁ a₂ : MatchExpr) :
    (a₁.concat a₂).toRawNetKATTest off =
      .mul (a₁.toRawNetKATTest off) (a₂.toRawNetKATTest (off + a₁.width)) := rfl
@[simp] theorem MatchExpr.toRawNetKATTest_add (off : ℕ) (a₁ a₂ : MatchExpr) :
    (a₁.add a₂).toRawNetKATTest off =
      .add (a₁.toRawNetKATTest off) (a₂.toRawNetKATTest off) := rfl
@[simp] theorem MatchExpr.toRawNetKATTest_inter (off : ℕ) (a₁ a₂ : MatchExpr) :
    (a₁.inter a₂).toRawNetKATTest off =
      .mul (a₁.toRawNetKATTest off) (a₂.toRawNetKATTest off) := rfl
@[simp] theorem MatchExpr.toRawNetKATTest_compl (off : ℕ) (a : MatchExpr) :
    a.compl.toRawNetKATTest off = .compl (a.toRawNetKATTest off) := rfl

/-- Unindexed translation `⌈e⌉` from `MatchKAT` to `RawDupFreeNetKAT`. -/
@[expose] def MatchKAT.toRawDupFreeNetKAT : MatchKAT → RawDupFreeNetKAT
  | .test a => .test (a.toRawNetKATTest 0)
  | .assign i b => .assign i b
  | .add p q => .add p.toRawDupFreeNetKAT q.toRawDupFreeNetKAT
  | .mul p q => .mul p.toRawDupFreeNetKAT q.toRawDupFreeNetKAT
  | .star p => .star p.toRawDupFreeNetKAT

@[simp] theorem MatchKAT.toRawDupFreeNetKAT_test (a : MatchExpr) :
    (MatchKAT.test a).toRawDupFreeNetKAT = .test (a.toRawNetKATTest 0) := rfl
@[simp] theorem MatchKAT.toRawDupFreeNetKAT_assign (i : ℕ) (b : Bool) :
    (MatchKAT.assign i b).toRawDupFreeNetKAT = .assign i b := rfl
@[simp] theorem MatchKAT.toRawDupFreeNetKAT_add (p q : MatchKAT) :
    (p.add q).toRawDupFreeNetKAT = .add p.toRawDupFreeNetKAT q.toRawDupFreeNetKAT := rfl
@[simp] theorem MatchKAT.toRawDupFreeNetKAT_mul (p q : MatchKAT) :
    (p.mul q).toRawDupFreeNetKAT = .mul p.toRawDupFreeNetKAT q.toRawDupFreeNetKAT := rfl
@[simp] theorem MatchKAT.toRawDupFreeNetKAT_star (p : MatchKAT) :
    p.star.toRawDupFreeNetKAT = .star p.toRawDupFreeNetKAT := rfl

theorem MatchExpr.toRawNetKATTest_toNetKATTest (n off : ℕ) (a : MatchExpr) :
    (a.toRawNetKATTest off).toNetKATTest n = matchExprToNetKAT n off a := by
  induction a generalizing off with
  | empty => rfl
  | bit b => rfl
  | any => rfl
  | bot _ => rfl
  | concat _ _ ih₁ ih₂ => simp [toRawNetKATTest, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp [toRawNetKATTest, ih₁, ih₂]
  | inter _ _ ih₁ ih₂ => simp [toRawNetKATTest, ih₁, ih₂]
  | compl _ ih => simp [toRawNetKATTest, ih]

theorem MatchKAT.toRawDupFreeNetKAT_toNetKAT (n : ℕ) (e : MatchKAT) :
    e.toRawDupFreeNetKAT.toNetKAT n = matchKATToNetKAT n e := by
  induction e with
  | test a =>
    simp [toRawDupFreeNetKAT, a.toRawNetKATTest_toNetKATTest]
  | assign i b => rfl
  | add _ _ ihp ihq => simp [toRawDupFreeNetKAT, ihp, ihq]
  | mul _ _ ihp ihq => simp [toRawDupFreeNetKAT, ihp, ihq]
  | star _ ihp => simp [toRawDupFreeNetKAT, ihp]

theorem MatchExpr.toRawNetKATTest_wellFormed {n off : ℕ} {a : MatchExpr}
    (ha : a.WellFormed) (hoff : off + a.width ≤ n) :
    (a.toRawNetKATTest off).WellFormed n := by
  induction a generalizing off with
  | empty => trivial
  | bit b =>
    simp [toRawNetKATTest, RawNetKATTest.WellFormed]
    simp only [MatchExpr.width_bit] at hoff
    omega
  | any => trivial
  | bot _ => trivial
  | concat a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.width_concat] at hoff
    exact ⟨ih₁ ha.1 (by omega), ih₂ ha.2 (by omega)⟩
  | add a₁ a₂ ih₁ ih₂ =>
    have hweq := ha.2.2
    simp only [MatchExpr.width_add] at hoff
    exact ⟨ih₁ ha.1 hoff, ih₂ ha.2.1 (by omega)⟩
  | inter a₁ a₂ ih₁ ih₂ =>
    have hweq := ha.2.2
    simp only [MatchExpr.width_inter] at hoff
    exact ⟨ih₁ ha.1 hoff, ih₂ ha.2.1 (by omega)⟩
  | compl a ih => exact ih ha hoff

theorem MatchKAT.toRawDupFreeNetKAT_wellFormed {n : ℕ} {e : MatchKAT} (he : e.WellFormed n) :
    e.toRawDupFreeNetKAT.WellFormed n := by
  induction e with
  | test a =>
    have hw : a.width = n := he.2
    exact a.toRawNetKATTest_wellFormed he.1 (by omega)
  | assign i b => exact he
  | add _ _ ihp ihq => exact ⟨ihp he.1, ihq he.2⟩
  | mul _ _ ihp ihq => exact ⟨ihp he.1, ihq he.2⟩
  | star _ ihp => exact ihp he

/-! ### Prefix-Order Token Encodings -/

/-- Uniform syntax token `(tag, payload)` encoded with unary tag and binary payload. -/
abbrev SyntaxTok : Type := ℕ × ℕ

/-- Encoding of a single syntax token: unary tag paired with binary payload. -/
abbrev encSyntaxTok : SyntaxTok ↪ List Bool := encPair encUnary encNat

theorem length_encSyntaxTok (t : SyntaxTok) :
    (encSyntaxTok t).length = 2 * t.1 + 1 + t.2.size := by
  simp only [encSyntaxTok, length_encPair, encUnary_apply, List.length_replicate, encNat_apply,
    Nat.size_eq_bits_len]

/-- Prefix-order token list of a `MatchExpr` (tags `0..8`). -/
@[expose] def MatchExpr.tokens : MatchExpr → List SyntaxTok
  | .empty => [(0, 0)]
  | .bit false => [(1, 0)]
  | .bit true => [(2, 0)]
  | .any => [(3, 0)]
  | .bot w => [(4, w)]
  | .concat a₁ a₂ => (5, 0) :: (a₁.tokens ++ a₂.tokens)
  | .add a₁ a₂ => (6, 0) :: (a₁.tokens ++ a₂.tokens)
  | .inter a₁ a₂ => (7, 0) :: (a₁.tokens ++ a₂.tokens)
  | .compl a => (8, 0) :: a.tokens

@[simp] theorem MatchExpr.tokens_empty : MatchExpr.empty.tokens = [(0, 0)] := rfl
@[simp] theorem MatchExpr.tokens_bit_false : (MatchExpr.bit false).tokens = [(1, 0)] := rfl
@[simp] theorem MatchExpr.tokens_bit_true : (MatchExpr.bit true).tokens = [(2, 0)] := rfl
@[simp] theorem MatchExpr.tokens_any : MatchExpr.any.tokens = [(3, 0)] := rfl
@[simp] theorem MatchExpr.tokens_bot (w : ℕ) : (MatchExpr.bot w).tokens = [(4, w)] := rfl
@[simp] theorem MatchExpr.tokens_concat (a₁ a₂ : MatchExpr) :
    (a₁.concat a₂).tokens = (5, 0) :: (a₁.tokens ++ a₂.tokens) := rfl
@[simp] theorem MatchExpr.tokens_add (a₁ a₂ : MatchExpr) :
    (a₁.add a₂).tokens = (6, 0) :: (a₁.tokens ++ a₂.tokens) := rfl
@[simp] theorem MatchExpr.tokens_inter (a₁ a₂ : MatchExpr) :
    (a₁.inter a₂).tokens = (7, 0) :: (a₁.tokens ++ a₂.tokens) := rfl
@[simp] theorem MatchExpr.tokens_compl (a : MatchExpr) :
    a.compl.tokens = (8, 0) :: a.tokens := rfl

/-- Prefix-order token list of a `MatchKAT` term (tags `0..14`). -/
@[expose] def MatchKAT.tokens : MatchKAT → List SyntaxTok
  | .test a => (9, 0) :: a.tokens
  | .assign i false => [(10, i)]
  | .assign i true => [(11, i)]
  | .add p q => (12, 0) :: (p.tokens ++ q.tokens)
  | .mul p q => (13, 0) :: (p.tokens ++ q.tokens)
  | .star p => (14, 0) :: p.tokens

@[simp] theorem MatchKAT.tokens_test (a : MatchExpr) :
    (MatchKAT.test a).tokens = (9, 0) :: a.tokens := rfl
@[simp] theorem MatchKAT.tokens_assign_false (i : ℕ) :
    (MatchKAT.assign i false).tokens = [(10, i)] := rfl
@[simp] theorem MatchKAT.tokens_assign_true (i : ℕ) :
    (MatchKAT.assign i true).tokens = [(11, i)] := rfl
@[simp] theorem MatchKAT.tokens_add (p q : MatchKAT) :
    (p.add q).tokens = (12, 0) :: (p.tokens ++ q.tokens) := rfl
@[simp] theorem MatchKAT.tokens_mul (p q : MatchKAT) :
    (p.mul q).tokens = (13, 0) :: (p.tokens ++ q.tokens) := rfl
@[simp] theorem MatchKAT.tokens_star (p : MatchKAT) :
    p.star.tokens = (14, 0) :: p.tokens := rfl

/-- Prefix-order token list of a `RawNetKATTest` (tags `0..6`). -/
@[expose] def RawNetKATTest.tokens : RawNetKATTest → List SyntaxTok
  | .zero => [(0, 0)]
  | .one => [(1, 0)]
  | .eq i false => [(2, i)]
  | .eq i true => [(3, i)]
  | .add a b => (4, 0) :: (a.tokens ++ b.tokens)
  | .mul a b => (5, 0) :: (a.tokens ++ b.tokens)
  | .compl a => (6, 0) :: a.tokens

@[simp] theorem RawNetKATTest.tokens_zero : RawNetKATTest.zero.tokens = [(0, 0)] := rfl
@[simp] theorem RawNetKATTest.tokens_one : RawNetKATTest.one.tokens = [(1, 0)] := rfl
@[simp] theorem RawNetKATTest.tokens_eq_false (i : ℕ) :
    (RawNetKATTest.eq i false).tokens = [(2, i)] := rfl
@[simp] theorem RawNetKATTest.tokens_eq_true (i : ℕ) :
    (RawNetKATTest.eq i true).tokens = [(3, i)] := rfl
@[simp] theorem RawNetKATTest.tokens_add (a b : RawNetKATTest) :
    (a.add b).tokens = (4, 0) :: (a.tokens ++ b.tokens) := rfl
@[simp] theorem RawNetKATTest.tokens_mul (a b : RawNetKATTest) :
    (a.mul b).tokens = (5, 0) :: (a.tokens ++ b.tokens) := rfl
@[simp] theorem RawNetKATTest.tokens_compl (a : RawNetKATTest) :
    a.compl.tokens = (6, 0) :: a.tokens := rfl

/-- Prefix-order token list of a `RawDupFreeNetKAT` term (tags `0..12`). -/
@[expose] def RawDupFreeNetKAT.tokens : RawDupFreeNetKAT → List SyntaxTok
  | .test b => (7, 0) :: b.tokens
  | .assign i false => [(8, i)]
  | .assign i true => [(9, i)]
  | .add p q => (10, 0) :: (p.tokens ++ q.tokens)
  | .mul p q => (11, 0) :: (p.tokens ++ q.tokens)
  | .star p => (12, 0) :: p.tokens

@[simp] theorem RawDupFreeNetKAT.tokens_test (b : RawNetKATTest) :
    (RawDupFreeNetKAT.test b).tokens = (7, 0) :: b.tokens := rfl
@[simp] theorem RawDupFreeNetKAT.tokens_assign_false (i : ℕ) :
    (RawDupFreeNetKAT.assign i false).tokens = [(8, i)] := rfl
@[simp] theorem RawDupFreeNetKAT.tokens_assign_true (i : ℕ) :
    (RawDupFreeNetKAT.assign i true).tokens = [(9, i)] := rfl
@[simp] theorem RawDupFreeNetKAT.tokens_add (p q : RawDupFreeNetKAT) :
    (p.add q).tokens = (10, 0) :: (p.tokens ++ q.tokens) := rfl
@[simp] theorem RawDupFreeNetKAT.tokens_mul (p q : RawDupFreeNetKAT) :
    (p.mul q).tokens = (11, 0) :: (p.tokens ++ q.tokens) := rfl
@[simp] theorem RawDupFreeNetKAT.tokens_star (p : RawDupFreeNetKAT) :
    p.star.tokens = (12, 0) :: p.tokens := rfl

private def readMatchExprTok : SyntaxTok → Option (Cslib.PrefixParser.Step MatchExpr)
  | (0, 0) => some (.atom .empty)
  | (1, 0) => some (.atom (.bit false))
  | (2, 0) => some (.atom (.bit true))
  | (3, 0) => some (.atom .any)
  | (4, w) => some (.atom (.bot w))
  | (5, 0) => some (.binary .concat)
  | (6, 0) => some (.binary .add)
  | (7, 0) => some (.binary .inter)
  | (8, 0) => some (.unary .compl)
  | _ => none

private theorem parseFuel_matchExpr_tokens (a : MatchExpr) (rest : List SyntaxTok) (fuel : ℕ)
    (hf : a.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readMatchExprTok fuel (a.tokens ++ rest) = some (a, rest) := by
  induction a generalizing fuel rest with
  | empty | any | bot _ =>
    cases fuel <;> simp_all [MatchExpr.tokens, Cslib.PrefixParser.parseFuel, readMatchExprTok]
  | bit b =>
    cases b <;> cases fuel <;>
      simp_all [MatchExpr.tokens, Cslib.PrefixParser.parseFuel, readMatchExprTok]
  | compl a ih =>
    cases fuel with
    | zero => simp [MatchExpr.tokens] at hf
    | succ fuel =>
      simp only [MatchExpr.tokens, List.length_cons] at hf
      simp only [MatchExpr.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readMatchExprTok]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]; rfl
  | concat a₁ a₂ ih₁ ih₂ | add a₁ a₂ ih₁ ih₂ | inter a₁ a₂ ih₁ ih₂ =>
    cases fuel with
    | zero => simp [MatchExpr.tokens] at hf
    | succ fuel =>
      simp only [MatchExpr.tokens, List.length_cons, List.length_append] at hf
      simp only [MatchExpr.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readMatchExprTok]
      rw [ih₁ (a₂.tokens ++ rest) fuel ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ih₂ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]; rfl

theorem MatchExpr.tokens_append_inj {a b : MatchExpr} {r r' : List SyntaxTok}
    (h : a.tokens ++ r = b.tokens ++ r') : a = b ∧ r = r' :=
  Cslib.PrefixParser.append_injective parseFuel_matchExpr_tokens h

private def readMatchKATTok : SyntaxTok → Option (Cslib.PrefixParser.Step (Sum MatchExpr MatchKAT))
  | (0, 0) => some (.atom (.inl .empty))
  | (1, 0) => some (.atom (.inl (.bit false)))
  | (2, 0) => some (.atom (.inl (.bit true)))
  | (3, 0) => some (.atom (.inl .any))
  | (4, w) => some (.atom (.inl (.bot w)))
  | (5, 0) => some (.binary fun x y => match x, y with
      | .inl a, .inl b => .inl (.concat a b) | _, _ => .inl .empty)
  | (6, 0) => some (.binary fun x y => match x, y with
      | .inl a, .inl b => .inl (.add a b) | _, _ => .inl .empty)
  | (7, 0) => some (.binary fun x y => match x, y with
      | .inl a, .inl b => .inl (.inter a b) | _, _ => .inl .empty)
  | (8, 0) => some (.unary fun x => match x with | .inl a => .inl (.compl a) | _ => .inl .empty)
  | (9, 0) => some (.unary fun x => match x with | .inl a => .inr (.test a) | _ => .inl .empty)
  | (10, i) => some (.atom (.inr (.assign i false)))
  | (11, i) => some (.atom (.inr (.assign i true)))
  | (12, 0) => some (.binary fun x y => match x, y with
      | .inr p, .inr q => .inr (.add p q) | _, _ => .inl .empty)
  | (13, 0) => some (.binary fun x y => match x, y with
      | .inr p, .inr q => .inr (.mul p q) | _, _ => .inl .empty)
  | (14, 0) => some (.unary fun x => match x with | .inr p => .inr (.star p) | _ => .inl .empty)
  | _ => none

private theorem parseFuel_matchExpr_sum (a : MatchExpr) (rest : List SyntaxTok) (fuel : ℕ)
    (hf : a.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readMatchKATTok fuel (a.tokens ++ rest) =
      some (.inl a, rest) := by
  induction a generalizing fuel rest with
  | empty | any | bot _ =>
    cases fuel <;> simp_all [MatchExpr.tokens, Cslib.PrefixParser.parseFuel, readMatchKATTok]
  | bit b =>
    cases b <;> cases fuel <;>
      simp_all [MatchExpr.tokens, Cslib.PrefixParser.parseFuel, readMatchKATTok]
  | compl a ih =>
    cases fuel with
    | zero => simp [MatchExpr.tokens] at hf
    | succ fuel =>
      simp only [MatchExpr.tokens, List.length_cons] at hf
      simp only [MatchExpr.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readMatchKATTok]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]; rfl
  | concat a₁ a₂ ih₁ ih₂ | add a₁ a₂ ih₁ ih₂ | inter a₁ a₂ ih₁ ih₂ =>
    cases fuel with
    | zero => simp [MatchExpr.tokens] at hf
    | succ fuel =>
      simp only [MatchExpr.tokens, List.length_cons, List.length_append] at hf
      simp only [MatchExpr.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readMatchKATTok]
      rw [ih₁ (a₂.tokens ++ rest) fuel ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ih₂ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]; rfl

private theorem parseFuel_matchKAT_tokens (e : MatchKAT) (rest : List SyntaxTok) (fuel : ℕ)
    (hf : e.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readMatchKATTok fuel (e.tokens ++ rest) =
      some (.inr e, rest) := by
  induction e generalizing fuel rest with
  | test a =>
    cases fuel with
    | zero => simp [MatchKAT.tokens] at hf
    | succ fuel =>
      simp only [MatchKAT.tokens, List.length_cons] at hf
      simp only [MatchKAT.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readMatchKATTok]
      rw [parseFuel_matchExpr_sum a rest fuel (Nat.le_of_succ_le_succ hf)]; rfl
  | assign i b =>
    cases b <;> cases fuel <;>
      simp_all [MatchKAT.tokens, Cslib.PrefixParser.parseFuel, readMatchKATTok]
  | add p q ihp ihq | mul p q ihp ihq =>
    cases fuel with
    | zero => simp [MatchKAT.tokens] at hf
    | succ fuel =>
      simp only [MatchKAT.tokens, List.length_cons, List.length_append] at hf
      simp only [MatchKAT.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readMatchKATTok]
      rw [ihp (q.tokens ++ rest) fuel ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ihq rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]; rfl
  | star p ihp =>
    cases fuel with
    | zero => simp [MatchKAT.tokens] at hf
    | succ fuel =>
      simp only [MatchKAT.tokens, List.length_cons] at hf
      simp only [MatchKAT.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readMatchKATTok]
      rw [ihp rest fuel (Nat.le_of_succ_le_succ hf)]; rfl

theorem MatchKAT.tokens_injective : Function.Injective MatchKAT.tokens := by
  intro p q h
  let fuel := p.tokens.length + q.tokens.length
  have hp := parseFuel_matchKAT_tokens p [] fuel (Nat.le_add_right _ _)
  have hq := parseFuel_matchKAT_tokens q [] fuel (Nat.le_add_left _ _)
  simp only [List.append_nil] at hp hq
  rw [h] at hp
  have heq := Option.some.inj (hp.symm.trans hq)
  exact Sum.inr.inj (congrArg Prod.fst heq)

private def readRawNetKATTok :
    SyntaxTok → Option (Cslib.PrefixParser.Step (Sum RawNetKATTest RawDupFreeNetKAT))
  | (0, 0) => some (.atom (.inl .zero))
  | (1, 0) => some (.atom (.inl .one))
  | (2, i) => some (.atom (.inl (.eq i false)))
  | (3, i) => some (.atom (.inl (.eq i true)))
  | (4, 0) => some (.binary fun x y => match x, y with
      | .inl a, .inl b => .inl (.add a b) | _, _ => .inl .zero)
  | (5, 0) => some (.binary fun x y => match x, y with
      | .inl a, .inl b => .inl (.mul a b) | _, _ => .inl .zero)
  | (6, 0) => some (.unary fun x => match x with | .inl a => .inl (.compl a) | _ => .inl .zero)
  | (7, 0) => some (.unary fun x => match x with | .inl a => .inr (.test a) | _ => .inl .zero)
  | (8, i) => some (.atom (.inr (.assign i false)))
  | (9, i) => some (.atom (.inr (.assign i true)))
  | (10, 0) => some (.binary fun x y => match x, y with
      | .inr p, .inr q => .inr (.add p q) | _, _ => .inl .zero)
  | (11, 0) => some (.binary fun x y => match x, y with
      | .inr p, .inr q => .inr (.mul p q) | _, _ => .inl .zero)
  | (12, 0) => some (.unary fun x => match x with | .inr p => .inr (.star p) | _ => .inl .zero)
  | _ => none

private theorem parseFuel_rawNetKATTest_sum (a : RawNetKATTest) (rest : List SyntaxTok) (fuel : ℕ)
    (hf : a.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readRawNetKATTok fuel (a.tokens ++ rest) =
      some (.inl a, rest) := by
  induction a generalizing fuel rest with
  | zero | one =>
    cases fuel <;> simp_all [RawNetKATTest.tokens, Cslib.PrefixParser.parseFuel, readRawNetKATTok]
  | eq i b =>
    cases b <;> cases fuel <;>
      simp_all [RawNetKATTest.tokens, Cslib.PrefixParser.parseFuel, readRawNetKATTok]
  | compl a ih =>
    cases fuel with
    | zero => simp [RawNetKATTest.tokens] at hf
    | succ fuel =>
      simp only [RawNetKATTest.tokens, List.length_cons] at hf
      simp only [RawNetKATTest.tokens, List.cons_append, Cslib.PrefixParser.parseFuel,
        readRawNetKATTok]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]; rfl
  | add a b iha ihb | mul a b iha ihb =>
    cases fuel with
    | zero => simp [RawNetKATTest.tokens] at hf
    | succ fuel =>
      simp only [RawNetKATTest.tokens, List.length_cons, List.length_append] at hf
      simp only [RawNetKATTest.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readRawNetKATTok]
      rw [iha (b.tokens ++ rest) fuel ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ihb rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]; rfl

private theorem parseFuel_rawDupFreeNetKAT_tokens (p : RawDupFreeNetKAT) (rest : List SyntaxTok)
    (fuel : ℕ) (hf : p.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readRawNetKATTok fuel (p.tokens ++ rest) =
      some (.inr p, rest) := by
  induction p generalizing fuel rest with
  | test b =>
    cases fuel with
    | zero => simp [RawDupFreeNetKAT.tokens] at hf
    | succ fuel =>
      simp only [RawDupFreeNetKAT.tokens, List.length_cons] at hf
      simp only [RawDupFreeNetKAT.tokens, List.cons_append, Cslib.PrefixParser.parseFuel,
        readRawNetKATTok]
      rw [parseFuel_rawNetKATTest_sum b rest fuel (Nat.le_of_succ_le_succ hf)]; rfl
  | assign i b =>
    cases b <;> cases fuel <;>
      simp_all [RawDupFreeNetKAT.tokens, Cslib.PrefixParser.parseFuel, readRawNetKATTok]
  | add p q ihp ihq | mul p q ihp ihq =>
    cases fuel with
    | zero => simp [RawDupFreeNetKAT.tokens] at hf
    | succ fuel =>
      simp only [RawDupFreeNetKAT.tokens, List.length_cons, List.length_append] at hf
      simp only [RawDupFreeNetKAT.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readRawNetKATTok]
      rw [ihp (q.tokens ++ rest) fuel ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ihq rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]; rfl
  | star p ihp =>
    cases fuel with
    | zero => simp [RawDupFreeNetKAT.tokens] at hf
    | succ fuel =>
      simp only [RawDupFreeNetKAT.tokens, List.length_cons] at hf
      simp only [RawDupFreeNetKAT.tokens, List.cons_append, Cslib.PrefixParser.parseFuel,
        readRawNetKATTok]
      rw [ihp rest fuel (Nat.le_of_succ_le_succ hf)]; rfl

theorem RawDupFreeNetKAT.tokens_injective : Function.Injective RawDupFreeNetKAT.tokens := by
  intro p q h
  let fuel := p.tokens.length + q.tokens.length
  have hp := parseFuel_rawDupFreeNetKAT_tokens p [] fuel (Nat.le_add_right _ _)
  have hq := parseFuel_rawDupFreeNetKAT_tokens q [] fuel (Nat.le_add_left _ _)
  simp only [List.append_nil] at hp hq
  rw [h] at hp
  have heq := Option.some.inj (hp.symm.trans hq)
  exact Sum.inr.inj (congrArg Prod.fst heq)

/-- Prefix-order bit-string encoding of a `MatchKAT` term. -/
@[expose] def encMatchKAT : MatchKAT ↪ List Bool :=
  ⟨fun e => encList encSyntaxTok e.tokens,
    fun _ _ h => MatchKAT.tokens_injective ((encList encSyntaxTok).injective h)⟩

/-- Prefix-order bit-string encoding of a `RawDupFreeNetKAT` term. -/
@[expose] def encRawDupFreeNetKAT : RawDupFreeNetKAT ↪ List Bool :=
  ⟨fun p => encList encSyntaxTok p.tokens,
    fun _ _ h => RawDupFreeNetKAT.tokens_injective ((encList encSyntaxTok).injective h)⟩

theorem encMatchKAT_apply (e : MatchKAT) : encMatchKAT e = encList encSyntaxTok e.tokens := rfl

theorem encRawDupFreeNetKAT_apply (p : RawDupFreeNetKAT) :
    encRawDupFreeNetKAT p = encList encSyntaxTok p.tokens := rfl

/-! ### Decision Problems and Instance Encodings -/

/-- Decision-problem instance for MatchKAT equivalence: packet width and terms `lhs, rhs`. -/
@[ext] structure MatchKATInst where
  /-- Packet header width `n` (encoded in unary). -/
  width : ℕ
  /-- Left-hand side MatchKAT term. -/
  lhs : MatchKAT
  /-- Right-hand side MatchKAT term. -/
  rhs : MatchKAT
  deriving @[expose] DecidableEq

/-- Decision-problem instance for `dup`-free binary NetKAT equivalence. -/
@[ext] structure DupFreeNetKATInst where
  /-- Number of binary fields `n` (encoded in unary). -/
  width : ℕ
  /-- Left-hand side `dup`-free NetKAT term. -/
  lhs : RawDupFreeNetKAT
  /-- Right-hand side `dup`-free NetKAT term. -/
  rhs : RawDupFreeNetKAT
  deriving @[expose] DecidableEq

/-- Bit-string encoding of `MatchKATInst`: unary packet width paired with prefix-encoded terms. -/
@[expose] def encMatchKATInst : MatchKATInst ↪ List Bool :=
  ⟨fun x => encPair encUnary (encPair encMatchKAT encMatchKAT) (x.width, x.lhs, x.rhs),
    fun a b h => by
      have hp := (encPair encUnary (encPair encMatchKAT encMatchKAT)).injective h
      rcases a with ⟨wa, la, ra⟩
      rcases b with ⟨wb, lb, rb⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      rfl⟩

/-- Bit-string encoding of `DupFreeNetKATInst`: unary field count paired with prefix-encoded
`dup`-free NetKAT terms. -/
@[expose] def encDupFreeNetKATInst : DupFreeNetKATInst ↪ List Bool :=
  ⟨fun x => encPair encUnary (encPair encRawDupFreeNetKAT encRawDupFreeNetKAT)
      (x.width, x.lhs, x.rhs),
    fun a b h => by
      have hp :=
        (encPair encUnary (encPair encRawDupFreeNetKAT encRawDupFreeNetKAT)).injective h
      rcases a with ⟨wa, la, ra⟩
      rcases b with ⟨wb, lb, rb⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      rfl⟩

theorem encMatchKATInst_apply (x : MatchKATInst) :
    encMatchKATInst x =
      encPair encUnary (encPair encMatchKAT encMatchKAT) (x.width, x.lhs, x.rhs) := rfl

theorem encDupFreeNetKATInst_apply (x : DupFreeNetKATInst) :
    encDupFreeNetKATInst x =
      encPair encUnary (encPair encRawDupFreeNetKAT encRawDupFreeNetKAT)
        (x.width, x.lhs, x.rhs) := rfl

/-- The MatchKAT equivalence decision problem (Theorem 14, `main.tex:808-811`): well-formed pairs
`(width, lhs, rhs)` with `lhs ≡ rhs` in `MatchKATEquiv`. -/
@[expose] def MatchKATEquivProblem : Set MatchKATInst :=
  { x | x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width ∧ MatchKATEquiv x.width x.lhs x.rhs }

theorem mem_matchKATEquivProblem_iff {x : MatchKATInst} :
    x ∈ MatchKATEquivProblem ↔
      x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width ∧ MatchKATEquiv x.width x.lhs x.rhs :=
  Iff.rfl

/-- The `dup`-free binary NetKAT equivalence decision problem (Corollary 15, `main.tex:827-829`):
well-formed pairs `(width, lhs, rhs)` with `lhs ≡ rhs` in `NetKATEquiv`. -/
@[expose] def DupFreeNetKATEquivProblem : Set DupFreeNetKATInst :=
  { x | x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width ∧
      NetKATEquiv (x.lhs.toNetKAT x.width) (x.rhs.toNetKAT x.width) }

theorem mem_dupFreeNetKATEquivProblem_iff {x : DupFreeNetKATInst} :
    x ∈ DupFreeNetKATEquivProblem ↔
      x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width ∧
      NetKATEquiv (x.lhs.toNetKAT x.width) (x.rhs.toNetKAT x.width) := Iff.rfl

/-! ### Polynomial-Time Projections -/

theorem computableInPolyTime_matchKAT_tokens :
    ComputableInPolyTime MatchKAT.tokens encMatchKAT (encList encSyntaxTok) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_rawDupFreeNetKAT_tokens :
    ComputableInPolyTime RawDupFreeNetKAT.tokens encRawDupFreeNetKAT (encList encSyntaxTok) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_matchKATInst_tuple :
    ComputableInPolyTime (fun x : MatchKATInst => (x.width, x.lhs, x.rhs))
      encMatchKATInst (encPair encUnary (encPair encMatchKAT encMatchKAT)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_matchKATInst_width :
    ComputableInPolyTime (fun x : MatchKATInst => x.width) encMatchKATInst encUnary :=
  (ComputableInPolyTime.fst encUnary (encPair encMatchKAT encMatchKAT)).comp
    computableInPolyTime_matchKATInst_tuple

theorem computableInPolyTime_matchKATInst_lhs :
    ComputableInPolyTime (fun x : MatchKATInst => x.lhs) encMatchKATInst encMatchKAT :=
  (ComputableInPolyTime.fst encMatchKAT encMatchKAT).comp
    ((ComputableInPolyTime.snd encUnary (encPair encMatchKAT encMatchKAT)).comp
      computableInPolyTime_matchKATInst_tuple)

theorem computableInPolyTime_matchKATInst_rhs :
    ComputableInPolyTime (fun x : MatchKATInst => x.rhs) encMatchKATInst encMatchKAT :=
  (ComputableInPolyTime.snd encMatchKAT encMatchKAT).comp
    ((ComputableInPolyTime.snd encUnary (encPair encMatchKAT encMatchKAT)).comp
      computableInPolyTime_matchKATInst_tuple)

private theorem computableInPolyTime_dupFreeNetKATInst_tuple :
    ComputableInPolyTime (fun x : DupFreeNetKATInst => (x.width, x.lhs, x.rhs))
      encDupFreeNetKATInst (encPair encUnary (encPair encRawDupFreeNetKAT encRawDupFreeNetKAT)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_dupFreeNetKATInst_width :
    ComputableInPolyTime (fun x : DupFreeNetKATInst => x.width) encDupFreeNetKATInst encUnary :=
  (ComputableInPolyTime.fst encUnary (encPair encRawDupFreeNetKAT encRawDupFreeNetKAT)).comp
    computableInPolyTime_dupFreeNetKATInst_tuple

theorem computableInPolyTime_dupFreeNetKATInst_lhs :
    ComputableInPolyTime (fun x : DupFreeNetKATInst => x.lhs)
      encDupFreeNetKATInst encRawDupFreeNetKAT :=
  (ComputableInPolyTime.fst encRawDupFreeNetKAT encRawDupFreeNetKAT).comp
    ((ComputableInPolyTime.snd encUnary (encPair encRawDupFreeNetKAT encRawDupFreeNetKAT)).comp
      computableInPolyTime_dupFreeNetKATInst_tuple)

theorem computableInPolyTime_dupFreeNetKATInst_rhs :
    ComputableInPolyTime (fun x : DupFreeNetKATInst => x.rhs)
      encDupFreeNetKATInst encRawDupFreeNetKAT :=
  (ComputableInPolyTime.snd encRawDupFreeNetKAT encRawDupFreeNetKAT).comp
    ((ComputableInPolyTime.snd encUnary (encPair encRawDupFreeNetKAT encRawDupFreeNetKAT)).comp
      computableInPolyTime_dupFreeNetKATInst_tuple)

/-! ### Polynomial-Time Well-Formedness Checking -/

private theorem rawNetKATTest_checkWellFormed_eq_all (n : ℕ) (b : RawNetKATTest) :
    b.checkWellFormed n =
      b.tokens.all fun t =>
        if t.1 == 2 || t.1 == 3 || t.1 == 8 || t.1 == 9 then decide (t.2 < n) else true := by
  induction b with
  | zero => simp [RawNetKATTest.checkWellFormed, RawNetKATTest.tokens]
  | one => simp [RawNetKATTest.checkWellFormed, RawNetKATTest.tokens]
  | eq i v => cases v <;> simp [RawNetKATTest.checkWellFormed, RawNetKATTest.tokens]
  | add _ _ iha ihb =>
    simp [RawNetKATTest.checkWellFormed, RawNetKATTest.tokens, iha, ihb]
  | mul _ _ iha ihb =>
    simp [RawNetKATTest.checkWellFormed, RawNetKATTest.tokens, iha, ihb]
  | compl _ iha =>
    simp [RawNetKATTest.checkWellFormed, RawNetKATTest.tokens, iha]

private theorem rawDupFreeNetKAT_checkWellFormed_eq_all (n : ℕ) (p : RawDupFreeNetKAT) :
    p.checkWellFormed n =
      p.tokens.all fun t =>
        if t.1 == 2 || t.1 == 3 || t.1 == 8 || t.1 == 9 then decide (t.2 < n) else true := by
  induction p with
  | test b =>
    simp [RawDupFreeNetKAT.checkWellFormed, RawDupFreeNetKAT.tokens,
      rawNetKATTest_checkWellFormed_eq_all]
  | assign i v => cases v <;> simp [RawDupFreeNetKAT.checkWellFormed, RawDupFreeNetKAT.tokens]
  | add _ _ ihp ihq =>
    simp [RawDupFreeNetKAT.checkWellFormed, RawDupFreeNetKAT.tokens, ihp, ihq]
  | mul _ _ ihp ihq =>
    simp [RawDupFreeNetKAT.checkWellFormed, RawDupFreeNetKAT.tokens, ihp, ihq]
  | star _ ihp =>
    simp [RawDupFreeNetKAT.checkWellFormed, RawDupFreeNetKAT.tokens, ihp]

/-- Checking well-formedness of a `RawDupFreeNetKAT` term at unary width `n` is in polynomial
time. -/
theorem computableInPolyTime_rawDupFreeNetKAT_checkWellFormed :
    ComputableInPolyTime (fun p : ℕ × RawDupFreeNetKAT => p.2.checkWellFormed p.1)
      (encPair encUnary encRawDupFreeNetKAT) encBool := by
  have htoks : ComputableInPolyTime (fun p : ℕ × RawDupFreeNetKAT => p.2.tokens)
      (encPair encUnary encRawDupFreeNetKAT) (encList encSyntaxTok) :=
    computableInPolyTime_rawDupFreeNetKAT_tokens.comp (ComputableInPolyTime.snd _ _)
  have hnb : ComputableInPolyTime (fun p : ℕ × RawDupFreeNetKAT => p.1)
      (encPair encUnary encRawDupFreeNetKAT) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)
  have hpred : ComputableInPolyTime
      (fun q : ℕ × SyntaxTok =>
        if q.2.1 == 2 || q.2.1 == 3 || q.2.1 == 8 || q.2.1 == 9 then decide (q.2.2 < q.1)
        else true)
      (encPair encNat encSyntaxTok) encBool := by
    have htag : ComputableInPolyTime (fun q : ℕ × SyntaxTok => q.2.1)
        (encPair encNat encSyntaxTok) encUnary :=
      (ComputableInPolyTime.fst encUnary encNat).comp (ComputableInPolyTime.snd _ _)
    have hpay : ComputableInPolyTime (fun q : ℕ × SyntaxTok => q.2.2)
        (encPair encNat encSyntaxTok) encNat :=
      (ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.snd _ _)
    have hn : ComputableInPolyTime (fun q : ℕ × SyntaxTok => q.1)
        (encPair encNat encSyntaxTok) encNat := ComputableInPolyTime.fst _ _
    let teq (k : ℕ) := ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
    have hcond := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' (teq 2) (teq 3)) (teq 8))
      (teq 9)
    exact ComputableInPolyTime.ite hcond (ComputableInPolyTime.binary_lt' hpay hn)
      (ComputableInPolyTime.const true)
  have hall := ComputableInPolyTime.allWithEncoding hpred hnb htoks
  refine hall.of_enc_eq fun p => ?_
  rw [rawDupFreeNetKAT_checkWellFormed_eq_all]

/-! #### Bottom-Up Stack Checker for `MatchKAT.checkWellFormed` -/

private def mkWFStep (n : ℕ) (stk : List (Bool × ℕ)) (tok : SyntaxTok) : List (Bool × ℕ) :=
  let tag := tok.1
  let pay := tok.2
  if tag == 0 then (true, 0) :: stk
  else if tag == 1 || tag == 2 || tag == 3 then (true, 1) :: stk
  else if tag == 4 then (true, pay) :: stk
  else if tag == 5 then
    let a := stk.headD (false, 0)
    let b := stk.tail.headD (false, 0)
    (a.1 && b.1, a.2 + b.2) :: stk.tail.tail
  else if tag == 6 || tag == 7 then
    let a := stk.headD (false, 0)
    let b := stk.tail.headD (false, 0)
    (a.1 && b.1 && decide (a.2 = b.2), a.2) :: stk.tail.tail
  else if tag == 8 then
    let a := stk.headD (false, 0)
    (a.1, a.2) :: stk.tail
  else if tag == 9 then
    let a := stk.headD (false, 0)
    (a.1 && decide (a.2 = n), 0) :: stk.tail
  else if tag == 10 || tag == 11 then
    (decide (pay < n), 0) :: stk
  else if tag == 12 || tag == 13 then
    let a := stk.headD (false, 0)
    let b := stk.tail.headD (false, 0)
    (a.1 && b.1, 0) :: stk.tail.tail
  else if tag == 14 then
    let a := stk.headD (false, 0)
    (a.1, 0) :: stk.tail
  else stk

private theorem foldl_mkWFStep_matchExpr (n : ℕ) (a : MatchExpr) (stk : List (Bool × ℕ)) :
    a.tokens.reverse.foldl (mkWFStep n) stk = (a.checkWellFormed, a.width) :: stk := by
  induction a generalizing stk with
  | empty => rfl
  | bit b => cases b <;> rfl
  | any => rfl
  | bot w => rfl
  | concat a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂, ih₁, mkWFStep, MatchExpr.checkWellFormed_concat,
      MatchExpr.width_concat]
    rfl
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂, ih₁, mkWFStep, MatchExpr.checkWellFormed_add,
      MatchExpr.width_add]
    rfl
  | inter a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂, ih₁, mkWFStep, MatchExpr.checkWellFormed_inter,
      MatchExpr.width_inter]
    rfl
  | compl a ih =>
    simp only [MatchExpr.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, mkWFStep, MatchExpr.checkWellFormed_compl, MatchExpr.width_compl]
    rfl

private theorem foldl_mkWFStep_matchKAT (n : ℕ) (e : MatchKAT) (stk : List (Bool × ℕ)) :
    e.tokens.reverse.foldl (mkWFStep n) stk = (e.checkWellFormed n, 0) :: stk := by
  induction e generalizing stk with
  | test a =>
    simp only [MatchKAT.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, foldl_mkWFStep_matchExpr, mkWFStep, MatchKAT.checkWellFormed_test]
    rfl
  | assign i b => cases b <;> rfl
  | add p q ihp ihq =>
    simp only [MatchKAT.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihq, ihp, mkWFStep, MatchKAT.checkWellFormed_add]
    rfl
  | mul p q ihp ihq =>
    simp only [MatchKAT.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihq, ihp, mkWFStep, MatchKAT.checkWellFormed_mul]
    rfl
  | star p ihp =>
    simp only [MatchKAT.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ihp, mkWFStep, MatchKAT.checkWellFormed_star]
    rfl

private theorem computableInPolyTime_mkWFStep :
    ComputableInPolyTime (fun q : (ℕ × List (Bool × ℕ)) × SyntaxTok => mkWFStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList (encPair encBool encNat))) encSyntaxTok)
      (encList (encPair encBool encNat)) := by
  let encE := encPair encBool encNat
  let encS := encList encE
  let encIn := encPair (encPair encNat encS) encSyntaxTok
  let Q := (ℕ × List (Bool × ℕ)) × SyntaxTok
  have h1 : ComputableInPolyTime (fun q : Q => q.1) encIn (encPair encNat encS) :=
    ComputableInPolyTime.fst (encPair encNat encS) encSyntaxTok
  have h2 : ComputableInPolyTime (fun q : Q => q.2) encIn encSyntaxTok :=
    ComputableInPolyTime.snd (encPair encNat encS) encSyntaxTok
  have hn : ComputableInPolyTime (fun q : Q => q.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encS).comp h1
  have hstk : ComputableInPolyTime (fun q : Q => q.1.2) encIn encS :=
    (ComputableInPolyTime.snd encNat encS).comp h1
  have htag : ComputableInPolyTime (fun q : Q => q.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp h2
  have hpay : ComputableInPolyTime (fun q : Q => q.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp h2
  have htail : ComputableInPolyTime (fun q : Q => q.1.2.tail) encIn encS :=
    (ComputableInPolyTime.tail (encA := encE) (encL := encS)).comp hstk
  have htt : ComputableInPolyTime (fun q : Q => q.1.2.tail.tail) encIn encS :=
    (ComputableInPolyTime.tail (encA := encE) (encL := encS)).comp htail
  have ha : ComputableInPolyTime (fun q : Q => q.1.2.headD (false, 0)) encIn encE :=
    (ComputableInPolyTime.headD (encA := encE) (encL := encS) (false, 0)).comp hstk
  have hb : ComputableInPolyTime (fun q : Q => q.1.2.tail.headD (false, 0)) encIn encE :=
    (ComputableInPolyTime.headD (encA := encE) (encL := encS) (false, 0)).comp htail
  have ha1 : ComputableInPolyTime (fun q : Q => (q.1.2.headD (false, 0)).1) encIn encBool :=
    (ComputableInPolyTime.fst encBool encNat).comp ha
  have ha2 : ComputableInPolyTime (fun q : Q => (q.1.2.headD (false, 0)).2) encIn encNat :=
    (ComputableInPolyTime.snd encBool encNat).comp ha
  have hb1 : ComputableInPolyTime (fun q : Q => (q.1.2.tail.headD (false, 0)).1) encIn encBool :=
    (ComputableInPolyTime.fst encBool encNat).comp hb
  have hb2 : ComputableInPolyTime (fun q : Q => (q.1.2.tail.headD (false, 0)).2) encIn encNat :=
    (ComputableInPolyTime.snd encBool encNat).comp hb
  have teq : ∀ k : ℕ, ComputableInPolyTime (fun q : Q => q.2.1 == k) encIn encBool :=
    fun k => ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
  have mkCons : ∀ {f : Q → Bool × ℕ} {g : Q → List (Bool × ℕ)},
      ComputableInPolyTime f encIn encE → ComputableInPolyTime g encIn encS →
      ComputableInPolyTime (fun q : Q => f q :: g q) encIn encS :=
    fun hf hg => (ComputableInPolyTime.cons encE).comp (hf.prod hg)
  have h14 := ComputableInPolyTime.ite (teq 14)
    (mkCons (ha1.prod (ComputableInPolyTime.const 0)) htail) hstk
  have h12 := ComputableInPolyTime.ite (ComputableInPolyTime.bool_or' (teq 12) (teq 13))
    (mkCons ((ComputableInPolyTime.bool_and' ha1 hb1).prod (ComputableInPolyTime.const 0)) htt) h14
  have h10 := ComputableInPolyTime.ite (ComputableInPolyTime.bool_or' (teq 10) (teq 11))
    (mkCons ((ComputableInPolyTime.binary_lt' hpay hn).prod (ComputableInPolyTime.const 0)) hstk)
    h12
  have h9 := ComputableInPolyTime.ite (teq 9)
    (mkCons ((ComputableInPolyTime.bool_and' ha1 (ha2.decide_eq' hn)).prod
      (ComputableInPolyTime.const 0)) htail) h10
  have h8 := ComputableInPolyTime.ite (teq 8) (mkCons (ha1.prod ha2) htail) h9
  have h6 := ComputableInPolyTime.ite (ComputableInPolyTime.bool_or' (teq 6) (teq 7))
    (mkCons ((ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' ha1 hb1)
      (ha2.decide_eq' hb2)).prod ha2) htt) h8
  have h5 := ComputableInPolyTime.ite (teq 5)
    (mkCons ((ComputableInPolyTime.bool_and' ha1 hb1).prod
      (ComputableInPolyTime.binary_add' ha2 hb2)) htt) h6
  have h4 := ComputableInPolyTime.ite (teq 4)
    (mkCons ((ComputableInPolyTime.const true).prod hpay) hstk) h5
  have h13 := ComputableInPolyTime.ite
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' (teq 1) (teq 2)) (teq 3))
    (mkCons (ComputableInPolyTime.const (true, 1)) hstk) h4
  have h0 := ComputableInPolyTime.ite (teq 0)
    (mkCons (ComputableInPolyTime.const (true, 0)) hstk) h13
  exact h0.of_enc_eq fun q => by
    unfold mkWFStep
    rfl

private theorem mkWFStep_preserves (n L c : ℕ) (stk : List (Bool × ℕ)) (tok : SyntaxTok)
    (hlen : stk.length ≤ c) (hsz : ∀ x ∈ stk, x.2.size ≤ L + c) (hpay : tok.2.size ≤ L) :
    (mkWFStep n stk tok).length ≤ c + 1 ∧
      ∀ x ∈ mkWFStep n stk tok, x.2.size ≤ L + (c + 1) := by
  have hhead : ∀ s : List (Bool × ℕ),
      (∀ x ∈ s, x.2.size ≤ L + c) → (s.headD (false, 0)).2.size ≤ L + c := fun s hs => by
    cases s with
    | nil => simp
    | cons x xs => exact hs x List.mem_cons_self
  have htail_sz : ∀ s : List (Bool × ℕ),
      (∀ x ∈ s, x.2.size ≤ L + c) → ∀ x ∈ s.tail, x.2.size ≤ L + c := fun s hs x hx => by
    cases s with
    | nil => cases hx
    | cons y ys => exact hs x (List.mem_cons_of_mem y hx)
  have ha_sz := hhead stk hsz
  have hb_sz := hhead stk.tail (htail_sz stk hsz)
  have hlen_tail : stk.tail.length ≤ stk.length := by cases stk <;> simp
  have hlen_tt : stk.tail.tail.length ≤ stk.length := by
    cases stk with
    | nil => simp
    | cons _ t =>
      cases t with
      | nil => simp
      | cons _ _ => simp; omega
  have hpush : ∀ (v : Bool × ℕ) (s : List (Bool × ℕ)),
      s.length ≤ c → v.2.size ≤ L + (c + 1) → (∀ x ∈ s, x.2.size ≤ L + c) →
      (v :: s).length ≤ c + 1 ∧ ∀ x ∈ v :: s, x.2.size ≤ L + (c + 1) := by
    intro v s hs hv hxs
    refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hv
    · exact (hxs x hx').trans (by omega)
  unfold mkWFStep
  dsimp only
  by_cases hc0 : (tok.1 == 0) = true
  · simp only [hc0, ↓reduceIte]; exact hpush _ _ hlen (by simp) hsz
  simp only [hc0]
  by_cases hc1 : (tok.1 == 1 || tok.1 == 2 || tok.1 == 3) = true
  · simp only [hc1, ↓reduceIte]
    exact hpush _ _ hlen (by change Nat.size 1 ≤ _; simp only [Nat.size_one]; omega) hsz
  simp only [hc1]
  by_cases hc4 : (tok.1 == 4) = true
  · simp only [hc4, ↓reduceIte]; exact hpush _ _ hlen (hpay.trans (by omega)) hsz
  simp only [hc4]
  by_cases hc5 : (tok.1 == 5) = true
  · simp only [hc5, ↓reduceIte]
    have hadd : ((stk.headD (false, 0)).2 + (stk.tail.headD (false, 0)).2).size ≤ L + (c + 1) :=
      (Nat.size_add_le_max _ _).trans (by
        have hmax := Nat.max_le.mpr ⟨ha_sz, hb_sz⟩
        omega)
    exact hpush _ _ (hlen_tt.trans hlen) hadd (htail_sz _ (htail_sz _ hsz))
  simp only [hc5]
  by_cases hc6 : (tok.1 == 6 || tok.1 == 7) = true
  · simp only [hc6, ↓reduceIte]
    exact hpush _ _ (hlen_tt.trans hlen) (ha_sz.trans (by omega)) (htail_sz _ (htail_sz _ hsz))
  simp only [hc6]
  by_cases hc8 : (tok.1 == 8) = true
  · simp only [hc8, ↓reduceIte]
    exact hpush _ _ (hlen_tail.trans hlen) (ha_sz.trans (by omega)) (htail_sz _ hsz)
  simp only [hc8]
  by_cases hc9 : (tok.1 == 9) = true
  · simp only [hc9, ↓reduceIte]
    exact hpush _ _ (hlen_tail.trans hlen) (by simp) (htail_sz _ hsz)
  simp only [hc9]
  by_cases hc10 : (tok.1 == 10 || tok.1 == 11) = true
  · simp only [hc10, ↓reduceIte]; exact hpush _ _ hlen (by simp) hsz
  simp only [hc10]
  by_cases hc12 : (tok.1 == 12 || tok.1 == 13) = true
  · simp only [hc12, ↓reduceIte]
    exact hpush _ _ (hlen_tt.trans hlen) (by simp) (htail_sz _ (htail_sz _ hsz))
  simp only [hc12]
  by_cases hc14 : (tok.1 == 14) = true
  · simp only [hc14, ↓reduceIte]
    exact hpush _ _ (hlen_tail.trans hlen) (by simp) (htail_sz _ hsz)
  simp only [hc14]
  exact ⟨hlen.trans (by omega), fun x hx => (hsz x hx).trans (by omega)⟩

/-- Checking well-formedness of a `MatchKAT` term at unary width `n` is in polynomial time. -/
theorem computableInPolyTime_matchKAT_checkWellFormed :
    ComputableInPolyTime (fun p : ℕ × MatchKAT => p.2.checkWellFormed p.1)
      (encPair encUnary encMatchKAT) encBool := by
  let encS := encList (encPair encBool encNat)
  have hpar : ComputableInPolyTime (fun p : ℕ × MatchKAT => p.1)
      (encPair encUnary encMatchKAT) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)
  have hlist : ComputableInPolyTime (fun p : ℕ × MatchKAT => p.2.tokens.reverse)
      (encPair encUnary encMatchKAT) (encList encSyntaxTok) :=
    (ComputableInPolyTime.listReverse encSyntaxTok).comp
      (computableInPolyTime_matchKAT_tokens.comp (ComputableInPolyTime.snd _ _))
  let inv : (ℕ × MatchKAT) → List SyntaxTok → List (Bool × ℕ) → Prop :=
    fun p consumed stk =>
      stk.length ≤ consumed.length ∧
      ∀ x ∈ stk, x.2.size ≤ (encPair encUnary encMatchKAT p).length + consumed.length
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encPair encUnary encMatchKAT) (encA := encSyntaxTok) (encB := encS)
    (encL := encList encSyntaxTok) (encP := encNat)
    hpar hlist (ComputableInPolyTime.const []) computableInPolyTime_mkWFStep inv
    (fun _ => ⟨le_rfl, fun _ h => nomatch h⟩)
    (by
      intro p consumed stk tok hpref ⟨hlen, hsz⟩
      have htok_mem : tok ∈ p.2.tokens := List.mem_reverse.mp (hpref.subset (by simp))
      have htok_enc : (encSyntaxTok tok).length ≤ (encPair encUnary encMatchKAT p).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encSyntaxTok)
          (encL := encList encSyntaxTok) p.2.tokens tok htok_mem
        have hp_len : (encPair encUnary encMatchKAT p).length =
            2 * (encUnary p.1).length + 1 + (encMatchKAT p.2).length := length_encPair ..
        rw [hp_len, encMatchKAT_apply]
        omega
      have hpay_sz : tok.2.size ≤ (encPair encUnary encMatchKAT p).length := by
        have h2 : tok.2.size ≤ (encSyntaxTok tok).length := by
          simp only [encSyntaxTok, length_encPair, encNat_apply, Nat.size_eq_bits_len]
          omega
        exact h2.trans htok_enc
      dsimp only [inv]
      simp only [List.length_append, List.length_singleton]
      exact mkWFStep_preserves p.1 (encPair encUnary encMatchKAT p).length consumed.length
        stk tok hlen hsz hpay_sz)
    (size := fun p =>
      let L := (encPair encUnary encMatchKAT p).length
      L * (2 * (3 + 2 * L) + 1))
    (PolyBounded.of_polynomiallyBounded
      (size := fun p => (encPair encUnary encMatchKAT p).length)
      (bound := fun L => L * (2 * (3 + 2 * L) + 1)) (by fun_prop))
    (by
      intro p consumed stk hpref ⟨hlen, hsz⟩
      have hclen : consumed.length ≤ (encPair encUnary encMatchKAT p).length := by
        have h1 := hpref.length_le
        rw [List.length_reverse] at h1
        have h2 := SizedListEncoding.length_le (encA := encSyntaxTok)
          (encL := encList encSyntaxTok) p.2.tokens
        have hp_len : (encPair encUnary encMatchKAT p).length =
            2 * (encUnary p.1).length + 1 + (encMatchKAT p.2).length := length_encPair ..
        rw [hp_len, encMatchKAT_apply]
        omega
      have helem : ∀ x ∈ stk, (encPair encBool encNat x).length ≤
          3 + 2 * (encPair encUnary encMatchKAT p).length := by
        intro x hx
        have hx_sz := hsz x hx
        have hx_len : (encPair encBool encNat x).length =
            2 * (encBool x.1).length + 1 + (encNat x.2).length := length_encPair ..
        rw [hx_len, encBool_apply, List.length_singleton, encNat_apply, Nat.size_eq_bits_len]
        omega
      have hle := length_encList_le (encPair encBool encNat) stk helem
      exact hle.trans (Nat.mul_le_mul_right _ (hlen.trans hclen)))
  have hres : ComputableInPolyTime
      (fun p : ℕ × MatchKAT => ((p.2.tokens.reverse.foldl (mkWFStep p.1) []).headD (false, 0)).1)
      (encPair encUnary encMatchKAT) encBool :=
    (ComputableInPolyTime.fst encBool encNat).comp
      ((ComputableInPolyTime.headD (encA := encPair encBool encNat) (encL := encS) (false, 0)).comp
        hfold.1)
  refine hres.of_enc_eq fun p => ?_
  rw [foldl_mkWFStep_matchKAT]
  rfl

end Papers.arxiv_2102_07374
