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

public import Papers.arxiv_2102_07374.ComplexityEncoding
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Mathlib.Tactic.Linarith

/-!
# Mutual Polynomial-Time Reductions Between MatchKAT and `dup`-Free NetKAT

This module establishes polynomial-time reducibility in both directions between MatchKAT
equivalence (`MatchKATEquivProblem`) and `dup`-free binary NetKAT equivalence
(`DupFreeNetKATEquivProblem`), corresponding to the linear/polynomial translation arguments of
Section 5.1 (`main.tex:812-832`) of Xiang Long, *MatchKAT: An Algebraic Foundation For
Match-Action* (`arXiv:2102.07374`).

## Main definitions

* `Papers.«arxiv-2102.07374».matchKATToDupFreeNetKATInst`: reduction map `⌈·⌉` on instances.
* `Papers.«arxiv-2102.07374».dupFreeNetKATToMatchKATInst`: reduction map `⌊·⌋` on instances.

## Main results

* `Papers.«arxiv-2102.07374».computableInPolyTime_matchKAT_toRawDupFreeNetKAT`: `⌈·⌉` is
  polynomial-time computable on prefix-encoded MatchKAT terms.
* `Papers.«arxiv-2102.07374».polyTimeReducible_matchKAT_dupFreeNetKAT`:
  `MatchKATEquivProblem ≤_p DupFreeNetKATEquivProblem`.
* `Papers.«arxiv-2102.07374».polyTimeReducible_dupFreeNetKAT_matchKAT`:
  `DupFreeNetKATEquivProblem ≤_p MatchKATEquivProblem`.
-/

public section

namespace Papers.arxiv_2102_07374

open _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Polynomial-Time Reduction `⌈·⌉` (`MatchKAT → dup`-Free NetKAT) -/

/-- Shift bit-test indices in a `RawNetKATTest` token list by `+ w`. -/
private def shiftTestToks (w : ℕ) (toks : List SyntaxTok) : List SyntaxTok :=
  toks.map fun t => if t.1 == 2 || t.1 == 3 then (t.1, t.2 + w) else t

private theorem shiftTestToks_eq (w off : ℕ) (a : MatchExpr) :
    shiftTestToks w (a.toRawNetKATTest off).tokens =
      (a.toRawNetKATTest (off + w)).tokens := by
  induction a generalizing off with
  | empty => rfl
  | bit b => cases b <;> rfl
  | any => rfl
  | bot _ => rfl
  | concat a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.toRawNetKATTest_concat, RawNetKATTest.tokens_mul, shiftTestToks,
      List.map_cons, List.map_append]
    change (5, 0) :: (shiftTestToks w (a₁.toRawNetKATTest off).tokens ++
      shiftTestToks w (a₂.toRawNetKATTest (off + a₁.width)).tokens) = _
    rw [ih₁ off, ih₂ (off + a₁.width), Nat.add_right_comm]
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.toRawNetKATTest_add, RawNetKATTest.tokens_add, shiftTestToks,
      List.map_cons, List.map_append]
    change (4, 0) :: (shiftTestToks w (a₁.toRawNetKATTest off).tokens ++
      shiftTestToks w (a₂.toRawNetKATTest off).tokens) = _
    rw [ih₁ off, ih₂ off]
  | inter a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.toRawNetKATTest_inter, RawNetKATTest.tokens_mul, shiftTestToks,
      List.map_cons, List.map_append]
    change (5, 0) :: (shiftTestToks w (a₁.toRawNetKATTest off).tokens ++
      shiftTestToks w (a₂.toRawNetKATTest off).tokens) = _
    rw [ih₁ off, ih₂ off]
  | compl a ih =>
    simp only [MatchExpr.toRawNetKATTest_compl, RawNetKATTest.tokens_compl, shiftTestToks,
      List.map_cons]
    change (6, 0) :: shiftTestToks w (a.toRawNetKATTest off).tokens = _
    rw [ih off]

private def mkToNKStepHigh (stk : List (ℕ × List SyntaxTok)) (tok : SyntaxTok) :
    List (ℕ × List SyntaxTok) :=
  let tag := tok.1
  let pay := tok.2
  if tag == 8 then
    let a := stk.headD (0, [])
    (a.1, (6, 0) :: a.2) :: stk.tail
  else if tag == 9 then
    let a := stk.headD (0, [])
    (0, (7, 0) :: a.2) :: stk.tail
  else if tag == 10 then (0, [(8, pay)]) :: stk
  else if tag == 11 then (0, [(9, pay)]) :: stk
  else if tag == 12 then
    let a := stk.headD (0, [])
    let b := stk.tail.headD (0, [])
    (0, (10, 0) :: (a.2 ++ b.2)) :: stk.tail.tail
  else if tag == 13 then
    let a := stk.headD (0, [])
    let b := stk.tail.headD (0, [])
    (0, (11, 0) :: (a.2 ++ b.2)) :: stk.tail.tail
  else if tag == 14 then
    let a := stk.headD (0, [])
    (0, (12, 0) :: a.2) :: stk.tail
  else stk

private def mkToNKStep (stk : List (ℕ × List SyntaxTok)) (tok : SyntaxTok) :
    List (ℕ × List SyntaxTok) :=
  let tag := tok.1
  let pay := tok.2
  if tag == 0 then (0, [(1, 0)]) :: stk
  else if tag == 1 then (1, [(2, 0)]) :: stk
  else if tag == 2 then (1, [(3, 0)]) :: stk
  else if tag == 3 then (1, [(1, 0)]) :: stk
  else if tag == 4 then (pay, [(0, 0)]) :: stk
  else if tag == 5 then
    let a := stk.headD (0, [])
    let b := stk.tail.headD (0, [])
    (a.1 + b.1, (5, 0) :: (a.2 ++ shiftTestToks a.1 b.2)) :: stk.tail.tail
  else if tag == 6 then
    let a := stk.headD (0, [])
    let b := stk.tail.headD (0, [])
    (a.1, (4, 0) :: (a.2 ++ b.2)) :: stk.tail.tail
  else if tag == 7 then
    let a := stk.headD (0, [])
    let b := stk.tail.headD (0, [])
    (a.1, (5, 0) :: (a.2 ++ b.2)) :: stk.tail.tail
  else mkToNKStepHigh stk tok

private theorem foldl_mkToNKStep_matchExpr (a : MatchExpr) (stk : List (ℕ × List SyntaxTok)) :
    a.tokens.reverse.foldl mkToNKStep stk = (a.width, (a.toRawNetKATTest 0).tokens) :: stk := by
  induction a generalizing stk with
  | empty => rfl
  | bit b => cases b <;> rfl
  | any => rfl
  | bot w => rfl
  | concat a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.tokens_concat, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂, ih₁, mkToNKStep, MatchExpr.width_concat,
      MatchExpr.toRawNetKATTest_concat, RawNetKATTest.tokens_mul, Nat.zero_add]
    dsimp only [List.headD, List.tail]
    rw [shiftTestToks_eq a₁.width 0 a₂, Nat.zero_add]
    rfl
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.tokens_add, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂, ih₁, mkToNKStep, MatchExpr.width_add,
      MatchExpr.toRawNetKATTest_add, RawNetKATTest.tokens_add]
    rfl
  | inter a₁ a₂ ih₁ ih₂ =>
    simp only [MatchExpr.tokens_inter, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih₂, ih₁, mkToNKStep, MatchExpr.width_inter,
      MatchExpr.toRawNetKATTest_inter, RawNetKATTest.tokens_mul]
    rfl
  | compl a ih =>
    simp only [MatchExpr.tokens_compl, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, mkToNKStep, MatchExpr.width_compl, MatchExpr.toRawNetKATTest_compl,
      RawNetKATTest.tokens_compl]
    rfl

private theorem foldl_mkToNKStep_matchKAT (e : MatchKAT) (stk : List (ℕ × List SyntaxTok)) :
    e.tokens.reverse.foldl mkToNKStep stk = (0, e.toRawDupFreeNetKAT.tokens) :: stk := by
  induction e generalizing stk with
  | test a =>
    simp only [MatchKAT.tokens_test, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, foldl_mkToNKStep_matchExpr, mkToNKStep, MatchKAT.toRawDupFreeNetKAT_test,
      RawDupFreeNetKAT.tokens_test]
    rfl
  | assign i b => cases b <;> rfl
  | add p q ihp ihq =>
    simp only [MatchKAT.tokens_add, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihq, ihp, mkToNKStep, MatchKAT.toRawDupFreeNetKAT_add,
      RawDupFreeNetKAT.tokens_add]
    rfl
  | mul p q ihp ihq =>
    simp only [MatchKAT.tokens_mul, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihq, ihp, mkToNKStep, MatchKAT.toRawDupFreeNetKAT_mul,
      RawDupFreeNetKAT.tokens_mul]
    rfl
  | star p ihp =>
    simp only [MatchKAT.tokens_star, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ihp, mkToNKStep, MatchKAT.toRawDupFreeNetKAT_star,
      RawDupFreeNetKAT.tokens_star]
    rfl

private theorem computableInPolyTime_shiftTestToks :
    ComputableInPolyTime (fun p : ℕ × List SyntaxTok => shiftTestToks p.1 p.2)
      (encPair encNat (encList encSyntaxTok)) (encList encSyntaxTok) := by
  unfold shiftTestToks
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _) ?_
  let encIn := encPair (encPair encNat (encList encSyntaxTok)) encSyntaxTok
  have hw : ComputableInPolyTime (fun q : (ℕ × List SyntaxTok) × SyntaxTok => q.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat (encList encSyntaxTok)).comp (ComputableInPolyTime.fst _ _)
  have ht : ComputableInPolyTime (fun q : (ℕ × List SyntaxTok) × SyntaxTok => q.2)
      encIn encSyntaxTok := ComputableInPolyTime.snd _ _
  have htag := (ComputableInPolyTime.fst encUnary encNat).comp ht
  have hpay := (ComputableInPolyTime.snd encUnary encNat).comp ht
  have hcond := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 3))
  have hthen := htag.prod (ComputableInPolyTime.binary_add' hpay hw)
  exact ComputableInPolyTime.ite hcond hthen ht

private theorem computableInPolyTime_mkToNKStepHigh :
    ComputableInPolyTime (fun p : List (ℕ × List SyntaxTok) × SyntaxTok => mkToNKStepHigh p.1 p.2)
      (encPair (encList (encPair encNat (encList encSyntaxTok))) encSyntaxTok)
      (encList (encPair encNat (encList encSyntaxTok))) := by
  let encE := encPair encNat (encList encSyntaxTok)
  let encS := encList encE
  let encIn := encPair encS encSyntaxTok
  let Q := List (ℕ × List SyntaxTok) × SyntaxTok
  have hstk : ComputableInPolyTime (fun p : Q => p.1) encIn encS :=
    ComputableInPolyTime.fst encS encSyntaxTok
  have htok : ComputableInPolyTime (fun p : Q => p.2) encIn encSyntaxTok :=
    ComputableInPolyTime.snd encS encSyntaxTok
  have htag : ComputableInPolyTime (fun p : Q => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp htok
  have hpay : ComputableInPolyTime (fun p : Q => p.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp htok
  have htail : ComputableInPolyTime (fun p : Q => p.1.tail) encIn encS :=
    (ComputableInPolyTime.tail (encA := encE) (encL := encS)).comp hstk
  have htt : ComputableInPolyTime (fun p : Q => p.1.tail.tail) encIn encS :=
    (ComputableInPolyTime.tail (encA := encE) (encL := encS)).comp htail
  have ha : ComputableInPolyTime (fun p : Q => p.1.headD (0, [])) encIn encE :=
    (ComputableInPolyTime.headD (encA := encE) (encL := encS) (0, [])).comp hstk
  have hb : ComputableInPolyTime (fun p : Q => p.1.tail.headD (0, [])) encIn encE :=
    (ComputableInPolyTime.headD (encA := encE) (encL := encS) (0, [])).comp htail
  have ha1 : ComputableInPolyTime (fun p : Q => (p.1.headD (0, [])).1) encIn encNat :=
    (ComputableInPolyTime.fst encNat (encList encSyntaxTok)).comp ha
  have ha2 : ComputableInPolyTime (fun p : Q => (p.1.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    (ComputableInPolyTime.snd encNat (encList encSyntaxTok)).comp ha
  have hb2 : ComputableInPolyTime (fun p : Q => (p.1.tail.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    (ComputableInPolyTime.snd encNat (encList encSyntaxTok)).comp hb
  have hcat_ab : ComputableInPolyTime
      (fun p : Q => (p.1.headD (0, [])).2 ++ (p.1.tail.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    (ComputableInPolyTime.listAppend encSyntaxTok).comp (ha2.prod hb2)
  have teq : ∀ k : ℕ, ComputableInPolyTime (fun p : Q => p.2.1 == k) encIn encBool :=
    fun k => ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
  have c0 : ComputableInPolyTime (fun _ : Q => (0 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 0
  have cnil : ComputableInPolyTime (fun _ : Q => ([] : List SyntaxTok))
      encIn (encList encSyntaxTok) := ComputableInPolyTime.const []
  have h14 := ComputableInPolyTime.ite (teq 14)
    (ComputableInPolyTime.cons'
      (c0.prod (ComputableInPolyTime.cons' (ComputableInPolyTime.const (12, 0)) ha2)) htail) hstk
  have h13 := ComputableInPolyTime.ite (teq 13)
    (ComputableInPolyTime.cons'
      (c0.prod (ComputableInPolyTime.cons' (ComputableInPolyTime.const (11, 0)) hcat_ab)) htt) h14
  have h12 := ComputableInPolyTime.ite (teq 12)
    (ComputableInPolyTime.cons'
      (c0.prod (ComputableInPolyTime.cons' (ComputableInPolyTime.const (10, 0)) hcat_ab)) htt) h13
  have h11 := ComputableInPolyTime.ite (teq 11)
    (ComputableInPolyTime.cons'
      (c0.prod (ComputableInPolyTime.cons' ((ComputableInPolyTime.const 9).prod hpay) cnil)) hstk)
    h12
  have h10 := ComputableInPolyTime.ite (teq 10)
    (ComputableInPolyTime.cons'
      (c0.prod (ComputableInPolyTime.cons' ((ComputableInPolyTime.const 8).prod hpay) cnil)) hstk)
    h11
  have h9 := ComputableInPolyTime.ite (teq 9)
    (ComputableInPolyTime.cons'
      (c0.prod (ComputableInPolyTime.cons' (ComputableInPolyTime.const (7, 0)) ha2)) htail) h10
  have h8 := ComputableInPolyTime.ite (teq 8)
    (ComputableInPolyTime.cons'
      (ha1.prod (ComputableInPolyTime.cons' (ComputableInPolyTime.const (6, 0)) ha2)) htail) h9
  exact h8.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mkToNKStep :
    ComputableInPolyTime (fun p : List (ℕ × List SyntaxTok) × SyntaxTok => mkToNKStep p.1 p.2)
      (encPair (encList (encPair encNat (encList encSyntaxTok))) encSyntaxTok)
      (encList (encPair encNat (encList encSyntaxTok))) := by
  let encE := encPair encNat (encList encSyntaxTok)
  let encS := encList encE
  let encIn := encPair encS encSyntaxTok
  let Q := List (ℕ × List SyntaxTok) × SyntaxTok
  have hstk : ComputableInPolyTime (fun p : Q => p.1) encIn encS :=
    ComputableInPolyTime.fst encS encSyntaxTok
  have htok : ComputableInPolyTime (fun p : Q => p.2) encIn encSyntaxTok :=
    ComputableInPolyTime.snd encS encSyntaxTok
  have htag : ComputableInPolyTime (fun p : Q => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp htok
  have hpay : ComputableInPolyTime (fun p : Q => p.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp htok
  have htail : ComputableInPolyTime (fun p : Q => p.1.tail) encIn encS :=
    (ComputableInPolyTime.tail (encA := encE) (encL := encS)).comp hstk
  have htt : ComputableInPolyTime (fun p : Q => p.1.tail.tail) encIn encS :=
    (ComputableInPolyTime.tail (encA := encE) (encL := encS)).comp htail
  have ha : ComputableInPolyTime (fun p : Q => p.1.headD (0, [])) encIn encE :=
    (ComputableInPolyTime.headD (encA := encE) (encL := encS) (0, [])).comp hstk
  have hb : ComputableInPolyTime (fun p : Q => p.1.tail.headD (0, [])) encIn encE :=
    (ComputableInPolyTime.headD (encA := encE) (encL := encS) (0, [])).comp htail
  have ha1 : ComputableInPolyTime (fun p : Q => (p.1.headD (0, [])).1) encIn encNat :=
    (ComputableInPolyTime.fst encNat (encList encSyntaxTok)).comp ha
  have ha2 : ComputableInPolyTime (fun p : Q => (p.1.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    (ComputableInPolyTime.snd encNat (encList encSyntaxTok)).comp ha
  have hb1 : ComputableInPolyTime (fun p : Q => (p.1.tail.headD (0, [])).1) encIn encNat :=
    (ComputableInPolyTime.fst encNat (encList encSyntaxTok)).comp hb
  have hb2 : ComputableInPolyTime (fun p : Q => (p.1.tail.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    (ComputableInPolyTime.snd encNat (encList encSyntaxTok)).comp hb
  have hshift : ComputableInPolyTime
      (fun p : Q => shiftTestToks (p.1.headD (0, [])).1 (p.1.tail.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    computableInPolyTime_shiftTestToks.comp (ha1.prod hb2)
  have hcat_shift : ComputableInPolyTime
      (fun p : Q => (p.1.headD (0, [])).2 ++
        shiftTestToks (p.1.headD (0, [])).1 (p.1.tail.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    (ComputableInPolyTime.listAppend encSyntaxTok).comp (ha2.prod hshift)
  have hcat_ab : ComputableInPolyTime
      (fun p : Q => (p.1.headD (0, [])).2 ++ (p.1.tail.headD (0, [])).2)
      encIn (encList encSyntaxTok) :=
    (ComputableInPolyTime.listAppend encSyntaxTok).comp (ha2.prod hb2)
  have teq : ∀ k : ℕ, ComputableInPolyTime (fun p : Q => p.2.1 == k) encIn encBool :=
    fun k => ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
  have h7 := ComputableInPolyTime.ite (teq 7)
    (ComputableInPolyTime.cons'
      (ha1.prod (ComputableInPolyTime.cons' (ComputableInPolyTime.const (5, 0)) hcat_ab)) htt)
    computableInPolyTime_mkToNKStepHigh
  have h6 := ComputableInPolyTime.ite (teq 6)
    (ComputableInPolyTime.cons'
      (ha1.prod (ComputableInPolyTime.cons' (ComputableInPolyTime.const (4, 0)) hcat_ab)) htt) h7
  have h5 := ComputableInPolyTime.ite (teq 5)
    (ComputableInPolyTime.cons' ((ComputableInPolyTime.binary_add' ha1 hb1).prod
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const (5, 0)) hcat_shift)) htt) h6
  have h4 := ComputableInPolyTime.ite (teq 4)
    (ComputableInPolyTime.cons' (hpay.prod (ComputableInPolyTime.const [(0, 0)])) hstk) h5
  have h3 := ComputableInPolyTime.ite (teq 3)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const (1, [(1, 0)])) hstk) h4
  have h2 := ComputableInPolyTime.ite (teq 2)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const (1, [(3, 0)])) hstk) h3
  have h1 := ComputableInPolyTime.ite (teq 1)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const (1, [(2, 0)])) hstk) h2
  have h0 := ComputableInPolyTime.ite (teq 0)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const (0, [(1, 0)])) hstk) h1
  exact h0.of_enc_eq fun _ => rfl

private theorem mkToNKStep_preserves (L c : ℕ) (stk : List (ℕ × List SyntaxTok)) (tok : SyntaxTok)
    (hlen : stk.length ≤ c) (hsum : (stk.map fun p => p.2.length).sum ≤ c)
    (hvals : ∀ p ∈ stk, p.1.size ≤ L + c ∧ ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ L + c)
    (hpay : tok.2.size ≤ L) :
    (mkToNKStep stk tok).length ≤ c + 1 ∧
    ((mkToNKStep stk tok).map fun p => p.2.length).sum ≤ c + 1 ∧
    ∀ p ∈ mkToNKStep stk tok, p.1.size ≤ L + (c + 1) ∧
      ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1) := by
  have hhd_inv : ∀ s : List (ℕ × List SyntaxTok),
      (∀ p ∈ s, p.1.size ≤ L + c ∧ ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ L + c) →
      (s.headD (0, [])).1.size ≤ L + c ∧
      ∀ t ∈ (s.headD (0, [])).2, t.1 ≤ 12 ∧ t.2.size ≤ L + c := fun s hs => by
    cases s with
    | nil => simp
    | cons x xs => exact hs x List.mem_cons_self
  have htl_inv : ∀ s : List (ℕ × List SyntaxTok),
      (∀ p ∈ s, p.1.size ≤ L + c ∧ ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ L + c) →
      ∀ p ∈ s.tail, p.1.size ≤ L + c ∧ ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ L + c := fun s hs p hp => by
    cases s with
    | nil => cases hp
    | cons y ys => exact hs p (List.mem_cons_of_mem y hp)
  have ha_inv := hhd_inv stk hvals
  have hb_inv := hhd_inv stk.tail (htl_inv stk hvals)
  have hsum_one : (stk.headD (0, [])).2.length + (stk.tail.map fun p => p.2.length).sum ≤
      (stk.map fun p => p.2.length).sum := by cases stk <;> simp
  have hsum_two : (stk.headD (0, [])).2.length + (stk.tail.headD (0, [])).2.length +
      (stk.tail.tail.map fun p => p.2.length).sum ≤ (stk.map fun p => p.2.length).sum := by
    cases stk with
    | nil => simp
    | cons x t =>
      cases t with
      | nil => simp
      | cons y ys => simp [Nat.add_assoc]
  have hlen_tl : stk.tail.length ≤ stk.length := by cases stk <;> simp
  have hlen_tt : stk.tail.tail.length ≤ stk.length := by
    cases stk with
    | nil => simp
    | cons _ t =>
      cases t with
      | nil => simp
      | cons _ _ => simp; omega
  have hshift_len : (shiftTestToks (stk.headD (0, [])).1 (stk.tail.headD (0, [])).2).length =
      (stk.tail.headD (0, [])).2.length := by simp [shiftTestToks]
  have hshift_inv : ∀ t ∈ shiftTestToks (stk.headD (0, [])).1 (stk.tail.headD (0, [])).2,
      t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1) := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hu_inv := hb_inv.2 u hu
    split_ifs
    · refine ⟨hu_inv.1, (Nat.size_add_le_max _ _).trans ?_⟩
      have hmax := Nat.max_le.mpr ⟨hu_inv.2, ha_inv.1⟩
      omega
    · exact ⟨hu_inv.1, hu_inv.2.trans (by omega)⟩
  have hpush : ∀ (v : ℕ × List SyntaxTok) (s : List (ℕ × List SyntaxTok)),
      s.length ≤ c → v.2.length + (s.map fun p => p.2.length).sum ≤ c + 1 →
      (v.1.size ≤ L + (c + 1) ∧ ∀ t ∈ v.2, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1)) →
      (∀ p ∈ s, p.1.size ≤ L + c ∧ ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ L + c) →
      (v :: s).length ≤ c + 1 ∧ ((v :: s).map fun p => p.2.length).sum ≤ c + 1 ∧
      ∀ p ∈ v :: s, p.1.size ≤ L + (c + 1) ∧ ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1) := by
    intro v s hs hsm hv hxs
    refine ⟨by simp only [List.length_cons]; omega,
      by simpa only [List.map_cons, List.sum_cons] using hsm, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hv
    · exact ⟨(hxs p hp').1.trans (by omega),
        fun t ht => ⟨((hxs p hp').2 t ht).1, ((hxs p hp').2 t ht).2.trans (by omega)⟩⟩
  have hpair : ∀ (k : ℕ) (hk : k ≤ 12) (l₁ l₂ : List SyntaxTok),
      (∀ t ∈ l₁, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1)) →
      (∀ t ∈ l₂, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1)) →
      ∀ t ∈ (k, 0) :: (l₁ ++ l₂), t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1) := by
    intro k hk l₁ l₂ h₁ h₂ t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨hk, by simp⟩
    · rcases List.mem_append.mp ht' with h | h
      · exact h₁ t h
      · exact h₂ t h
  have hcons1 : ∀ (k : ℕ) (hk : k ≤ 12) (l : List SyntaxTok),
      (∀ t ∈ l, t.1 ≤ 12 ∧ t.2.size ≤ L + c) →
      ∀ t ∈ (k, 0) :: l, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1) := by
    intro k hk l hl t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨hk, by simp⟩
    · exact ⟨(hl t ht').1, (hl t ht').2.trans (by omega)⟩
  have ha_up : ∀ t ∈ (stk.headD (0, [])).2, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1) :=
    fun t ht => ⟨(ha_inv.2 t ht).1, (ha_inv.2 t ht).2.trans (by omega)⟩
  have hb_up : ∀ t ∈ (stk.tail.headD (0, [])).2, t.1 ≤ 12 ∧ t.2.size ≤ L + (c + 1) :=
    fun t ht => ⟨(hb_inv.2 t ht).1, (hb_inv.2 t ht).2.trans (by omega)⟩
  have htt_vals := htl_inv _ (htl_inv stk hvals)
  have htl_vals := htl_inv stk hvals
  unfold mkToNKStep mkToNKStepHigh
  dsimp only
  by_cases hc0 : (tok.1 == 0) = true
  · simp only [hc0, ↓reduceIte]
    exact hpush _ _ hlen (by simp; omega)
      ⟨by simp, fun t ht => by
        rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by simp⟩⟩ hvals
  simp only [hc0]
  by_cases hc1 : (tok.1 == 1) = true
  · simp only [hc1, ↓reduceIte]
    exact hpush _ _ hlen (by simp; omega)
      ⟨by change Nat.size 1 ≤ _; simp only [Nat.size_one]; omega,
        fun t ht => by
          rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by simp⟩⟩ hvals
  simp only [hc1]
  by_cases hc2 : (tok.1 == 2) = true
  · simp only [hc2, ↓reduceIte]
    exact hpush _ _ hlen (by simp; omega)
      ⟨by change Nat.size 1 ≤ _; simp only [Nat.size_one]; omega,
        fun t ht => by
          rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by simp⟩⟩ hvals
  simp only [hc2]
  by_cases hc3 : (tok.1 == 3) = true
  · simp only [hc3, ↓reduceIte]
    exact hpush _ _ hlen (by simp; omega)
      ⟨by change Nat.size 1 ≤ _; simp only [Nat.size_one]; omega,
        fun t ht => by
          rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by simp⟩⟩ hvals
  simp only [hc3]
  by_cases hc4 : (tok.1 == 4) = true
  · simp only [hc4, ↓reduceIte]
    exact hpush _ _ hlen (by simp; omega)
      ⟨hpay.trans (by omega),
        fun t ht => by
          rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by simp⟩⟩ hvals
  simp only [hc4]
  by_cases hc5 : (tok.1 == 5) = true
  · simp only [hc5, ↓reduceIte]
    have hadd : ((stk.headD (0, [])).1 + (stk.tail.headD (0, [])).1).size ≤ L + (c + 1) :=
      (Nat.size_add_le_max _ _).trans (by
        have hmax := Nat.max_le.mpr ⟨ha_inv.1, hb_inv.1⟩; omega)
    exact hpush _ _ (hlen_tt.trans hlen)
      (by simp only [List.length_cons, List.length_append, hshift_len]; omega)
      ⟨hadd, hpair 5 (by omega) _ _ ha_up hshift_inv⟩ htt_vals
  simp only [hc5]
  by_cases hc6 : (tok.1 == 6) = true
  · simp only [hc6, ↓reduceIte]
    exact hpush _ _ (hlen_tt.trans hlen)
      (by simp only [List.length_cons, List.length_append]; omega)
      ⟨ha_inv.1.trans (by omega), hpair 4 (by omega) _ _ ha_up hb_up⟩ htt_vals
  simp only [hc6]
  by_cases hc7 : (tok.1 == 7) = true
  · simp only [hc7, ↓reduceIte]
    exact hpush _ _ (hlen_tt.trans hlen)
      (by simp only [List.length_cons, List.length_append]; omega)
      ⟨ha_inv.1.trans (by omega), hpair 5 (by omega) _ _ ha_up hb_up⟩ htt_vals
  simp only [hc7]
  by_cases hc8 : (tok.1 == 8) = true
  · simp only [hc8, ↓reduceIte]
    exact hpush _ _ (hlen_tl.trans hlen) (by simp only [List.length_cons]; omega)
      ⟨ha_inv.1.trans (by omega), hcons1 6 (by omega) _ ha_inv.2⟩ htl_vals
  simp only [hc8]
  by_cases hc9 : (tok.1 == 9) = true
  · simp only [hc9, ↓reduceIte]
    exact hpush _ _ (hlen_tl.trans hlen) (by simp only [List.length_cons]; omega)
      ⟨by simp, hcons1 7 (by omega) _ ha_inv.2⟩ htl_vals
  simp only [hc9]
  by_cases hc10 : (tok.1 == 10) = true
  · simp only [hc10, ↓reduceIte]
    exact hpush _ _ hlen (by simp; omega)
      ⟨by simp, fun t ht => by
        rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, hpay.trans (by omega)⟩⟩ hvals
  simp only [hc10]
  by_cases hc11 : (tok.1 == 11) = true
  · simp only [hc11, ↓reduceIte]
    exact hpush _ _ hlen (by simp; omega)
      ⟨by simp, fun t ht => by
        rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, hpay.trans (by omega)⟩⟩ hvals
  simp only [hc11]
  by_cases hc12 : (tok.1 == 12) = true
  · simp only [hc12, ↓reduceIte]
    exact hpush _ _ (hlen_tt.trans hlen)
      (by simp only [List.length_cons, List.length_append]; omega)
      ⟨by simp, hpair 10 (by omega) _ _ ha_up hb_up⟩ htt_vals
  simp only [hc12]
  by_cases hc13 : (tok.1 == 13) = true
  · simp only [hc13, ↓reduceIte]
    exact hpush _ _ (hlen_tt.trans hlen)
      (by simp only [List.length_cons, List.length_append]; omega)
      ⟨by simp, hpair 11 (by omega) _ _ ha_up hb_up⟩ htt_vals
  simp only [hc13]
  by_cases hc14 : (tok.1 == 14) = true
  · simp only [hc14, ↓reduceIte]
    exact hpush _ _ (hlen_tl.trans hlen) (by simp only [List.length_cons]; omega)
      ⟨by simp, hcons1 12 (by omega) _ ha_inv.2⟩ htl_vals
  simp only [hc14]
  exact ⟨hlen.trans (by omega), hsum.trans (by omega), fun p hp =>
    ⟨(hvals p hp).1.trans (by omega),
      fun t ht => ⟨((hvals p hp).2 t ht).1, ((hvals p hp).2 t ht).2.trans (by omega)⟩⟩⟩

/-- Translating a `MatchKAT` term to `RawDupFreeNetKAT` (`⌈·⌉`) is computable in polynomial time. -/
theorem computableInPolyTime_matchKAT_toRawDupFreeNetKAT :
    ComputableInPolyTime MatchKAT.toRawDupFreeNetKAT encMatchKAT encRawDupFreeNetKAT := by
  let encE := encPair encNat (encList encSyntaxTok)
  let encS := encList encE
  have hlist : ComputableInPolyTime (fun e : MatchKAT => e.tokens.reverse)
      encMatchKAT (encList encSyntaxTok) :=
    (ComputableInPolyTime.listReverse encSyntaxTok).comp computableInPolyTime_matchKAT_tokens
  let inv : MatchKAT → List SyntaxTok → List (ℕ × List SyntaxTok) → Prop :=
    fun e consumed stk =>
      stk.length ≤ consumed.length ∧
      (stk.map fun p => p.2.length).sum ≤ consumed.length ∧
      ∀ p ∈ stk, p.1.size ≤ (encMatchKAT e).length + consumed.length ∧
        ∀ t ∈ p.2, t.1 ≤ 12 ∧ t.2.size ≤ (encMatchKAT e).length + consumed.length
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encMatchKAT) (encA := encSyntaxTok) (encB := encS) (encL := encList encSyntaxTok)
    hlist (ComputableInPolyTime.const []) computableInPolyTime_mkToNKStep inv
    (fun _ => ⟨le_rfl, le_rfl, fun _ h => nomatch h⟩)
    (by
      intro e consumed stk tok hpref ⟨hlen, hsum, hvals⟩
      have htok_mem : tok ∈ e.tokens := List.mem_reverse.mp (hpref.subset (by simp))
      have hpay_sz : tok.2.size ≤ (encMatchKAT e).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encSyntaxTok)
          (encL := encList encSyntaxTok) e.tokens tok htok_mem
        have h2 : tok.2.size ≤ (encSyntaxTok tok).length := by
          rw [length_encSyntaxTok]; omega
        exact h2.trans (by simpa only [encMatchKAT_apply] using h1)
      dsimp only [inv]
      simp only [List.length_append, List.length_singleton]
      exact mkToNKStep_preserves (encMatchKAT e).length consumed.length stk tok
        hlen hsum hvals hpay_sz)
    (size := fun e =>
      let L := (encMatchKAT e).length
      L * (2 * (4 * L + 1 + L * (2 * (25 + 2 * L) + 1)) + 1))
    (PolyBounded.of_polynomiallyBounded
      (size := fun e => (encMatchKAT e).length)
      (bound := fun L => L * (2 * (4 * L + 1 + L * (2 * (25 + 2 * L) + 1)) + 1)) (by fun_prop))
    (by
      intro e consumed stk hpref ⟨hlen, hsum, hvals⟩
      have hclen : consumed.length ≤ (encMatchKAT e).length := by
        have h1 := hpref.length_le
        rw [List.length_reverse] at h1
        exact h1.trans (by
          simpa only [encMatchKAT_apply] using
            SizedListEncoding.length_le (encA := encSyntaxTok) (encL := encList encSyntaxTok)
              e.tokens)
      have helem : ∀ p ∈ stk, (encE p).length ≤
          4 * (encMatchKAT e).length + 1 +
            (encMatchKAT e).length * (2 * (25 + 2 * (encMatchKAT e).length) + 1) := by
        intro p hp
        have hp_inv := hvals p hp
        have hplen : p.2.length ≤ (encMatchKAT e).length := by
          have hmem_le : p.2.length ≤ (stk.map fun q => q.2.length).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
          exact hmem_le.trans (hsum.trans hclen)
        have htoks_le : (encList encSyntaxTok p.2).length ≤
            p.2.length * (2 * (25 + 2 * (encMatchKAT e).length) + 1) :=
          length_encList_le encSyntaxTok p.2 fun t ht => by
            have ht_inv := hp_inv.2 t ht
            have ht_len : (encSyntaxTok t).length =
                2 * (encUnary t.1).length + 1 + (encNat t.2).length := length_encPair ..
            rw [ht_len, encUnary_apply, List.length_replicate, encNat_apply,
              Nat.size_eq_bits_len]
            omega
        have hmul_le := Nat.mul_le_mul_right (2 * (25 + 2 * (encMatchKAT e).length) + 1) hplen
        have hp_len : (encE p).length =
            2 * (encNat p.1).length + 1 + (encList encSyntaxTok p.2).length := length_encPair ..
        rw [hp_len, encNat_apply, Nat.size_eq_bits_len]
        have := hp_inv.1
        omega
      exact (length_encList_le encE stk helem).trans
        (Nat.mul_le_mul_right _ (hlen.trans hclen)))
  have hres : ComputableInPolyTime
      (fun e : MatchKAT => ((e.tokens.reverse.foldl mkToNKStep []).headD (0, [])).2)
      encMatchKAT (encList encSyntaxTok) :=
    (ComputableInPolyTime.snd encNat (encList encSyntaxTok)).comp
      ((ComputableInPolyTime.headD (encA := encE) (encL := encS) (0, [])).comp hfold.1)
  refine hres.of_enc_eq fun e => ?_
  rw [foldl_mkToNKStep_matchKAT]
  rfl

/-- Polynomial-time reduction map from `MatchKATEquivProblem` to `DupFreeNetKATEquivProblem`
(`main.tex:812-815`). -/
@[expose] def matchKATToDupFreeNetKATInst (x : MatchKATInst) : DupFreeNetKATInst :=
  if x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width then
    ⟨x.width, x.lhs.toRawDupFreeNetKAT, x.rhs.toRawDupFreeNetKAT⟩
  else
    ⟨0, .test .zero, .test .one⟩

theorem computableInPolyTime_matchKATToDupFreeNetKATInst :
    ComputableInPolyTime matchKATToDupFreeNetKATInst encMatchKATInst encDupFreeNetKATInst := by
  have hw := computableInPolyTime_matchKATInst_width
  have hlhs := computableInPolyTime_matchKATInst_lhs
  have hrhs := computableInPolyTime_matchKATInst_rhs
  have hcond : ComputableInPolyTime
      (fun x : MatchKATInst => x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width)
      encMatchKATInst encBool :=
    ComputableInPolyTime.bool_and'
      (computableInPolyTime_matchKAT_checkWellFormed.comp (hw.prod hlhs))
      (computableInPolyTime_matchKAT_checkWellFormed.comp (hw.prod hrhs))
  have hgood : ComputableInPolyTime
      (fun x : MatchKATInst =>
        (⟨x.width, x.lhs.toRawDupFreeNetKAT, x.rhs.toRawDupFreeNetKAT⟩ : DupFreeNetKATInst))
      encMatchKATInst encDupFreeNetKATInst :=
    (hw.prod ((computableInPolyTime_matchKAT_toRawDupFreeNetKAT.comp hlhs).prod
      (computableInPolyTime_matchKAT_toRawDupFreeNetKAT.comp hrhs))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.ite hcond hgood
    (ComputableInPolyTime.const (⟨0, .test .zero, .test .one⟩ : DupFreeNetKATInst))

/-- `MatchKATEquivProblem ≤_p DupFreeNetKATEquivProblem` via `⌈·⌉` (`main.tex:812-815`). -/
theorem polyTimeReducible_matchKAT_dupFreeNetKAT :
    PolyTimeReducible encMatchKATInst encDupFreeNetKATInst
      MatchKATEquivProblem DupFreeNetKATEquivProblem := by
  refine ⟨matchKATToDupFreeNetKATInst, computableInPolyTime_matchKATToDupFreeNetKATInst,
    fun x => ?_⟩
  unfold matchKATToDupFreeNetKATInst
  by_cases hwf : x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width
  · have hchk : (x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width) = true := by
      simp [MatchKAT.checkWellFormed_eq_true_iff, hwf]
    simp only [hchk, ↓reduceIte, mem_matchKATEquivProblem_iff, mem_dupFreeNetKATEquivProblem_iff,
      hwf, true_and, MatchKAT.toRawDupFreeNetKAT_wellFormed hwf.1,
      MatchKAT.toRawDupFreeNetKAT_wellFormed hwf.2, MatchKAT.toRawDupFreeNetKAT_toNetKAT]
    exact lem_to_preserves_equiv hwf.1 hwf.2
  · have hchk : (x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width) = false := by
      cases h1 : x.lhs.checkWellFormed x.width <;> cases h2 : x.rhs.checkWellFormed x.width
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨(MatchKAT.checkWellFormed_eq_true_iff ..).mp h1,
          (MatchKAT.checkWellFormed_eq_true_iff ..).mp h2⟩ hwf
    simp only [hchk, Bool.false_eq_true, ↓reduceIte, mem_matchKATEquivProblem_iff,
      mem_dupFreeNetKATEquivProblem_iff]
    constructor
    · intro hx; exact absurd ⟨hx.1, hx.2.1⟩ hwf
    · rintro ⟨_, _, hnk⟩
      have hsound := NetKATEquiv.sound hnk
      have heq := congrFun hsound (PacketHistory.singleton Fin.elim0)
      have hmem : PacketHistory.singleton Fin.elim0 ∈
          evalNetKAT ((RawDupFreeNetKAT.test .one).toNetKAT 0)
            (PacketHistory.singleton Fin.elim0) := by
        simp
      rw [← heq] at hmem
      simp at hmem

/-! ### Polynomial-Time Reduction `⌊·⌋` (`dup`-Free NetKAT → MatchKAT) -/

private theorem matchExpr_top_tokens (n : ℕ) :
    (MatchExpr.top n).tokens =
      List.replicate n (5, 0) ++ (0, 0) :: List.replicate n (3, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [MatchExpr.top_succ, MatchExpr.tokens_concat, MatchExpr.tokens_any, ih,
      List.replicate_succ, List.cons_append, List.append_assoc]
    congr 1
    rw [← List.replicate_succ, List.replicate_succ']

private def topToks (n : ℕ) : List SyntaxTok :=
  List.replicate n (5, 0) ++ (0, 0) :: List.replicate n (3, 0)

private def nkTokToMkToks (n : ℕ) (tok : SyntaxTok) : List SyntaxTok :=
  let tag := tok.1
  let pay := tok.2
  if tag == 0 then [(4, n)]
  else if tag == 1 then topToks n
  else if tag == 2 || tag == 3 then
    let i := min n pay
    (5, 0) :: (5, 0) :: (topToks i ++
      ((if tag == 2 then (1, 0) else (2, 0)) :: topToks (n - 1 - i)))
  else if tag == 4 then [(6, 0)]
  else if tag == 5 then [(7, 0)]
  else if tag == 6 then [(8, 0)]
  else if tag == 7 then [(9, 0)]
  else if tag == 8 then [(10, pay)]
  else if tag == 9 then [(11, pay)]
  else if tag == 10 then [(12, 0)]
  else if tag == 11 then [(13, 0)]
  else if tag == 12 then [(14, 0)]
  else []

private theorem rawNetKATTest_toMatchExpr_tokens {n : ℕ} {b : RawNetKATTest} (hb : b.WellFormed n) :
    (b.toMatchExpr n).tokens = b.tokens.flatMap (nkTokToMkToks n) := by
  induction b with
  | zero => rfl
  | one => simp [nkTokToMkToks, topToks, matchExpr_top_tokens]
  | eq i v =>
    have hmin : min n i = i := Nat.min_eq_right (Nat.le_of_lt hb)
    cases v <;> simp [MatchExpr.bitTest_eq_concat, nkTokToMkToks, topToks,
      matchExpr_top_tokens, hmin, List.append_assoc]
  | add _ _ iha ihb =>
    simp [nkTokToMkToks, iha hb.1, ihb hb.2]
  | mul _ _ iha ihb =>
    simp [nkTokToMkToks, iha hb.1, ihb hb.2]
  | compl _ iha =>
    simp [nkTokToMkToks, iha hb]

private theorem rawDupFreeNetKAT_toMatchKAT_tokens {n : ℕ} {p : RawDupFreeNetKAT}
    (hp : p.WellFormed n) :
    (p.toMatchKAT n).tokens = p.tokens.flatMap (nkTokToMkToks n) := by
  induction p with
  | test b =>
    simp [nkTokToMkToks, rawNetKATTest_toMatchExpr_tokens hp]
  | assign i v =>
    cases v <;> simp [nkTokToMkToks]
  | add _ _ ihp ihq =>
    simp [nkTokToMkToks, ihp hp.1, ihq hp.2]
  | mul _ _ ihp ihq =>
    simp [nkTokToMkToks, ihp hp.1, ihq hp.2]
  | star _ ihp =>
    simp [nkTokToMkToks, ihp hp]

private theorem computableInPolyTime_topToks :
    ComputableInPolyTime topToks encUnary (encList encSyntaxTok) := by
  unfold topToks
  have h1 : ComputableInPolyTime (fun n : ℕ => List.replicate n (5, 0))
      encUnary (encList encSyntaxTok) :=
    ComputableInPolyTime.replicate (encA := encSyntaxTok)
      (ComputableInPolyTime.id') (ComputableInPolyTime.const (5, 0))
  have h2 : ComputableInPolyTime (fun n : ℕ => List.replicate n (3, 0))
      encUnary (encList encSyntaxTok) :=
    ComputableInPolyTime.replicate (encA := encSyntaxTok)
      (ComputableInPolyTime.id') (ComputableInPolyTime.const (3, 0))
  exact (ComputableInPolyTime.listAppend encSyntaxTok).comp
    (h1.prod ((ComputableInPolyTime.cons encSyntaxTok).comp
      ((ComputableInPolyTime.const (0, 0)).prod h2)))

private theorem computableInPolyTime_nkTokToMkToks :
    ComputableInPolyTime (fun p : ℕ × SyntaxTok => nkTokToMkToks p.1 p.2)
      (encPair encUnary encSyntaxTok) (encList encSyntaxTok) := by
  let encIn := encPair encUnary encSyntaxTok
  let Q := ℕ × SyntaxTok
  have hn : ComputableInPolyTime (fun p : Q => p.1) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encSyntaxTok
  have htok : ComputableInPolyTime (fun p : Q => p.2) encIn encSyntaxTok :=
    ComputableInPolyTime.snd encUnary encSyntaxTok
  have hnb : ComputableInPolyTime (fun p : Q => p.1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have htag : ComputableInPolyTime (fun p : Q => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp htok
  have hpay : ComputableInPolyTime (fun p : Q => p.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp htok
  have hmin : ComputableInPolyTime (fun p : Q => min p.1 p.2.2) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hn hpay
  have hrem : ComputableInPolyTime (fun p : Q => p.1 - 1 - min p.1 p.2.2) encIn encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)) hmin
  have htop_n : ComputableInPolyTime (fun p : Q => topToks p.1) encIn (encList encSyntaxTok) :=
    computableInPolyTime_topToks.comp hn
  have htop_i : ComputableInPolyTime (fun p : Q => topToks (min p.1 p.2.2))
      encIn (encList encSyntaxTok) := computableInPolyTime_topToks.comp hmin
  have htop_r : ComputableInPolyTime (fun p : Q => topToks (p.1 - 1 - min p.1 p.2.2))
      encIn (encList encSyntaxTok) := computableInPolyTime_topToks.comp hrem
  have teq : ∀ k : ℕ, ComputableInPolyTime (fun p : Q => p.2.1 == k) encIn encBool :=
    fun k => ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
  have cnil : ComputableInPolyTime (fun _ : Q => ([] : List SyntaxTok))
      encIn (encList encSyntaxTok) := ComputableInPolyTime.const []
  have hbit : ComputableInPolyTime
      (fun p : Q => if p.2.1 == 2 then (1, 0) else (2, 0)) encIn encSyntaxTok :=
    ComputableInPolyTime.ite (teq 2) (ComputableInPolyTime.const (1, 0))
      (ComputableInPolyTime.const (2, 0))
  have hcat_eq : ComputableInPolyTime
      (fun p : Q => (5, 0) :: (5, 0) :: (topToks (min p.1 p.2.2) ++
        ((if p.2.1 == 2 then (1, 0) else (2, 0)) :: topToks (p.1 - 1 - min p.1 p.2.2))))
      encIn (encList encSyntaxTok) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const (5, 0))
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const (5, 0))
        ((ComputableInPolyTime.listAppend encSyntaxTok).comp
          (htop_i.prod (ComputableInPolyTime.cons' hbit htop_r))))
  have h12 := ComputableInPolyTime.ite (teq 12) (ComputableInPolyTime.const [(14, 0)]) cnil
  have h11 := ComputableInPolyTime.ite (teq 11) (ComputableInPolyTime.const [(13, 0)]) h12
  have h10 := ComputableInPolyTime.ite (teq 10) (ComputableInPolyTime.const [(12, 0)]) h11
  have h9 := ComputableInPolyTime.ite (teq 9)
    (ComputableInPolyTime.cons' ((ComputableInPolyTime.const 11).prod hpay) cnil) h10
  have h8 := ComputableInPolyTime.ite (teq 8)
    (ComputableInPolyTime.cons' ((ComputableInPolyTime.const 10).prod hpay) cnil) h9
  have h7 := ComputableInPolyTime.ite (teq 7) (ComputableInPolyTime.const [(9, 0)]) h8
  have h6 := ComputableInPolyTime.ite (teq 6) (ComputableInPolyTime.const [(8, 0)]) h7
  have h5 := ComputableInPolyTime.ite (teq 5) (ComputableInPolyTime.const [(7, 0)]) h6
  have h4 := ComputableInPolyTime.ite (teq 4) (ComputableInPolyTime.const [(6, 0)]) h5
  have h23 := ComputableInPolyTime.ite (ComputableInPolyTime.bool_or' (teq 2) (teq 3)) hcat_eq h4
  have h1 := ComputableInPolyTime.ite (teq 1) htop_n h23
  have h0 := ComputableInPolyTime.ite (teq 0)
    (ComputableInPolyTime.cons' ((ComputableInPolyTime.const 4).prod hnb) cnil) h1
  exact h0.of_enc_eq fun p => by
    unfold nkTokToMkToks
    rfl

/-- Polynomial-time reduction map from `DupFreeNetKATEquivProblem` to `MatchKATEquivProblem`
via `⌊·⌋`. -/
@[expose] def dupFreeNetKATToMatchKATInst (x : DupFreeNetKATInst) : MatchKATInst :=
  if x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width then
    ⟨x.width, x.lhs.toMatchKAT x.width, x.rhs.toMatchKAT x.width⟩
  else
    ⟨0, .bot 0, .top 0⟩

theorem computableInPolyTime_dupFreeNetKATToMatchKATInst :
    ComputableInPolyTime dupFreeNetKATToMatchKATInst encDupFreeNetKATInst encMatchKATInst := by
  have hw := computableInPolyTime_dupFreeNetKATInst_width
  have hlhs := computableInPolyTime_dupFreeNetKATInst_lhs
  have hrhs := computableInPolyTime_dupFreeNetKATInst_rhs
  have hcond : ComputableInPolyTime
      (fun x : DupFreeNetKATInst =>
        x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width)
      encDupFreeNetKATInst encBool :=
    ComputableInPolyTime.bool_and'
      (computableInPolyTime_rawDupFreeNetKAT_checkWellFormed.comp (hw.prod hlhs))
      (computableInPolyTime_rawDupFreeNetKAT_checkWellFormed.comp (hw.prod hrhs))
  have hfl_lhs : ComputableInPolyTime
      (fun x : DupFreeNetKATInst => x.lhs.tokens.flatMap (nkTokToMkToks x.width))
      encDupFreeNetKATInst (encList encSyntaxTok) :=
    ComputableInPolyTime.flatMapWith computableInPolyTime_nkTokToMkToks hw
      (computableInPolyTime_rawDupFreeNetKAT_tokens.comp hlhs)
  have hfl_rhs : ComputableInPolyTime
      (fun x : DupFreeNetKATInst => x.rhs.tokens.flatMap (nkTokToMkToks x.width))
      encDupFreeNetKATInst (encList encSyntaxTok) :=
    ComputableInPolyTime.flatMapWith computableInPolyTime_nkTokToMkToks hw
      (computableInPolyTime_rawDupFreeNetKAT_tokens.comp hrhs)
  have hraw : ComputableInPolyTime
      (fun x : DupFreeNetKATInst =>
        if x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width then
          (x.width, x.lhs.tokens.flatMap (nkTokToMkToks x.width),
            x.rhs.tokens.flatMap (nkTokToMkToks x.width))
        else (0, (MatchKAT.bot 0).tokens, (MatchKAT.top 0).tokens))
      encDupFreeNetKATInst
      (encPair encUnary (encPair (encList encSyntaxTok) (encList encSyntaxTok))) :=
    ComputableInPolyTime.ite hcond (hw.prod (hfl_lhs.prod hfl_rhs))
      (ComputableInPolyTime.const (0, (MatchKAT.bot 0).tokens, (MatchKAT.top 0).tokens))
  refine hraw.of_enc_eq fun x => ?_
  unfold dupFreeNetKATToMatchKATInst
  by_cases hwf : x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width
  · have hchk : (x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width) = true := by
      simp [RawDupFreeNetKAT.checkWellFormed_eq_true_iff, hwf]
    simp only [hchk, ↓reduceIte, encMatchKATInst_apply]
    change encPair encUnary (encPair (encList encSyntaxTok) (encList encSyntaxTok))
      (x.width, (x.lhs.toMatchKAT x.width).tokens, (x.rhs.toMatchKAT x.width).tokens) = _
    rw [rawDupFreeNetKAT_toMatchKAT_tokens hwf.1, rawDupFreeNetKAT_toMatchKAT_tokens hwf.2]
  · have hchk : (x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width) = false := by
      cases h1 : x.lhs.checkWellFormed x.width <;> cases h2 : x.rhs.checkWellFormed x.width
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨(RawDupFreeNetKAT.checkWellFormed_eq_true_iff ..).mp h1,
          (RawDupFreeNetKAT.checkWellFormed_eq_true_iff ..).mp h2⟩ hwf
    simp only [hchk, Bool.false_eq_true, ↓reduceIte, encMatchKATInst_apply]
    rfl

/-- `DupFreeNetKATEquivProblem ≤_p MatchKATEquivProblem` via `⌊·⌋`. -/
theorem polyTimeReducible_dupFreeNetKAT_matchKAT :
    PolyTimeReducible encDupFreeNetKATInst encMatchKATInst
      DupFreeNetKATEquivProblem MatchKATEquivProblem := by
  refine ⟨dupFreeNetKATToMatchKATInst, computableInPolyTime_dupFreeNetKATToMatchKATInst,
    fun x => ?_⟩
  unfold dupFreeNetKATToMatchKATInst
  by_cases hwf : x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width
  · have hchk : (x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width) = true := by
      simp [RawDupFreeNetKAT.checkWellFormed_eq_true_iff, hwf]
    have hl_eq := x.lhs.toMatchKAT_eq_binary hwf.1
    have hr_eq := x.rhs.toMatchKAT_eq_binary hwf.2
    have hwf_l : (x.lhs.toMatchKAT x.width).WellFormed x.width :=
      hl_eq ▸ binaryNetKATToMatchKAT_wellFormed x.width (x.lhs.toNetKAT x.width)
    have hwf_r : (x.rhs.toMatchKAT x.width).WellFormed x.width :=
      hr_eq ▸ binaryNetKATToMatchKAT_wellFormed x.width (x.rhs.toNetKAT x.width)
    simp only [hchk, ↓reduceIte, mem_dupFreeNetKATEquivProblem_iff, mem_matchKATEquivProblem_iff,
      hwf, hwf_l, hwf_r, true_and]
    rw [dupFreeNetKAT_sound_and_complete (x.lhs.toNetKAT_isDupFree x.width)
        (x.rhs.toNetKAT_isDupFree x.width),
      evalNetKAT_dupFree_eq_iff_hdSet (x.lhs.toNetKAT_isDupFree x.width)
        (x.rhs.toNetKAT_isDupFree x.width),
      thm_soundness_and_completeness hwf_l hwf_r, hl_eq, hr_eq]
    constructor
    · intro hhd
      funext P
      rw [evalMatchKAT_eq_biUnion, evalMatchKAT_eq_biUnion]
      exact Set.iUnion_congr fun π => Set.iUnion_congr fun _ => by
        change evalMatchKAT x.width _ {(PacketHistory.singleton π).head} =
          evalMatchKAT x.width _ {(PacketHistory.singleton π).head}
        rw [← thm_netkat_to_matchkat_binary, ← thm_netkat_to_matchkat_binary]
        exact hhd (PacketHistory.singleton π)
    · intro hev h
      rw [thm_netkat_to_matchkat_binary, thm_netkat_to_matchkat_binary, hev]
  · have hchk : (x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width) = false := by
      cases h1 : x.lhs.checkWellFormed x.width <;> cases h2 : x.rhs.checkWellFormed x.width
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨(RawDupFreeNetKAT.checkWellFormed_eq_true_iff ..).mp h1,
          (RawDupFreeNetKAT.checkWellFormed_eq_true_iff ..).mp h2⟩ hwf
    simp only [hchk, Bool.false_eq_true, ↓reduceIte, mem_dupFreeNetKATEquivProblem_iff,
      mem_matchKATEquivProblem_iff]
    constructor
    · intro hx; exact absurd ⟨hx.1, hx.2.1⟩ hwf
    · rintro ⟨_, _, hmk⟩
      have hsound := MatchKATEquiv.sound hmk
      have heq := congrFun hsound {Fin.elim0}
      have hmem : Fin.elim0 ∈ evalMatchKAT 0 (.top 0) {Fin.elim0} := by simp
      rw [← heq] at hmem
      simp at hmem

end Papers.arxiv_2102_07374
