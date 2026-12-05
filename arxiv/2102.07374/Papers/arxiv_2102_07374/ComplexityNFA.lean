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

public import Papers.arxiv_2102_07374.ComplexityReductions
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Thompson NFA Compilation for `dup`-Free NetKAT

This module implements and verifies the bottom-up Thompson NFA compiler used to place `dup`-free
binary NetKAT equivalence (and hence MatchKAT equivalence) in `PSPACE` (`main.tex:808-829` of
Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action*, `arXiv:2102.07374`).

## Main definitions

* `Papers.«arxiv-2102.07374».evalTestToks`: polynomial-time stack evaluator for prefix-encoded
  `RawNetKATTest` tokens on raw bit-string packets.
* `Papers.«arxiv-2102.07374».setBit`: polynomial-time single-bit packet update.
* `Papers.«arxiv-2102.07374».NFAEdge`, `Papers.«arxiv-2102.07374».NFAData`,
  `Papers.«arxiv-2102.07374».compileNFA`: bottom-up Thompson NFA compiler.
* `Papers.«arxiv-2102.07374».NFAStep`: single-step NFA transition relation on `(node, packet)`.

## Main results

* `Papers.«arxiv-2102.07374».computableInPolyTime_evalTestToks`: polynomial-time test evaluation.
* `Papers.«arxiv-2102.07374».computableInPolyTime_setBit`: polynomial-time single-bit update.
* `Papers.«arxiv-2102.07374».computableInPolyTime_compileNFA`: polynomial-time NFA compilation.
* `Papers.«arxiv-2102.07374».compileNFA_spec`: compiled NFA reachability coincides with
  `MatchKAT.rel` on well-formed `RawDupFreeNetKAT` terms.
-/

public section

namespace Papers.arxiv_2102_07374

open _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Bit-Vector Evaluation of `RawNetKATTest` and Single-Bit Updates -/

/-- Recursive Boolean evaluation of a `RawNetKATTest` on a raw bit-list packet. -/
@[expose] def evalTestBits (pkt : List Bool) : RawNetKATTest → Bool
  | .zero => false
  | .one => true
  | .eq i v => pkt.getD i false == v
  | .add a b => evalTestBits pkt a || evalTestBits pkt b
  | .mul a b => evalTestBits pkt a && evalTestBits pkt b
  | .compl a => !evalTestBits pkt a

theorem evalTestBits_ofFn {n : ℕ} {b : RawNetKATTest} (hb : b.WellFormed n)
    (π : Packet n) : evalTestBits (List.ofFn π) b = true ↔ evalNetKATTest (b.toNetKATTest n) π := by
  induction b with
  | zero => simp [evalTestBits]
  | one => simp [evalTestBits]
  | eq i v =>
    have hi : i < n := hb
    simp only [evalTestBits, RawNetKATTest.toNetKATTest_eq, hi, ↓reduceDIte, evalNetKATTest_eq,
      beq_iff_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  | add _ _ iha ihb =>
    simp [evalTestBits, iha hb.1, ihb hb.2]
  | mul _ _ iha ihb =>
    simp [evalTestBits, iha hb.1, ihb hb.2]
  | compl _ iha =>
    simp [evalTestBits, ← iha hb]

private def evalTestStep (pkt : List Bool) (stk : List Bool) (tok : SyntaxTok) : List Bool :=
  let tag := tok.1
  let pay := tok.2
  if tag == 0 then false :: stk
  else if tag == 1 then true :: stk
  else if tag == 2 then (!(pkt.getD pay false)) :: stk
  else if tag == 3 then pkt.getD pay false :: stk
  else if tag == 4 then (stk.headD false || stk.tail.headD false) :: stk.tail.tail
  else if tag == 5 then (stk.headD false && stk.tail.headD false) :: stk.tail.tail
  else if tag == 6 then (!stk.headD false) :: stk.tail
  else stk

/-- Stack-based evaluator for a prefix-encoded `RawNetKATTest` token list on a raw packet. -/
def evalTestToks (pkt : List Bool) (toks : List SyntaxTok) : Bool :=
  (toks.reverse.foldl (evalTestStep pkt) []).headD false

private theorem foldl_evalTestStep (pkt : List Bool) (b : RawNetKATTest) (stk : List Bool) :
    b.tokens.reverse.foldl (evalTestStep pkt) stk = evalTestBits pkt b :: stk := by
  induction b generalizing stk with
  | zero => rfl
  | one => rfl
  | eq i v =>
    cases v
    · simp [evalTestStep, evalTestBits]
    · simp [evalTestStep, evalTestBits]
  | add a b iha ihb =>
    simp only [RawNetKATTest.tokens_add, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihb, iha, evalTestStep, evalTestBits]
    rfl
  | mul a b iha ihb =>
    simp only [RawNetKATTest.tokens_mul, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihb, iha, evalTestStep, evalTestBits]
    rfl
  | compl a iha =>
    simp only [RawNetKATTest.tokens_compl, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, iha, evalTestStep, evalTestBits]
    rfl

theorem evalTestToks_tokens (pkt : List Bool) (b : RawNetKATTest) :
    evalTestToks pkt b.tokens = evalTestBits pkt b := by
  unfold evalTestToks
  rw [foldl_evalTestStep]
  rfl

private theorem computableInPolyTime_evalTestStep :
    ComputableInPolyTime (fun q : (List Bool × List Bool) × SyntaxTok =>
      evalTestStep q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encBits) encSyntaxTok) encBits := by
  let encIn := encPair (encPair encBits encBits) encSyntaxTok
  let Q := (List Bool × List Bool) × SyntaxTok
  have h1 : ComputableInPolyTime (fun q : Q => q.1) encIn (encPair encBits encBits) :=
    ComputableInPolyTime.fst (encPair encBits encBits) encSyntaxTok
  have h2 : ComputableInPolyTime (fun q : Q => q.2) encIn encSyntaxTok :=
    ComputableInPolyTime.snd (encPair encBits encBits) encSyntaxTok
  have hpkt : ComputableInPolyTime (fun q : Q => q.1.1) encIn encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp h1
  have hstk : ComputableInPolyTime (fun q : Q => q.1.2) encIn encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp h1
  have htag : ComputableInPolyTime (fun q : Q => q.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp h2
  have hpay : ComputableInPolyTime (fun q : Q => q.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp h2
  have htail : ComputableInPolyTime (fun q : Q => q.1.2.tail) encIn encBits :=
    (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hstk
  have htt : ComputableInPolyTime (fun q : Q => q.1.2.tail.tail) encIn encBits :=
    (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp htail
  have ha : ComputableInPolyTime (fun q : Q => q.1.2.headD false) encIn encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hstk
  have hb : ComputableInPolyTime (fun q : Q => q.1.2.tail.headD false) encIn encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp htail
  have hget : ComputableInPolyTime (fun q : Q => q.1.1.getD q.2.2 false) encIn encBool :=
    ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encBits) false hpkt hpay
  have teq : ∀ k : ℕ, ComputableInPolyTime (fun q : Q => q.2.1 == k) encIn encBool :=
    fun k => ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
  have mkCons : ∀ {f : Q → Bool} {g : Q → List Bool},
      ComputableInPolyTime f encIn encBool → ComputableInPolyTime g encIn encBits →
      ComputableInPolyTime (fun q : Q => f q :: g q) encIn encBits :=
    fun hf hg => ComputableInPolyTime.bitsCons hf hg
  have h6 := ComputableInPolyTime.ite (teq 6)
    (mkCons (ComputableInPolyTime.bool_not.comp ha) htail) hstk
  have h5 := ComputableInPolyTime.ite (teq 5)
    (mkCons (ComputableInPolyTime.bool_and' ha hb) htt) h6
  have h4 := ComputableInPolyTime.ite (teq 4)
    (mkCons (ComputableInPolyTime.bool_or' ha hb) htt) h5
  have h3 := ComputableInPolyTime.ite (teq 3) (mkCons hget hstk) h4
  have h2' := ComputableInPolyTime.ite (teq 2)
    (mkCons (ComputableInPolyTime.bool_not.comp hget) hstk) h3
  have h1' := ComputableInPolyTime.ite (teq 1) (mkCons (ComputableInPolyTime.const true) hstk) h2'
  have h0 := ComputableInPolyTime.ite (teq 0) (mkCons (ComputableInPolyTime.const false) hstk) h1'
  exact h0.of_enc_eq fun _ => rfl

theorem computableInPolyTime_evalTestToks :
    ComputableInPolyTime (fun p : List Bool × List SyntaxTok => evalTestToks p.1 p.2)
      (encPair encBits (encList encSyntaxTok)) encBool := by
  have hlist : ComputableInPolyTime (fun p : List Bool × List SyntaxTok => p.2.reverse)
      (encPair encBits (encList encSyntaxTok)) (encList encSyntaxTok) :=
    (ComputableInPolyTime.listReverse encSyntaxTok).comp (ComputableInPolyTime.snd _ _)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encPair encBits (encList encSyntaxTok)) (encA := encSyntaxTok) (encB := encBits)
    (encL := encList encSyntaxTok) (encP := encBits)
    (ComputableInPolyTime.fst encBits (encList encSyntaxTok)) hlist
    (ComputableInPolyTime.const []) computableInPolyTime_evalTestStep
    (growth := fun _ => 1) (PolyBounded.const 1)
    (by
      intro p stk tok
      have htl : stk.tail.length ≤ stk.length := by cases stk <;> simp
      have htt : stk.tail.tail.length ≤ stk.length := by
        cases stk with
        | nil => simp
        | cons _ t => cases t with | nil => simp | cons _ _ => simp; omega
      simp only [encBits_apply]
      unfold evalTestStep
      dsimp only
      by_cases c0 : (tok.1 == 0) = true; · rw [ite_eq_left c0]; simp only [List.length_cons]; omega
      rw [ite_eq_right c0]
      by_cases c1 : (tok.1 == 1) = true; · rw [ite_eq_left c1]; simp only [List.length_cons]; omega
      rw [ite_eq_right c1]
      by_cases c2 : (tok.1 == 2) = true; · rw [ite_eq_left c2]; simp only [List.length_cons]; omega
      rw [ite_eq_right c2]
      by_cases c3 : (tok.1 == 3) = true; · rw [ite_eq_left c3]; simp only [List.length_cons]; omega
      rw [ite_eq_right c3]
      by_cases c4 : (tok.1 == 4) = true; · rw [ite_eq_left c4]; simp only [List.length_cons]; omega
      rw [ite_eq_right c4]
      by_cases c5 : (tok.1 == 5) = true; · rw [ite_eq_left c5]; simp only [List.length_cons]; omega
      rw [ite_eq_right c5]
      by_cases c6 : (tok.1 == 6) = true; · rw [ite_eq_left c6]; simp only [List.length_cons]; omega
      rw [ite_eq_right c6]
      omega)
  exact (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hfold

/-- Overwrite bit `i` of `pkt` with `b` (no-op when `i ≥ pkt.length`). -/
@[expose] def setBit (pkt : List Bool) (i : ℕ) (b : Bool) : List Bool :=
  (pkt.zip (List.range pkt.length)).map fun p => if p.2 == min pkt.length i then b else p.1

theorem setBit_ofFn (n i : ℕ) (b : Bool) (π : Packet n) :
    setBit (List.ofFn π) i b =
      List.ofFn (if h : i < n then Function.update π ⟨i, h⟩ b else π) := by
  apply List.ext_getElem (by simp [setBit])
  intro j hj _
  have hj' : j < n := by simpa [setBit] using hj
  simp only [setBit, List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.getElem_range,
    List.length_ofFn, beq_iff_eq]
  split_ifs with h1 h2 h2
  · have hmin : min n i = i := Nat.min_eq_right (Nat.le_of_lt h2)
    rw [hmin] at h1
    have heq : (⟨j, hj'⟩ : Fin n) = ⟨i, h2⟩ := Fin.ext h1
    simp [heq]
  · have hmin : min n i = n := Nat.min_eq_left (Nat.le_of_not_lt h2)
    omega
  · have hmin : min n i = i := Nat.min_eq_right (Nat.le_of_lt h2)
    rw [hmin] at h1
    have hne : (⟨j, hj'⟩ : Fin n) ≠ ⟨i, h2⟩ := fun heq => h1 (congrArg Fin.val heq)
    simp [Function.update_of_ne hne]
  · rfl

theorem computableInPolyTime_setBit (b : Bool) :
    ComputableInPolyTime (fun q : List Bool × ℕ => setBit q.1 q.2 b)
      (encPair encBits encNat) encBits := by
  let encIn := encPair encBits encNat
  have hpkt := ComputableInPolyTime.fst encBits encNat
  have hidx := ComputableInPolyTime.snd encBits encNat
  have hlist : ComputableInPolyTime (fun q : List Bool × ℕ => q.1) encIn (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp hpkt
  have hlen : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.length) encIn encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp hpkt
  have hzip : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.zip (List.range q.1.length))
      encIn (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zip encBool encUnary).comp
      (hlist.prod (ComputableInPolyTime.range.comp hlen))
  have hbody : ComputableInPolyTime
      (fun r : (List Bool × ℕ) × (Bool × ℕ) =>
        if r.2.2 == min r.1.1.length r.1.2 then b else r.2.1)
      (encPair encIn (encPair encBool encUnary)) encBool := by
    have hr1 := ComputableInPolyTime.fst encIn (encPair encBool encUnary)
    have hr2 := ComputableInPolyTime.snd encIn (encPair encBool encUnary)
    have hmin := ComputableInPolyTime.binary_min_unary' (hlen.comp hr1) (hidx.comp hr1)
    have hj := (ComputableInPolyTime.snd encBool encUnary).comp hr2
    have hbit := (ComputableInPolyTime.fst encBool encUnary).comp hr2
    exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hj hmin)
      (ComputableInPolyTime.const b) hbit
  exact ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput hzip hbody)

/-! ### Bottom-Up Thompson NFA Compiler -/

/-- NFA edge `((src, dst), (kind, (pay, testToks)))`:
`kind = 0` epsilon, `1` test, `2` assign `false`, `3` assign `true`. -/
abbrev NFAEdge : Type := (ℕ × ℕ) × (ℕ × (ℕ × List SyntaxTok))

/-- Bit-string encoding of a single NFA edge. -/
abbrev encNFAEdge : NFAEdge ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair encUnary (encPair encNat (encList encSyntaxTok)))

/-- Compiled Thompson NFA `(numNodes, start, finish, edges)`. -/
abbrev NFAData : Type := ℕ × ℕ × ℕ × List NFAEdge

/-- Bit-string encoding of a compiled Thompson NFA. -/
abbrev encNFAData : NFAData ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encList encNFAEdge)))

private abbrev CompState : Type :=
  (ℕ × List (List SyntaxTok)) × (List (ℕ × ℕ) × List NFAEdge)

private abbrev encCompState : CompState ↪ List Bool :=
  encPair (encPair encUnary (encList (encList encSyntaxTok)))
    (encPair (encList (encPair encUnary encUnary)) (encList encNFAEdge))

private def compStepKAT (st : CompState) (tok : SyntaxTok) : CompState :=
  let m := st.1.1
  let tstk := st.1.2
  let nstk := st.2.1
  let edges := st.2.2
  let tag := tok.1
  let pay := tok.2
  if tag == 7 then
    let ts := tstk.headD []
    ((m + 2, tstk.tail), ((m, m + 1) :: nstk, ((m, m + 1), (1, (0, ts))) :: edges))
  else if tag == 8 then
    ((m + 2, tstk), ((m, m + 1) :: nstk, ((m, m + 1), (2, (pay, []))) :: edges))
  else if tag == 9 then
    ((m + 2, tstk), ((m, m + 1) :: nstk, ((m, m + 1), (3, (pay, []))) :: edges))
  else if tag == 10 then
    let a := nstk.headD (0, 0)
    let b := nstk.tail.headD (0, 0)
    ((m + 2, tstk), ((m, m + 1) :: nstk.tail.tail,
      ((m, a.1), (0, (0, []))) :: ((m, b.1), (0, (0, []))) ::
      ((a.2, m + 1), (0, (0, []))) :: ((b.2, m + 1), (0, (0, []))) :: edges))
  else if tag == 11 then
    let a := nstk.headD (0, 0)
    let b := nstk.tail.headD (0, 0)
    ((m, tstk), ((a.1, b.2) :: nstk.tail.tail, ((a.2, b.1), (0, (0, []))) :: edges))
  else if tag == 12 then
    let a := nstk.headD (0, 0)
    ((m + 2, tstk), ((m, m + 1) :: nstk.tail,
      ((m, a.1), (0, (0, []))) :: ((m, m + 1), (0, (0, []))) ::
      ((a.2, a.1), (0, (0, []))) :: ((a.2, m + 1), (0, (0, []))) :: edges))
  else st

private def compStep (st : CompState) (tok : SyntaxTok) : CompState :=
  let m := st.1.1
  let tstk := st.1.2
  let rest := st.2
  let tag := tok.1
  let pay := tok.2
  if tag == 0 then ((m, [(0, 0)] :: tstk), rest)
  else if tag == 1 then ((m, [(1, 0)] :: tstk), rest)
  else if tag == 2 then ((m, [(2, pay)] :: tstk), rest)
  else if tag == 3 then ((m, [(3, pay)] :: tstk), rest)
  else if tag == 4 then
    let a := tstk.headD []
    let b := tstk.tail.headD []
    ((m, ((4, 0) :: (a ++ b)) :: tstk.tail.tail), rest)
  else if tag == 5 then
    let a := tstk.headD []
    let b := tstk.tail.headD []
    ((m, ((5, 0) :: (a ++ b)) :: tstk.tail.tail), rest)
  else if tag == 6 then
    let a := tstk.headD []
    ((m, ((6, 0) :: a) :: tstk.tail), rest)
  else compStepKAT st tok

/-- Compile a `RawDupFreeNetKAT` term into a Thompson NFA `(numNodes, start, finish, edges)`. -/
def compileNFA (p : RawDupFreeNetKAT) : NFAData :=
  let st := p.tokens.reverse.foldl compStep ((0, []), ([], []))
  let pair := st.2.1.headD (0, 0)
  (st.1.1, pair.1, pair.2, st.2.2)

private theorem computableInPolyTime_compStepKAT :
    ComputableInPolyTime (fun q : CompState × SyntaxTok => compStepKAT q.1 q.2)
      (encPair encCompState encSyntaxTok) encCompState := by
  let encIn := encPair encCompState encSyntaxTok
  let encT := encList encSyntaxTok
  let encP := encPair encUnary encUnary
  let Q := CompState × SyntaxTok
  have hst : ComputableInPolyTime (fun q : Q => q.1) encIn encCompState :=
    ComputableInPolyTime.fst encCompState encSyntaxTok
  have htok : ComputableInPolyTime (fun q : Q => q.2) encIn encSyntaxTok :=
    ComputableInPolyTime.snd encCompState encSyntaxTok
  have htag : ComputableInPolyTime (fun q : Q => q.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp htok
  have hpay : ComputableInPolyTime (fun q : Q => q.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp htok
  have h1 : ComputableInPolyTime (fun q : Q => q.1.1) encIn (encPair encUnary (encList encT)) :=
    (ComputableInPolyTime.fst _ _).comp hst
  have h2 : ComputableInPolyTime (fun q : Q => q.1.2) encIn
      (encPair (encList encP) (encList encNFAEdge)) := (ComputableInPolyTime.snd _ _).comp hst
  have hm : ComputableInPolyTime (fun q : Q => q.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp h1
  have hm1 : ComputableInPolyTime (fun q : Q => q.1.1.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
  have hm2 : ComputableInPolyTime (fun q : Q => q.1.1.1 + 2) encIn encUnary :=
    ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2)
  have htstk : ComputableInPolyTime (fun q : Q => q.1.1.2) encIn (encList encT) :=
    (ComputableInPolyTime.snd _ _).comp h1
  have hts : ComputableInPolyTime (fun q : Q => q.1.1.2.headD []) encIn encT :=
    (ComputableInPolyTime.headD (encA := encT) (encL := encList encT) []).comp htstk
  have httl : ComputableInPolyTime (fun q : Q => q.1.1.2.tail) encIn (encList encT) :=
    (ComputableInPolyTime.tail (encA := encT) (encL := encList encT)).comp htstk
  have hnstk : ComputableInPolyTime (fun q : Q => q.1.2.1) encIn (encList encP) :=
    (ComputableInPolyTime.fst _ _).comp h2
  have hedges : ComputableInPolyTime (fun q : Q => q.1.2.2) encIn (encList encNFAEdge) :=
    (ComputableInPolyTime.snd _ _).comp h2
  have hntl : ComputableInPolyTime (fun q : Q => q.1.2.1.tail) encIn (encList encP) :=
    (ComputableInPolyTime.tail (encA := encP) (encL := encList encP)).comp hnstk
  have hntt : ComputableInPolyTime (fun q : Q => q.1.2.1.tail.tail) encIn (encList encP) :=
    (ComputableInPolyTime.tail (encA := encP) (encL := encList encP)).comp hntl
  have ha : ComputableInPolyTime (fun q : Q => q.1.2.1.headD (0, 0)) encIn encP :=
    (ComputableInPolyTime.headD (encA := encP) (encL := encList encP) (0, 0)).comp hnstk
  have hb : ComputableInPolyTime (fun q : Q => q.1.2.1.tail.headD (0, 0)) encIn encP :=
    (ComputableInPolyTime.headD (encA := encP) (encL := encList encP) (0, 0)).comp hntl
  have ha1 : ComputableInPolyTime (fun q : Q => (q.1.2.1.headD (0, 0)).1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp ha
  have ha2 : ComputableInPolyTime (fun q : Q => (q.1.2.1.headD (0, 0)).2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp ha
  have hb1 : ComputableInPolyTime (fun q : Q => (q.1.2.1.tail.headD (0, 0)).1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hb
  have hb2 : ComputableInPolyTime (fun q : Q => (q.1.2.1.tail.headD (0, 0)).2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hb
  have teq : ∀ k : ℕ, ComputableInPolyTime (fun q : Q => q.2.1 == k) encIn encBool :=
    fun k => ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
  have consP : ∀ {f : Q → ℕ × ℕ} {g : Q → List (ℕ × ℕ)},
      ComputableInPolyTime f encIn encP → ComputableInPolyTime g encIn (encList encP) →
      ComputableInPolyTime (fun q : Q => f q :: g q) encIn (encList encP) :=
    fun hf hg => ComputableInPolyTime.cons' hf hg
  have consE : ∀ {f : Q → NFAEdge} {g : Q → List NFAEdge},
      ComputableInPolyTime f encIn encNFAEdge →
      ComputableInPolyTime g encIn (encList encNFAEdge) →
      ComputableInPolyTime (fun q : Q => f q :: g q) encIn (encList encNFAEdge) :=
    fun hf hg => ComputableInPolyTime.cons' hf hg
  have epsLabel : ComputableInPolyTime
      (fun _ : Q => (0, (0, ([] : List SyntaxTok)))) encIn
      (encPair encUnary (encPair encNat (encList encSyntaxTok))) :=
    ComputableInPolyTime.const (0, (0, []))
  have mkEps : ∀ {s d : Q → ℕ},
      ComputableInPolyTime s encIn encUnary → ComputableInPolyTime d encIn encUnary →
      ComputableInPolyTime (fun q : Q => ((s q, d q), (0, (0, ([] : List SyntaxTok)))))
        encIn encNFAEdge :=
    fun hs hd => (hs.prod hd).prod epsLabel
  have b12 := ComputableInPolyTime.ite (teq 12)
    ((hm2.prod htstk).prod
      ((consP (hm.prod hm1) hntl).prod
        (consE (mkEps hm ha1) (consE (mkEps hm hm1)
          (consE (mkEps ha2 ha1) (consE (mkEps ha2 hm1) hedges)))))) hst
  have b11 := ComputableInPolyTime.ite (teq 11)
    ((hm.prod htstk).prod
      ((consP (ha1.prod hb2) hntt).prod (consE (mkEps ha2 hb1) hedges))) b12
  have b10 := ComputableInPolyTime.ite (teq 10)
    ((hm2.prod htstk).prod
      ((consP (hm.prod hm1) hntt).prod
        (consE (mkEps hm ha1) (consE (mkEps hm hb1)
          (consE (mkEps ha2 hm1) (consE (mkEps hb2 hm1) hedges)))))) b11
  have b9 := ComputableInPolyTime.ite (teq 9)
    ((hm2.prod htstk).prod
      ((consP (hm.prod hm1) hnstk).prod
        (consE ((hm.prod hm1).prod ((ComputableInPolyTime.const 3).prod
          (hpay.prod (ComputableInPolyTime.const [])))) hedges))) b10
  have b8 := ComputableInPolyTime.ite (teq 8)
    ((hm2.prod htstk).prod
      ((consP (hm.prod hm1) hnstk).prod
        (consE ((hm.prod hm1).prod ((ComputableInPolyTime.const 2).prod
          (hpay.prod (ComputableInPolyTime.const [])))) hedges))) b9
  have b7 := ComputableInPolyTime.ite (teq 7)
    ((hm2.prod httl).prod
      ((consP (hm.prod hm1) hnstk).prod
        (consE ((hm.prod hm1).prod ((ComputableInPolyTime.const 1).prod
          ((ComputableInPolyTime.const 0).prod hts))) hedges))) b8
  exact b7.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_compStep :
    ComputableInPolyTime (fun q : CompState × SyntaxTok => compStep q.1 q.2)
      (encPair encCompState encSyntaxTok) encCompState := by
  let encIn := encPair encCompState encSyntaxTok
  let encT := encList encSyntaxTok
  let encP := encPair encUnary encUnary
  let Q := CompState × SyntaxTok
  have hst : ComputableInPolyTime (fun q : Q => q.1) encIn encCompState :=
    ComputableInPolyTime.fst encCompState encSyntaxTok
  have htok : ComputableInPolyTime (fun q : Q => q.2) encIn encSyntaxTok :=
    ComputableInPolyTime.snd encCompState encSyntaxTok
  have htag : ComputableInPolyTime (fun q : Q => q.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp htok
  have hpay : ComputableInPolyTime (fun q : Q => q.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp htok
  have h1 : ComputableInPolyTime (fun q : Q => q.1.1) encIn (encPair encUnary (encList encT)) :=
    (ComputableInPolyTime.fst _ _).comp hst
  have hrest : ComputableInPolyTime (fun q : Q => q.1.2) encIn
      (encPair (encList encP) (encList encNFAEdge)) := (ComputableInPolyTime.snd _ _).comp hst
  have hm : ComputableInPolyTime (fun q : Q => q.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp h1
  have htstk : ComputableInPolyTime (fun q : Q => q.1.1.2) encIn (encList encT) :=
    (ComputableInPolyTime.snd _ _).comp h1
  have httl : ComputableInPolyTime (fun q : Q => q.1.1.2.tail) encIn (encList encT) :=
    (ComputableInPolyTime.tail (encA := encT) (encL := encList encT)).comp htstk
  have httt : ComputableInPolyTime (fun q : Q => q.1.1.2.tail.tail) encIn (encList encT) :=
    (ComputableInPolyTime.tail (encA := encT) (encL := encList encT)).comp httl
  have ha : ComputableInPolyTime (fun q : Q => q.1.1.2.headD []) encIn encT :=
    (ComputableInPolyTime.headD (encA := encT) (encL := encList encT) []).comp htstk
  have hb : ComputableInPolyTime (fun q : Q => q.1.1.2.tail.headD []) encIn encT :=
    (ComputableInPolyTime.headD (encA := encT) (encL := encList encT) []).comp httl
  have hab : ComputableInPolyTime (fun q : Q => q.1.1.2.headD [] ++ q.1.1.2.tail.headD [])
      encIn encT := (ComputableInPolyTime.listAppend encSyntaxTok).comp (ha.prod hb)
  have teq : ∀ k : ℕ, ComputableInPolyTime (fun q : Q => q.2.1 == k) encIn encBool :=
    fun k => ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const k)
  have consT : ∀ {f : Q → SyntaxTok} {g : Q → List SyntaxTok},
      ComputableInPolyTime f encIn encSyntaxTok → ComputableInPolyTime g encIn encT →
      ComputableInPolyTime (fun q : Q => f q :: g q) encIn encT :=
    fun hf hg => ComputableInPolyTime.cons' hf hg
  have consTS : ∀ {f : Q → List SyntaxTok} {g : Q → List (List SyntaxTok)},
      ComputableInPolyTime f encIn encT → ComputableInPolyTime g encIn (encList encT) →
      ComputableInPolyTime (fun q : Q => f q :: g q) encIn (encList encT) :=
    fun hf hg => ComputableInPolyTime.cons' hf hg
  have cnil : ComputableInPolyTime (fun _ : Q => ([] : List SyntaxTok)) encIn encT :=
    ComputableInPolyTime.const []
  have b6 := ComputableInPolyTime.ite (teq 6)
    ((hm.prod (consTS (consT (ComputableInPolyTime.const (6, 0)) ha) httl)).prod hrest)
    computableInPolyTime_compStepKAT
  have b5 := ComputableInPolyTime.ite (teq 5)
    ((hm.prod (consTS (consT (ComputableInPolyTime.const (5, 0)) hab) httt)).prod hrest) b6
  have b4 := ComputableInPolyTime.ite (teq 4)
    ((hm.prod (consTS (consT (ComputableInPolyTime.const (4, 0)) hab) httt)).prod hrest) b5
  have b3 := ComputableInPolyTime.ite (teq 3)
    ((hm.prod (consTS (consT ((ComputableInPolyTime.const 3).prod hpay) cnil) htstk)).prod hrest)
    b4
  have b2 := ComputableInPolyTime.ite (teq 2)
    ((hm.prod (consTS (consT ((ComputableInPolyTime.const 2).prod hpay) cnil) htstk)).prod hrest)
    b3
  have b1 := ComputableInPolyTime.ite (teq 1)
    ((hm.prod (consTS (ComputableInPolyTime.const [(1, 0)]) htstk)).prod hrest) b2
  have b0 := ComputableInPolyTime.ite (teq 0)
    ((hm.prod (consTS (ComputableInPolyTime.const [(0, 0)]) htstk)).prod hrest) b1
  exact b0.of_enc_eq fun _ => rfl

private def CompInv (L c : ℕ) (st : CompState) : Prop :=
  st.1.1 ≤ 2 * c ∧
  st.1.2.length ≤ c ∧
  (st.1.2.map List.length).sum ≤ c ∧
  st.2.1.length ≤ c ∧
  st.2.2.length ≤ 4 * c ∧
  (st.1.2.map List.length).sum + (st.2.2.map fun e => e.2.2.2.length).sum ≤ c ∧
  (∀ ts ∈ st.1.2, ∀ t ∈ ts, t.1 ≤ 6 ∧ t.2.size ≤ L) ∧
  (∀ q ∈ st.2.1, q.1 ≤ 2 * c ∧ q.2 ≤ 2 * c) ∧
  (∀ e ∈ st.2.2, e.1.1 ≤ 2 * c ∧ e.1.2 ≤ 2 * c ∧ e.2.1 ≤ 3 ∧ e.2.2.1.size ≤ L ∧
    ∀ t ∈ e.2.2.2, t.1 ≤ 6 ∧ t.2.size ≤ L)

private theorem compStep_preserves (L c : ℕ) (st : CompState) (tok : SyntaxTok)
    (hinv : CompInv L c st) (hpay : tok.2.size ≤ L) :
    CompInv L (c + 1) (compStep st tok) := by
  rcases hinv with ⟨hm, htlen, htsum, hnlen, helen, hesum, htv, hnv, hev⟩
  have hts_hd : ∀ t ∈ st.1.2.headD [], t.1 ≤ 6 ∧ t.2.size ≤ L := by
    cases h : st.1.2 with
    | nil => simp
    | cons x xs => exact htv x (h ▸ List.mem_cons_self)
  have hts_tl : ∀ ts ∈ st.1.2.tail, ∀ t ∈ ts, t.1 ≤ 6 ∧ t.2.size ≤ L := by
    intro ts hts
    cases h : st.1.2 with
    | nil => rw [h] at hts; cases hts
    | cons x xs => rw [h] at hts; exact htv ts (h ▸ List.mem_cons_of_mem x hts)
  have hts_tt : ∀ ts ∈ st.1.2.tail.tail, ∀ t ∈ ts, t.1 ≤ 6 ∧ t.2.size ≤ L := by
    intro ts hts
    cases h : st.1.2.tail with
    | nil => rw [h] at hts; cases hts
    | cons x xs => rw [h] at hts; exact hts_tl ts (h ▸ List.mem_cons_of_mem x hts)
  have hts_hd2 : ∀ t ∈ st.1.2.tail.headD [], t.1 ≤ 6 ∧ t.2.size ≤ L := by
    cases h : st.1.2.tail with
    | nil => simp
    | cons x xs => exact hts_tl x (h ▸ List.mem_cons_self)
  have hts_len_tl : st.1.2.tail.length ≤ st.1.2.length := by cases st.1.2 <;> simp
  have hts_len_tt : st.1.2.tail.tail.length ≤ st.1.2.length := by
    cases st.1.2 with
    | nil => simp
    | cons _ t => cases t with | nil => simp | cons _ _ => simp; omega
  have hts_sum1 : (st.1.2.headD []).length + (st.1.2.tail.map List.length).sum ≤
      (st.1.2.map List.length).sum := by cases st.1.2 <;> simp
  have hts_sum2 : (st.1.2.headD []).length + (st.1.2.tail.headD []).length +
      (st.1.2.tail.tail.map List.length).sum ≤ (st.1.2.map List.length).sum := by
    cases st.1.2 with
    | nil => simp
    | cons x t => cases t with | nil => simp | cons y ys => simp [Nat.add_assoc]
  have hn_hd : (st.2.1.headD (0, 0)).1 ≤ 2 * c ∧ (st.2.1.headD (0, 0)).2 ≤ 2 * c := by
    cases h : st.2.1 with
    | nil => simp
    | cons x xs => exact hnv x (h ▸ List.mem_cons_self)
  have hn_tl : ∀ q ∈ st.2.1.tail, q.1 ≤ 2 * c ∧ q.2 ≤ 2 * c := by
    intro q hq
    cases h : st.2.1 with
    | nil => rw [h] at hq; cases hq
    | cons x xs => rw [h] at hq; exact hnv q (h ▸ List.mem_cons_of_mem x hq)
  have hn_tt : ∀ q ∈ st.2.1.tail.tail, q.1 ≤ 2 * c ∧ q.2 ≤ 2 * c := by
    intro q hq
    cases h : st.2.1.tail with
    | nil => rw [h] at hq; cases hq
    | cons x xs => rw [h] at hq; exact hn_tl q (h ▸ List.mem_cons_of_mem x hq)
  have hn_hd2 : (st.2.1.tail.headD (0, 0)).1 ≤ 2 * c ∧ (st.2.1.tail.headD (0, 0)).2 ≤ 2 * c := by
    cases h : st.2.1.tail with
    | nil => simp
    | cons x xs => exact hn_tl x (h ▸ List.mem_cons_self)
  have hn_len_tl : st.2.1.tail.length ≤ st.2.1.length := by cases st.2.1 <;> simp
  have hn_len_tt : st.2.1.tail.tail.length ≤ st.2.1.length := by
    cases st.2.1 with
    | nil => simp
    | cons _ t => cases t with | nil => simp | cons _ _ => simp; omega
  have hnv_up : ∀ q ∈ st.2.1, q.1 ≤ 2 * (c + 1) ∧ q.2 ≤ 2 * (c + 1) :=
    fun q hq => ⟨(hnv q hq).1.trans (by omega), (hnv q hq).2.trans (by omega)⟩
  have hntl_up : ∀ q ∈ st.2.1.tail, q.1 ≤ 2 * (c + 1) ∧ q.2 ≤ 2 * (c + 1) :=
    fun q hq => ⟨(hn_tl q hq).1.trans (by omega), (hn_tl q hq).2.trans (by omega)⟩
  have hntt_up : ∀ q ∈ st.2.1.tail.tail, q.1 ≤ 2 * (c + 1) ∧ q.2 ≤ 2 * (c + 1) :=
    fun q hq => ⟨(hn_tt q hq).1.trans (by omega), (hn_tt q hq).2.trans (by omega)⟩
  have hev_up : ∀ e ∈ st.2.2, e.1.1 ≤ 2 * (c + 1) ∧ e.1.2 ≤ 2 * (c + 1) ∧
      e.2.1 ≤ 3 ∧ e.2.2.1.size ≤ L ∧ ∀ t ∈ e.2.2.2, t.1 ≤ 6 ∧ t.2.size ≤ L :=
    fun e he => ⟨(hev e he).1.trans (by omega), (hev e he).2.1.trans (by omega),
      (hev e he).2.2.1, (hev e he).2.2.2.1, (hev e he).2.2.2.2⟩
  have heps : ∀ u v, u ≤ 2 * (c + 1) → v ≤ 2 * (c + 1) →
      (((u, v), (0, (0, ([] : List SyntaxTok)))) : NFAEdge).1.1 ≤ 2 * (c + 1) ∧
      (((u, v), (0, (0, ([] : List SyntaxTok)))) : NFAEdge).1.2 ≤ 2 * (c + 1) ∧
      (((u, v), (0, (0, ([] : List SyntaxTok)))) : NFAEdge).2.1 ≤ 3 ∧
      (((u, v), (0, (0, ([] : List SyntaxTok)))) : NFAEdge).2.2.1.size ≤ L ∧
      ∀ t ∈ (((u, v), (0, (0, ([] : List SyntaxTok)))) : NFAEdge).2.2.2, t.1 ≤ 6 ∧ t.2.size ≤ L :=
    fun _ _ hu hv => ⟨hu, hv, by dsimp only; omega, by simp, fun _ h => nomatch h⟩
  unfold compStep compStepKAT
  dsimp only
  by_cases c0 : (tok.1 == 0) = true
  · rw [ite_eq_left c0]; unfold CompInv; dsimp only
    refine ⟨by omega, by simp; omega, by simp; omega, by omega, by omega, by simp; omega, ?_,
      hnv_up, hev_up⟩
    intro ts hts t ht
    rcases List.mem_cons.mp hts with rfl | hts'
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by simp⟩
    · exact htv ts hts' t ht
  rw [ite_eq_right c0]
  by_cases c1 : (tok.1 == 1) = true
  · rw [ite_eq_left c1]; unfold CompInv; dsimp only
    refine ⟨by omega, by simp; omega, by simp; omega, by omega, by omega, by simp; omega, ?_,
      hnv_up, hev_up⟩
    intro ts hts t ht
    rcases List.mem_cons.mp hts with rfl | hts'
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by simp⟩
    · exact htv ts hts' t ht
  rw [ite_eq_right c1]
  by_cases c2 : (tok.1 == 2) = true
  · rw [ite_eq_left c2]; unfold CompInv; dsimp only
    refine ⟨by omega, by simp; omega, by simp; omega, by omega, by omega, by simp; omega, ?_,
      hnv_up, hev_up⟩
    intro ts hts t ht
    rcases List.mem_cons.mp hts with rfl | hts'
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, hpay⟩
    · exact htv ts hts' t ht
  rw [ite_eq_right c2]
  by_cases c3 : (tok.1 == 3) = true
  · rw [ite_eq_left c3]; unfold CompInv; dsimp only
    refine ⟨by omega, by simp; omega, by simp; omega, by omega, by omega, by simp; omega, ?_,
      hnv_up, hev_up⟩
    intro ts hts t ht
    rcases List.mem_cons.mp hts with rfl | hts'
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨by omega, hpay⟩
    · exact htv ts hts' t ht
  rw [ite_eq_right c3]
  by_cases c4 : (tok.1 == 4) = true
  · rw [ite_eq_left c4]; unfold CompInv; dsimp only
    refine ⟨by omega, by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append]; omega,
      by omega, by omega,
      by simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append]; omega,
      ?_, hnv_up, hev_up⟩
    intro ts hts t ht
    rcases List.mem_cons.mp hts with rfl | hts'
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨by omega, by simp⟩
      · rcases List.mem_append.mp ht' with h | h
        · exact hts_hd t h
        · exact hts_hd2 t h
    · exact hts_tt ts hts' t ht
  rw [ite_eq_right c4]
  by_cases c5 : (tok.1 == 5) = true
  · rw [ite_eq_left c5]; unfold CompInv; dsimp only
    refine ⟨by omega, by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append]; omega,
      by omega, by omega,
      by simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append]; omega,
      ?_, hnv_up, hev_up⟩
    intro ts hts t ht
    rcases List.mem_cons.mp hts with rfl | hts'
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨by omega, by simp⟩
      · rcases List.mem_append.mp ht' with h | h
        · exact hts_hd t h
        · exact hts_hd2 t h
    · exact hts_tt ts hts' t ht
  rw [ite_eq_right c5]
  by_cases c6 : (tok.1 == 6) = true
  · rw [ite_eq_left c6]; unfold CompInv; dsimp only
    refine ⟨by omega, by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_cons]; omega,
      by omega, by omega,
      by simp only [List.map_cons, List.sum_cons, List.length_cons]; omega,
      ?_, hnv_up, hev_up⟩
    intro ts hts t ht
    rcases List.mem_cons.mp hts with rfl | hts'
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨by omega, by simp⟩
      · exact hts_hd t ht'
    · exact hts_tl ts hts' t ht
  rw [ite_eq_right c6]
  by_cases c7 : (tok.1 == 7) = true
  · rw [ite_eq_left c7]; unfold CompInv; dsimp only
    refine ⟨by omega, by omega, by omega, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons]; omega,
      hts_tl, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by omega, by omega⟩
      · exact hnv_up q hq'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · dsimp only; exact ⟨by omega, by omega, by omega, by simp, hts_hd⟩
      · exact hev_up e he'
  rw [ite_eq_right c7]
  by_cases c8 : (tok.1 == 8) = true
  · rw [ite_eq_left c8]; unfold CompInv; dsimp only
    refine ⟨by omega, by omega, by omega, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_nil]; omega,
      htv, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by omega, by omega⟩
      · exact hnv_up q hq'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · dsimp only; exact ⟨by omega, by omega, by omega, hpay, fun _ h => nomatch h⟩
      · exact hev_up e he'
  rw [ite_eq_right c8]
  by_cases c9 : (tok.1 == 9) = true
  · rw [ite_eq_left c9]; unfold CompInv; dsimp only
    refine ⟨by omega, by omega, by omega, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_nil]; omega,
      htv, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by omega, by omega⟩
      · exact hnv_up q hq'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · dsimp only; exact ⟨by omega, by omega, by omega, hpay, fun _ h => nomatch h⟩
      · exact hev_up e he'
  rw [ite_eq_right c9]
  by_cases c10 : (tok.1 == 10) = true
  · rw [ite_eq_left c10]; unfold CompInv; dsimp only
    refine ⟨by omega, by omega, by omega, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_nil]; omega,
      htv, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by omega, by omega⟩
      · exact hntt_up q hq'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      exact hev_up e he
  rw [ite_eq_right c10]
  by_cases c11 : (tok.1 == 11) = true
  · rw [ite_eq_left c11]; unfold CompInv; dsimp only
    refine ⟨by omega, by omega, by omega, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_nil]; omega,
      htv, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by omega, by omega⟩
      · exact hntt_up q hq'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact heps _ _ (by omega) (by omega)
      · exact hev_up e he'
  rw [ite_eq_right c11]
  by_cases c12 : (tok.1 == 12) = true
  · rw [ite_eq_left c12]; unfold CompInv; dsimp only
    refine ⟨by omega, by omega, by omega, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,
      by simp only [List.map_cons, List.sum_cons, List.length_nil]; omega,
      htv, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by omega, by omega⟩
      · exact hntl_up q hq'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      rcases List.mem_cons.mp he with rfl | he; · exact heps _ _ (by omega) (by omega)
      exact hev_up e he
  rw [ite_eq_right c12]; unfold CompInv
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, htv, hnv_up, hev_up⟩

private theorem length_encCompState_le (L c : ℕ) (hc : c ≤ L) (st : CompState)
    (hinv : CompInv L c st) :
    (encCompState st).length ≤
      2 * (4 * L + 1 + L * (2 * (L * (2 * (13 + L) + 1)) + 1)) + 1 +
      (2 * (L * (2 * (6 * L + 1) + 1)) + 1 +
        4 * L * (2 * (2 * (6 * L + 1) + 1 + (7 + (2 * L + 1 + L * (2 * (13 + L) + 1)))) + 1)) := by
  rcases hinv with ⟨hm, htlen, htsum, hnlen, helen, hesum, htv, hnv, hev⟩
  have htok_le : ∀ t : SyntaxTok, t.1 ≤ 6 → t.2.size ≤ L → (encSyntaxTok t).length ≤ 13 + L := by
    intro t h1 h2
    have hl : (encSyntaxTok t).length = 2 * (encUnary t.1).length + 1 + (encNat t.2).length :=
      length_encPair ..
    rw [hl, encUnary_apply, List.length_replicate, encNat_apply, Nat.size_eq_bits_len]
    omega
  have hts_list_le : ∀ ts : List SyntaxTok, ts.length ≤ L →
      (∀ t ∈ ts, t.1 ≤ 6 ∧ t.2.size ≤ L) →
      (encList encSyntaxTok ts).length ≤ L * (2 * (13 + L) + 1) := fun ts hlen hts =>
    (length_encList_le encSyntaxTok ts fun t ht => htok_le t (hts t ht).1 (hts t ht).2).trans
      (Nat.mul_le_mul_right _ hlen)
  have htstk_le : (encList (encList encSyntaxTok) st.1.2).length ≤
      L * (2 * (L * (2 * (13 + L) + 1)) + 1) := by
    refine (length_encList_le (encList encSyntaxTok) st.1.2 fun ts hts => ?_).trans
      (Nat.mul_le_mul_right _ (htlen.trans hc))
    have hmem : ts.length ≤ (st.1.2.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨ts, hts, rfl⟩)
    exact hts_list_le ts (hmem.trans (htsum.trans hc)) (htv ts hts)
  have hnstk_le : (encList (encPair encUnary encUnary) st.2.1).length ≤
      L * (2 * (6 * L + 1) + 1) := by
    refine (length_encList_le (encPair encUnary encUnary) st.2.1 fun q hq => ?_).trans
      (Nat.mul_le_mul_right _ (hnlen.trans hc))
    have hql : (encPair encUnary encUnary q).length =
        2 * (encUnary q.1).length + 1 + (encUnary q.2).length := length_encPair ..
    rw [hql, encUnary_apply, encUnary_apply, List.length_replicate, List.length_replicate]
    have := hnv q hq
    omega
  have hedges_le : (encList encNFAEdge st.2.2).length ≤
      4 * L * (2 * (2 * (6 * L + 1) + 1 +
        (7 + (2 * L + 1 + L * (2 * (13 + L) + 1)))) + 1) := by
    refine (length_encList_le encNFAEdge st.2.2 fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (helen.trans (by omega)))
    have he_inv := hev e he
    have hmem : e.2.2.2.length ≤ (st.2.2.map fun e => e.2.2.2.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
    have htoks := hts_list_le e.2.2.2 (hmem.trans (by omega)) he_inv.2.2.2.2
    have h1 : (encPair encUnary encUnary e.1).length =
        2 * (encUnary e.1.1).length + 1 + (encUnary e.1.2).length := length_encPair ..
    have h2 : (encPair encNat (encList encSyntaxTok) e.2.2).length =
        2 * (encNat e.2.2.1).length + 1 + (encList encSyntaxTok e.2.2.2).length := length_encPair ..
    have h3 : (encPair encUnary (encPair encNat (encList encSyntaxTok)) e.2).length =
        2 * (encUnary e.2.1).length + 1 + (encPair encNat (encList encSyntaxTok) e.2.2).length :=
      length_encPair ..
    have h4 : (encNFAEdge e).length =
        2 * (encPair encUnary encUnary e.1).length + 1 +
          (encPair encUnary (encPair encNat (encList encSyntaxTok)) e.2).length :=
      length_encPair ..
    rw [h4, h1, h3, h2, encUnary_apply, encUnary_apply, encUnary_apply,
      List.length_replicate, List.length_replicate, List.length_replicate,
      encNat_apply, Nat.size_eq_bits_len]
    omega
  have hs1 : (encPair encUnary (encList (encList encSyntaxTok)) st.1).length =
      2 * (encUnary st.1.1).length + 1 + (encList (encList encSyntaxTok) st.1.2).length :=
    length_encPair ..
  have hs2 : (encPair (encList (encPair encUnary encUnary)) (encList encNFAEdge) st.2).length =
      2 * (encList (encPair encUnary encUnary) st.2.1).length + 1 +
        (encList encNFAEdge st.2.2).length := length_encPair ..
  have hs0 : (encCompState st).length =
      2 * (encPair encUnary (encList (encList encSyntaxTok)) st.1).length + 1 +
        (encPair (encList (encPair encUnary encUnary)) (encList encNFAEdge) st.2).length :=
    length_encPair ..
  rw [hs0, hs1, hs2, encUnary_apply, List.length_replicate]
  omega

theorem computableInPolyTime_compileNFA :
    ComputableInPolyTime compileNFA encRawDupFreeNetKAT encNFAData := by
  have hlist : ComputableInPolyTime (fun p : RawDupFreeNetKAT => p.tokens.reverse)
      encRawDupFreeNetKAT (encList encSyntaxTok) :=
    (ComputableInPolyTime.listReverse encSyntaxTok).comp
      computableInPolyTime_rawDupFreeNetKAT_tokens
  let boundFn : ℕ → ℕ := fun L =>
    2 * (4 * L + 1 + L * (2 * (L * (2 * (13 + L) + 1)) + 1)) + 1 +
    (2 * (L * (2 * (6 * L + 1) + 1)) + 1 +
      4 * L * (2 * (2 * (6 * L + 1) + 1 + (7 + (2 * L + 1 + L * (2 * (13 + L) + 1)))) + 1))
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encRawDupFreeNetKAT) (encA := encSyntaxTok) (encB := encCompState)
    (encL := encList encSyntaxTok)
    hlist (ComputableInPolyTime.const ((0, []), ([], []))) computableInPolyTime_compStep
    (fun p consumed st => CompInv (encRawDupFreeNetKAT p).length consumed.length st)
    (fun _ => by simp [CompInv])
    (by
      intro p consumed st tok hpref hinv
      have htok_mem : tok ∈ p.tokens := List.mem_reverse.mp (hpref.subset (by simp))
      have hpay_sz : tok.2.size ≤ (encRawDupFreeNetKAT p).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encSyntaxTok)
          (encL := encList encSyntaxTok) p.tokens tok htok_mem
        have h2 : tok.2.size ≤ (encSyntaxTok tok).length := by
          rw [length_encSyntaxTok]; omega
        exact h2.trans (by simpa only [encRawDupFreeNetKAT_apply] using h1)
      simp only [List.length_append, List.length_singleton]
      exact compStep_preserves (encRawDupFreeNetKAT p).length consumed.length st tok hinv hpay_sz)
    (size := fun p => boundFn (encRawDupFreeNetKAT p).length)
    (PolyBounded.of_polynomiallyBounded
      (size := fun p => (encRawDupFreeNetKAT p).length)
      (bound := boundFn) (by dsimp only [boundFn]; fun_prop))
    (by
      intro p consumed st hpref hinv
      have hclen : consumed.length ≤ (encRawDupFreeNetKAT p).length := by
        have h1 := hpref.length_le
        rw [List.length_reverse] at h1
        exact h1.trans (by
          simpa only [encRawDupFreeNetKAT_apply] using
            SizedListEncoding.length_le (encA := encSyntaxTok) (encL := encList encSyntaxTok)
              p.tokens)
      exact length_encCompState_le (encRawDupFreeNetKAT p).length consumed.length hclen st hinv)
  let encP := encPair encUnary encUnary
  have hm := (ComputableInPolyTime.fst encUnary _).comp
    ((ComputableInPolyTime.fst _ _).comp hfold.1)
  have h2 := (ComputableInPolyTime.snd _ _).comp hfold.1
  have hpair := (ComputableInPolyTime.headD (encA := encP) (encL := encList encP) (0, 0)).comp
    ((ComputableInPolyTime.fst _ _).comp h2)
  have hs := (ComputableInPolyTime.fst encUnary encUnary).comp hpair
  have ht := (ComputableInPolyTime.snd encUnary encUnary).comp hpair
  have hedges := (ComputableInPolyTime.snd _ _).comp h2
  exact (hm.prod (hs.prod (ht.prod hedges))).of_enc_eq fun _ => rfl

/-! ### Semantics of the Compiled Thompson NFA -/

/-- Single-step NFA transition relation on `(node, packet)`. -/
@[expose] def NFAStep (edges : List NFAEdge) (n : ℕ) (a b : ℕ × Packet n) : Prop :=
  ∃ e ∈ edges, e.1.1 = a.1 ∧ e.1.2 = b.1 ∧
    ((e.2.1 = 0 ∧ b.2 = a.2) ∨
     (e.2.1 = 1 ∧ evalTestToks (List.ofFn a.2) e.2.2.2 = true ∧ b.2 = a.2) ∨
     (e.2.1 = 2 ∧ b.2 = if h : e.2.2.1 < n then Function.update a.2 ⟨e.2.2.1, h⟩ false else a.2) ∨
     (e.2.1 = 3 ∧ b.2 = if h : e.2.2.1 < n then Function.update a.2 ⟨e.2.2.1, h⟩ true else a.2))

theorem nfaStep_iff {edges : List NFAEdge} {n : ℕ} {a b : ℕ × Packet n} :
    NFAStep edges n a b ↔
      ∃ e ∈ edges, e.1.1 = a.1 ∧ e.1.2 = b.1 ∧
        ((e.2.1 = 0 ∧ b.2 = a.2) ∨
         (e.2.1 = 1 ∧ evalTestToks (List.ofFn a.2) e.2.2.2 = true ∧ b.2 = a.2) ∨
         (e.2.1 = 2 ∧
           b.2 = if h : e.2.2.1 < n then Function.update a.2 ⟨e.2.2.1, h⟩ false else a.2) ∨
         (e.2.1 = 3 ∧
           b.2 = if h : e.2.2.1 < n then Function.update a.2 ⟨e.2.2.1, h⟩ true else a.2)) :=
  Iff.rfl

private theorem reflTransGen_nfaStep_mono {E₁ E₂ : List NFAEdge} (hsub : ∀ e ∈ E₁, e ∈ E₂)
    {n : ℕ} {x y : ℕ × Packet n} (h : Relation.ReflTransGen (NFAStep E₁ n) x y) :
    Relation.ReflTransGen (NFAStep E₂ n) x y :=
  Relation.ReflTransGen.mono (r := NFAStep E₁ n) (p := NFAStep E₂ n)
    (fun _ _ ⟨e, he, hrest⟩ => ⟨e, hsub e he, hrest⟩) x y h

private theorem reflTransGen_nfaStep_sink {E : List NFAEdge} {n : ℕ}
    {x y : ℕ × Packet n} (hsink : ∀ e ∈ E, e.1.1 ≠ x.1)
    (h : Relation.ReflTransGen (NFAStep E n) x y) : y = x := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ =>
    rcases hstep with ⟨e, he, hsrc, _⟩
    exact absurd hsrc (hsink e he)

private theorem nfaStep_eps_snd {n u v : ℕ} {a b : ℕ × Packet n}
    (hact :
      let e : NFAEdge := ((u, v), (0, (0, [])))
      (e.2.1 = 0 ∧ b.2 = a.2) ∨
      (e.2.1 = 1 ∧ evalTestToks (List.ofFn a.2) e.2.2.2 = true ∧ b.2 = a.2) ∨
      (e.2.1 = 2 ∧
        b.2 = if h : e.2.2.1 < n then Function.update a.2 ⟨e.2.2.1, h⟩ false else a.2) ∨
      (e.2.1 = 3 ∧
        b.2 = if h : e.2.2.1 < n then Function.update a.2 ⟨e.2.2.1, h⟩ true else a.2)) :
    b.2 = a.2 := by
  rcases hact with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | (dsimp at h; omega)

private theorem reflTransGen_nfaStep_closed {E E₁ : List NFAEdge} {lo hi n : ℕ}
    (hclosed : ∀ e ∈ E, lo ≤ e.1.1 → e.1.1 < hi → e ∈ E₁ ∧ lo ≤ e.1.2 ∧ e.1.2 < hi)
    {x y : ℕ × Packet n} (h : Relation.ReflTransGen (NFAStep E n) x y)
    (hx : lo ≤ x.1 ∧ x.1 < hi) :
    Relation.ReflTransGen (NFAStep E₁ n) x y ∧ lo ≤ y.1 ∧ y.1 < hi := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.refl, hx⟩
  | head hstep _ ih =>
    rcases hstep with ⟨e, he, hsrc, hdst, hact⟩
    have hc := hclosed e he (hsrc ▸ hx.1) (hsrc ▸ hx.2)
    have ⟨hrest, hy⟩ := ih ⟨hdst ▸ hc.2.1, hdst ▸ hc.2.2⟩
    exact ⟨.head ⟨e, hc.1, hsrc, hdst, hact⟩ hrest, hy⟩

private theorem foldl_compStep_test (b : RawNetKATTest) (m : ℕ) (tstk : List (List SyntaxTok))
    (nstk : List (ℕ × ℕ)) (E : List NFAEdge) :
    b.tokens.reverse.foldl compStep ((m, tstk), (nstk, E)) =
      ((m, b.tokens :: tstk), (nstk, E)) := by
  induction b generalizing tstk with
  | zero => rfl
  | one => rfl
  | eq i v => cases v <;> rfl
  | add a b iha ihb =>
    simp only [RawNetKATTest.tokens_add, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihb, iha, compStep]
    rfl
  | mul a b iha ihb =>
    simp only [RawNetKATTest.tokens_mul, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ihb, iha, compStep]
    rfl
  | compl a iha =>
    simp only [RawNetKATTest.tokens_compl, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, iha, compStep]
    rfl

private theorem foldl_compStep_netkat (p : RawDupFreeNetKAT) (m : ℕ)
    (tstk : List (List SyntaxTok)) (nstk : List (ℕ × ℕ)) (E : List NFAEdge) :
    ∃ m' s t E_new,
      p.tokens.reverse.foldl compStep ((m, tstk), (nstk, E)) =
        ((m', tstk), ((s, t) :: nstk, E_new ++ E)) ∧
      m ≤ s ∧ s < m' ∧ m ≤ t ∧ t < m' ∧ s ≠ t ∧
      (∀ e ∈ E_new, m ≤ e.1.1 ∧ e.1.1 < m' ∧ m ≤ e.1.2 ∧ e.1.2 < m' ∧
        e.1.2 ≠ s ∧ e.1.1 ≠ t) ∧
      (∀ (n : ℕ), p.WellFormed n → ∀ π π' : Packet n,
        Relation.ReflTransGen (NFAStep E_new n) (s, π) (t, π') ↔
          MatchKAT.rel n (p.toMatchKAT n) π π') := by
  induction p generalizing m tstk nstk E with
  | test b =>
    refine ⟨m + 2, m, m + 1, [((m, m + 1), (1, (0, b.tokens)))], ?_, by omega, by omega, by omega,
      by omega, by omega, ?_, ?_⟩
    · simp only [RawDupFreeNetKAT.tokens_test, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, foldl_compStep_test, compStep, compStepKAT]
      rfl
    · intro e he
      rw [List.mem_singleton] at he; subst he; dsimp only
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro n hwf π π'
      have hrel : MatchKAT.rel n ((RawDupFreeNetKAT.test b).toMatchKAT n) π π' ↔
          π' = π ∧ evalTestToks (List.ofFn π) b.tokens = true := by
        rw [RawDupFreeNetKAT.toMatchKAT_test, MatchKAT.rel_test, evalTestToks_tokens,
          evalTestBits_ofFn hwf, RawNetKATTest.toMatchExpr_eq_binary hwf]
        have hmem := thm_netkat_to_matchkat_binary (n := n) (.test (b.toNetKATTest n))
          (PacketHistory.singleton π)
        have hiff : π ∈ (binaryNetKATTestToMatchExpr n (b.toNetKATTest n)).evalFin n ↔
            evalNetKATTest (b.toNetKATTest n) π := by
          have := Set.ext_iff.mp hmem π
          simp only [binaryNetKATToMatchKAT_test, evalMatchKAT_test, PacketHistory.singleton_head,
            Set.mem_inter_iff, Set.mem_singleton_iff, true_and, mem_hdSet_iff, evalNetKAT_test,
            Set.mem_ofPred_eq] at this
          constructor
          · intro hπ
            rcases this.mpr hπ with ⟨_, ⟨rfl, htest⟩, _⟩
            exact htest
          · intro htest
            exact this.mp ⟨⟨π, []⟩, ⟨rfl, htest⟩, rfl⟩
        rw [hiff]
      rw [hrel]
      constructor
      · intro h
        cases h using Relation.ReflTransGen.head_induction_on with
        | head hstep htail =>
          rcases hstep with ⟨e, he, hsrc, hdst, hact⟩
          rw [List.mem_singleton] at he; subst he
          dsimp only at hsrc hdst hact
          rcases hact with ⟨h0, _⟩ | ⟨_, htest, hpeq⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · omega
          · have hlast := reflTransGen_nfaStep_sink
              (fun e' he' => by rw [List.mem_singleton] at he'; subst he'; dsimp at *; omega) htail
            have hp' := congrArg Prod.snd hlast
            dsimp only at hp'
            exact ⟨hp'.trans hpeq, htest⟩
          · omega
          · omega
      · rintro ⟨rfl, htest⟩
        exact Relation.ReflTransGen.single ⟨((m, m + 1), (1, (0, b.tokens))),
          List.mem_singleton_self _, rfl, rfl, .inr (.inl ⟨rfl, htest, rfl⟩)⟩
  | assign i v =>
    let k := if v then 3 else 2
    refine ⟨m + 2, m, m + 1, [((m, m + 1), (k, (i, [])))], ?_, by omega, by omega, by omega,
      by omega, by omega, ?_, ?_⟩
    · cases v <;> rfl
    · intro e he
      rw [List.mem_singleton] at he; subst he; dsimp only
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro n hwf π π'
      have hi : i < n := hwf
      rw [RawDupFreeNetKAT.toMatchKAT_assign, MatchKAT.rel_assign hi]
      constructor
      · intro h
        cases h using Relation.ReflTransGen.head_induction_on with
        | head hstep htail =>
          rcases hstep with ⟨e, he, _, hdst, hact⟩
          rw [List.mem_singleton] at he; subst he
          dsimp only at hdst hact
          have hlast := reflTransGen_nfaStep_sink
            (fun e' he' => by rw [List.mem_singleton] at he'; subst he'; dsimp at *; omega) htail
          have hp' := congrArg Prod.snd hlast
          dsimp only at hp'
          cases v <;> simp only [k, Bool.false_eq_true, ↓reduceIte] at hact
          · rcases hact with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hupd⟩ | ⟨h3, _⟩
            · omega
            · omega
            · simp only [hi, ↓reduceDIte] at hupd; exact hp'.trans hupd
            · omega
          · rcases hact with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hupd⟩
            · omega
            · omega
            · omega
            · simp only [hi, ↓reduceDIte] at hupd; exact hp'.trans hupd
      · rintro rfl
        cases v
        · exact Relation.ReflTransGen.single ⟨((m, m + 1), (2, (i, []))),
            List.mem_singleton_self _, rfl, rfl, .inr (.inr (.inl ⟨rfl, by simp [hi]⟩))⟩
        · exact Relation.ReflTransGen.single ⟨((m, m + 1), (3, (i, []))),
            List.mem_singleton_self _, rfl, rfl, .inr (.inr (.inr ⟨rfl, by simp [hi]⟩))⟩
  | add p q ihp ihq =>
    obtain ⟨m₁, s₂, t₂, E₂, hfold₂, hs₂lo, hs₂hi, ht₂lo, ht₂hi, hne₂, hE₂, hsem₂⟩ :=
      ihq m tstk nstk E
    obtain ⟨m₂, s₁, t₁, E₁, hfold₁, hs₁lo, hs₁hi, ht₁lo, ht₁hi, hne₁, hE₁, hsem₁⟩ :=
      ihp m₁ tstk ((s₂, t₂) :: nstk) (E₂ ++ E)
    let E_add : List NFAEdge :=
      ((m₂, s₁), (0, (0, []))) :: ((m₂, s₂), (0, (0, []))) ::
      ((t₁, m₂ + 1), (0, (0, []))) :: ((t₂, m₂ + 1), (0, (0, []))) :: (E₁ ++ E₂)
    refine ⟨m₂ + 2, m₂, m₂ + 1, E_add, ?_, by omega, by omega, by omega, by omega, by omega,
      ?_, ?_⟩
    · simp only [RawDupFreeNetKAT.tokens_add, List.reverse_cons, List.reverse_append,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hfold₂, hfold₁, compStep, compStepKAT]
      simp only [E_add, List.cons_append, List.append_assoc]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_append.mp he with he1 | he2
      · have := hE₁ e he1; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := hE₂ e he2; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro n hwf π π'
      rw [RawDupFreeNetKAT.toMatchKAT_add, MatchKAT.rel_add]
      have hsink_t : ∀ e ∈ E_add, e.1.1 ≠ m₂ + 1 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        rcases List.mem_append.mp he with he1 | he2
        · have := hE₁ e he1; omega
        · have := hE₂ e he2; omega
      constructor
      · intro h
        cases h using Relation.ReflTransGen.head_induction_on with
        | head hstep htail =>
          rcases hstep with ⟨e, he, hsrc, hdst, hact⟩
          have hchoose : (e = ((m₂, s₁), (0, (0, []))) ∨ e = ((m₂, s₂), (0, (0, [])))) := by
            rcases List.mem_cons.mp he with rfl | he; · exact .inl rfl
            rcases List.mem_cons.mp he with rfl | he; · exact .inr rfl
            rcases List.mem_cons.mp he with rfl | he; · dsimp at hsrc; omega
            rcases List.mem_cons.mp he with rfl | he; · dsimp at hsrc; omega
            rcases List.mem_append.mp he with he1 | he2
            · have := hE₁ e he1; omega
            · have := hE₂ e he2; omega
          rcases hchoose with rfl | rfl
          · have hpeq := nfaStep_eps_snd hact
            have hmid : ∀ x, Relation.ReflTransGen (NFAStep E_add n) x (m₂ + 1, π') →
                m₁ ≤ x.1 → x.1 < m₂ → Relation.ReflTransGen (NFAStep E₁ n) x (t₁, π') := by
              intro x hx
              induction hx using Relation.ReflTransGen.head_induction_on with
              | refl => intro _ hlt; omega
              | head hst hrest ihx =>
                intro hlo hhi
                rcases hst with ⟨e', he', hs', hd', ha'⟩
                rcases List.mem_cons.mp he' with rfl | he'; · dsimp at hs'; omega
                rcases List.mem_cons.mp he' with rfl | he'; · dsimp at hs'; omega
                rcases List.mem_cons.mp he' with rfl | he'
                · have hpe := nfaStep_eps_snd ha'
                  dsimp at hs' hd'
                  have hlast := reflTransGen_nfaStep_sink (hd' ▸ hsink_t) hrest
                  have hx_eq := Prod.ext (y := (t₁, π')) hs'.symm
                    ((congrArg Prod.snd hlast).trans hpe).symm
                  rw [hx_eq]
                rcases List.mem_cons.mp he' with rfl | he'; · dsimp at hs'; omega
                rcases List.mem_append.mp he' with he1 | he2
                · have hc := hE₁ e' he1
                  exact .head ⟨e', he1, hs', hd', ha'⟩ (ihx (hd' ▸ hc.2.2.1) (hd' ▸ hc.2.2.2.1))
                · have := hE₂ e' he2; omega
            left
            exact (hsem₁ n hwf.1 π π').mp
              (hmid _ (by rw [Prod.ext (x := (s₁, π)) hdst hpeq.symm]; exact htail) hs₁lo hs₁hi)
          · have hpeq := nfaStep_eps_snd hact
            have hmid : ∀ x, Relation.ReflTransGen (NFAStep E_add n) x (m₂ + 1, π') →
                m ≤ x.1 → x.1 < m₁ → Relation.ReflTransGen (NFAStep E₂ n) x (t₂, π') := by
              intro x hx
              induction hx using Relation.ReflTransGen.head_induction_on with
              | refl => intro _ hlt; omega
              | head hst hrest ihx =>
                intro hlo hhi
                rcases hst with ⟨e', he', hs', hd', ha'⟩
                rcases List.mem_cons.mp he' with rfl | he'; · dsimp at hs'; omega
                rcases List.mem_cons.mp he' with rfl | he'; · dsimp at hs'; omega
                rcases List.mem_cons.mp he' with rfl | he'; · dsimp at hs'; omega
                rcases List.mem_cons.mp he' with rfl | he'
                · have hpe := nfaStep_eps_snd ha'
                  dsimp at hs' hd'
                  have hlast := reflTransGen_nfaStep_sink (hd' ▸ hsink_t) hrest
                  have hx_eq := Prod.ext (y := (t₂, π')) hs'.symm
                    ((congrArg Prod.snd hlast).trans hpe).symm
                  rw [hx_eq]
                rcases List.mem_append.mp he' with he1 | he2
                · have := hE₁ e' he1; omega
                · have hc := hE₂ e' he2
                  exact .head ⟨e', he2, hs', hd', ha'⟩ (ihx (hd' ▸ hc.2.2.1) (hd' ▸ hc.2.2.2.1))
            right
            exact (hsem₂ n hwf.2 π π').mp
              (hmid _ (by rw [Prod.ext (x := (s₂, π)) hdst hpeq.symm]; exact htail) hs₂lo hs₂hi)
      · intro h
        rcases h with hp | hq
        · have hp' := reflTransGen_nfaStep_mono (E₂ := E_add)
            (fun e he => by simp [E_add, he]) ((hsem₁ n hwf.1 π π').mpr hp)
          exact (Relation.ReflTransGen.single ⟨((m₂, s₁), (0, (0, []))), List.mem_cons_self, rfl,
            rfl, .inl ⟨rfl, rfl⟩⟩).trans (hp'.trans (Relation.ReflTransGen.single
            ⟨((t₁, m₂ + 1), (0, (0, []))), by simp [E_add], rfl, rfl, .inl ⟨rfl, rfl⟩⟩))
        · have hq' := reflTransGen_nfaStep_mono (E₂ := E_add)
            (fun e he => by simp [E_add, he]) ((hsem₂ n hwf.2 π π').mpr hq)
          exact (Relation.ReflTransGen.single ⟨((m₂, s₂), (0, (0, []))), by simp [E_add], rfl, rfl,
            .inl ⟨rfl, rfl⟩⟩).trans (hq'.trans (Relation.ReflTransGen.single
            ⟨((t₂, m₂ + 1), (0, (0, []))), by simp [E_add], rfl, rfl, .inl ⟨rfl, rfl⟩⟩))
  | mul p q ihp ihq =>
    obtain ⟨m₁, s₂, t₂, E₂, hfold₂, hs₂lo, hs₂hi, ht₂lo, ht₂hi, hne₂, hE₂, hsem₂⟩ :=
      ihq m tstk nstk E
    obtain ⟨m₂, s₁, t₁, E₁, hfold₁, hs₁lo, hs₁hi, ht₁lo, ht₁hi, hne₁, hE₁, hsem₁⟩ :=
      ihp m₁ tstk ((s₂, t₂) :: nstk) (E₂ ++ E)
    let E_mul : List NFAEdge := ((t₁, s₂), (0, (0, []))) :: (E₁ ++ E₂)
    refine ⟨m₂, s₁, t₂, E_mul, ?_, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · simp only [RawDupFreeNetKAT.tokens_mul, List.reverse_cons, List.reverse_append,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hfold₂, hfold₁, compStep, compStepKAT]
      simp only [E_mul, List.cons_append, List.append_assoc]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_append.mp he with he1 | he2
      · have := hE₁ e he1; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := hE₂ e he2; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro n hwf π π'
      rw [RawDupFreeNetKAT.toMatchKAT_mul, MatchKAT.rel_mul]
      have hq_closed : ∀ e ∈ E_mul, m ≤ e.1.1 → e.1.1 < m₁ → e ∈ E₂ ∧ m ≤ e.1.2 ∧ e.1.2 < m₁ := by
        intro e he hlo hhi
        rcases List.mem_cons.mp he with rfl | he; · dsimp at hlo hhi; omega
        rcases List.mem_append.mp he with he1 | he2
        · have := hE₁ e he1; omega
        · have := hE₂ e he2; exact ⟨he2, this.2.2.1, this.2.2.2.1⟩
      constructor
      · intro h
        have hsplit : ∀ x, Relation.ReflTransGen (NFAStep E_mul n) x (t₂, π') →
            m₁ ≤ x.1 → x.1 < m₂ →
            ∃ σ, Relation.ReflTransGen (NFAStep E₁ n) x (t₁, σ) ∧
              Relation.ReflTransGen (NFAStep E₂ n) (s₂, σ) (t₂, π') := by
          intro x hx
          induction hx using Relation.ReflTransGen.head_induction_on with
          | refl => intro hlo _; omega
          | @head a c hst hrest ihx =>
            intro hlo hhi
            rcases hst with ⟨e, he, hsrc, hdst, hact⟩
            rcases List.mem_cons.mp he with rfl | he
            · have hpe := nfaStep_eps_snd hact
              dsimp at hsrc hdst
              have hq_path := (reflTransGen_nfaStep_closed hq_closed hrest
                ⟨hdst ▸ hs₂lo, hdst ▸ hs₂hi⟩).1
              refine ⟨a.2, by rw [Prod.ext (y := (t₁, a.2)) hsrc.symm rfl], ?_⟩
              rw [Prod.ext (x := (s₂, a.2)) hdst hpe.symm]; exact hq_path
            rcases List.mem_append.mp he with he1 | he2
            · have hc := hE₁ e he1
              obtain ⟨σ, hp1, hq2⟩ := ihx (hdst ▸ hc.2.2.1) (hdst ▸ hc.2.2.2.1)
              exact ⟨σ, .head ⟨e, he1, hsrc, hdst, hact⟩ hp1, hq2⟩
            · have := hE₂ e he2; omega
        obtain ⟨σ, hp1, hq2⟩ := hsplit (s₁, π) h hs₁lo hs₁hi
        exact ⟨σ, (hsem₁ n hwf.1 π σ).mp hp1, (hsem₂ n hwf.2 σ π').mp hq2⟩
      · rintro ⟨σ, hp, hq⟩
        have hp' := reflTransGen_nfaStep_mono (E₂ := E_mul)
          (fun e he => by simp [E_mul, he]) ((hsem₁ n hwf.1 π σ).mpr hp)
        have hq' := reflTransGen_nfaStep_mono (E₂ := E_mul)
          (fun e he => by simp [E_mul, he]) ((hsem₂ n hwf.2 σ π').mpr hq)
        exact hp'.trans ((Relation.ReflTransGen.single ⟨((t₁, s₂), (0, (0, []))),
          List.mem_cons_self, rfl, rfl, .inl ⟨rfl, rfl⟩⟩).trans hq')
  | star p ihp =>
    obtain ⟨m₁, s₁, t₁, E₁, hfold₁, hs₁lo, hs₁hi, ht₁lo, ht₁hi, hne₁, hE₁, hsem₁⟩ :=
      ihp m tstk nstk E
    let E_star : List NFAEdge :=
      ((m₁, s₁), (0, (0, []))) :: ((m₁, m₁ + 1), (0, (0, []))) ::
      ((t₁, s₁), (0, (0, []))) :: ((t₁, m₁ + 1), (0, (0, []))) :: E₁
    refine ⟨m₁ + 2, m₁, m₁ + 1, E_star, ?_, by omega, by omega, by omega, by omega, by omega,
      ?_, ?_⟩
    · simp only [RawDupFreeNetKAT.tokens_star, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hfold₁, compStep, compStepKAT]
      simp only [E_star, List.cons_append]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have := hE₁ e he; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro n hwf π π'
      rw [RawDupFreeNetKAT.toMatchKAT_star, MatchKAT.rel_star]
      have hsink_t : ∀ e ∈ E_star, e.1.1 ≠ m₁ + 1 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        rcases List.mem_cons.mp he with rfl | he; · dsimp; omega
        have := hE₁ e he; omega
      constructor
      · intro h
        have hinner : ∀ x, Relation.ReflTransGen (NFAStep E_star n) x (m₁ + 1, π') →
            m ≤ x.1 → x.1 < m₁ →
            ∃ σ, Relation.ReflTransGen (NFAStep E₁ n) x (t₁, σ) ∧
              Relation.ReflTransGen (MatchKAT.rel n (p.toMatchKAT n)) σ π' := by
          intro x hx
          induction hx using Relation.ReflTransGen.head_induction_on with
          | refl => intro _ hhi; omega
          | @head a c hst hrest ihx =>
            intro hlo hhi
            rcases hst with ⟨e, he, hsrc, hdst, hact⟩
            rcases List.mem_cons.mp he with rfl | he; · dsimp at hsrc; omega
            rcases List.mem_cons.mp he with rfl | he; · dsimp at hsrc; omega
            rcases List.mem_cons.mp he with rfl | he
            · have hpe := nfaStep_eps_snd hact
              dsimp at hsrc hdst
              obtain ⟨σ, h1, h2⟩ := ihx (hdst ▸ hs₁lo) (hdst ▸ hs₁hi)
              rw [← Prod.ext (x := (s₁, a.2)) hdst hpe.symm] at h1
              exact ⟨a.2, by rw [Prod.ext (y := (t₁, a.2)) hsrc.symm rfl],
                .head ((hsem₁ n hwf a.2 σ).mp h1) h2⟩
            rcases List.mem_cons.mp he with rfl | he
            · have hpe := nfaStep_eps_snd hact
              dsimp at hsrc hdst
              have hlast := reflTransGen_nfaStep_sink (hdst ▸ hsink_t) hrest
              have hxeq : a.2 = π' := ((congrArg Prod.snd hlast).trans hpe).symm
              exact ⟨a.2, by rw [Prod.ext (y := (t₁, a.2)) hsrc.symm rfl], hxeq ▸ .refl⟩
            · have hc := hE₁ e he
              obtain ⟨σ, h1, h2⟩ := ihx (hdst ▸ hc.2.2.1) (hdst ▸ hc.2.2.2.1)
              exact ⟨σ, .head ⟨e, he, hsrc, hdst, hact⟩ h1, h2⟩
        cases h using Relation.ReflTransGen.head_induction_on with
        | head hst hrest =>
          rcases hst with ⟨e, he, hsrc, hdst, hact⟩
          rcases List.mem_cons.mp he with rfl | he
          · have hpe := nfaStep_eps_snd hact
            dsimp at hdst
            obtain ⟨σ, h1, h2⟩ := hinner _ hrest (hdst ▸ hs₁lo) (hdst ▸ hs₁hi)
            rw [← Prod.ext (x := (s₁, π)) hdst hpe.symm] at h1
            exact .head ((hsem₁ n hwf π σ).mp h1) h2
          rcases List.mem_cons.mp he with rfl | he
          · have hpe := nfaStep_eps_snd hact
            dsimp at hdst
            have hlast := reflTransGen_nfaStep_sink (hdst ▸ hsink_t) hrest
            have hxeq : π' = π := (congrArg Prod.snd hlast).trans hpe
            exact hxeq ▸ .refl
          rcases List.mem_cons.mp he with rfl | he; · dsimp at hsrc; omega
          rcases List.mem_cons.mp he with rfl | he; · dsimp at hsrc; omega
          have := hE₁ e he; omega
      · intro h
        have hlift : ∀ π₀, Relation.ReflTransGen (MatchKAT.rel n (p.toMatchKAT n)) π₀ π' →
            π₀ = π' ∨ Relation.ReflTransGen (NFAStep E_star n) (s₁, π₀) (m₁ + 1, π') := by
          intro π₀ h0
          induction h0 using Relation.ReflTransGen.head_induction_on with
          | refl => exact .inl rfl
          | head hrel _ ih =>
            have hp_star := reflTransGen_nfaStep_mono (E₂ := E_star)
              (fun e he => by simp [E_star, he]) ((hsem₁ n hwf _ _).mpr hrel)
            rcases ih with rfl | hrest
            · exact .inr (hp_star.trans (Relation.ReflTransGen.single
                ⟨((t₁, m₁ + 1), (0, (0, []))), by simp [E_star], rfl, rfl, .inl ⟨rfl, rfl⟩⟩))
            · exact .inr (hp_star.trans ((Relation.ReflTransGen.single
                ⟨((t₁, s₁), (0, (0, []))), by simp [E_star], rfl, rfl, .inl ⟨rfl, rfl⟩⟩).trans
                hrest))
        rcases hlift π h with rfl | hgo
        · exact Relation.ReflTransGen.single ⟨((m₁, m₁ + 1), (0, (0, []))), by simp [E_star], rfl,
            rfl, .inl ⟨rfl, rfl⟩⟩
        · exact (Relation.ReflTransGen.single ⟨((m₁, s₁), (0, (0, []))), List.mem_cons_self, rfl,
            rfl, .inl ⟨rfl, rfl⟩⟩).trans hgo

/-- Correctness of `compileNFA`: all node IDs lie strictly below `numNodes`, and reachability from
`start` to `finish` matches `MatchKAT.rel` on every well-formed width `n`. -/
theorem compileNFA_spec (p : RawDupFreeNetKAT) :
    let nfa := compileNFA p
    nfa.2.1 < nfa.1 ∧ nfa.2.2.1 < nfa.1 ∧
    (∀ e ∈ nfa.2.2.2, e.1.1 < nfa.1 ∧ e.1.2 < nfa.1) ∧
    (∀ (n : ℕ), p.WellFormed n → ∀ π₁ π₂ : Packet n,
      Relation.ReflTransGen (NFAStep nfa.2.2.2 n) (nfa.2.1, π₁) (nfa.2.2.1, π₂) ↔
        MatchKAT.rel n (p.toMatchKAT n) π₁ π₂) := by
  obtain ⟨m', s, t, E_new, hfold, _, hs_lt, _, ht_lt, _, hE, hsem⟩ :=
    foldl_compStep_netkat p 0 [] [] []
  simp only [List.append_nil] at hfold
  have hcomp : compileNFA p = (m', s, t, E_new) := by
    unfold compileNFA; rw [hfold]; rfl
  rw [hcomp]
  exact ⟨hs_lt, ht_lt, fun e he => ⟨(hE e he).2.1, (hE e he).2.2.2.1⟩, hsem⟩

end Papers.arxiv_2102_07374
