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
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear-Bounded Automaton Reduction to MatchKAT Equivalence

This module formalizes the appendix reduction (`main.tex:927-980`) of
Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action* (`arXiv:2102.07374`):
for a nondeterministic linear-bounded automaton `M = (Q, {0,1}, ⊢, ⊣, δ, s, t, r)` and an input
word `w ∈ {0,1}^n`, we construct the setup expression `α`, transition expression `β`, and decision
expression `γ` over a MatchKAT packet of width `n + (log₂ |Q| + 1) + (log₂ (n + 2) + 1)` and prove
that `M` accepts `w` if and only if `α · β* · γ ≢ ⊥`, with an explicit polynomial AST-size bound.

## Main definitions

* `Papers.«arxiv-2102.07374».LBASymbol`, `Papers.«arxiv-2102.07374».LBADir`,
  `Papers.«arxiv-2102.07374».LBA`: nondeterministic linear-bounded automaton with binary tape
  alphabet `{0, 1}` and end markers `⊢`, `⊣`.
* `Papers.«arxiv-2102.07374».LBAConfig`, `Papers.«arxiv-2102.07374».LBA.Step`,
  `Papers.«arxiv-2102.07374».LBA.Accepts`: configuration space, one-step transition relation, and
  acceptance predicate.
* `Papers.«arxiv-2102.07374».lbaSetup`, `Papers.«arxiv-2102.07374».lbaStep`,
  `Papers.«arxiv-2102.07374».lbaDecision`, `Papers.«arxiv-2102.07374».lbaExpr`: the MatchKAT
  terms `α`, `β`, `γ`, and `α · β* · γ`.

## Main results

* `Papers.«arxiv-2102.07374».lba_accepts_iff_not_equiv_bot`: `M.Accepts w ↔ ¬ MatchKATEquiv N
  (lbaExpr M w) (.bot N)` (`main.tex:973-978`).
* `Papers.«arxiv-2102.07374».lbaExpr_astSize_le`: explicit polynomial bound on the MatchKAT AST
  size of `lbaExpr M w` (`main.tex:979-980`).
-/

public section

namespace Papers.arxiv_2102_07374

/-! ### Linear-Bounded Automaton Model (`main.tex:929-947`) -/

/-- Extended tape alphabet `{0, 1} ∪ {⊢, ⊣}` of a binary linear-bounded automaton. -/
inductive LBASymbol where
  /-- Left end marker `⊢`. -/
  | leftMarker
  /-- Right end marker `⊣`. -/
  | rightMarker
  /-- Interior tape bit `0` or `1`. -/
  | bit (b : Bool)
  deriving @[expose] DecidableEq

/-- Tape head movement direction `{L, R}`. -/
inductive LBADir where
  /-- Move head left by one cell. -/
  | L
  /-- Move head right by one cell. -/
  | R
  deriving @[expose] DecidableEq

/-- Nondeterministic binary linear-bounded automaton `M = (Q, {0, 1}, ⊢, ⊣, δ, s, t, r)`
(`main.tex:929-947`). End markers cannot be overwritten or stepped past, interior cells remain in
`{0, 1}`, and `accept`/`reject` are halting states. -/
@[ext] structure LBA where
  /-- Number of control states `|Q|`. -/
  numStates : ℕ
  /-- Start state `s ∈ Q`. -/
  start : Fin numStates
  /-- Accept state `t ∈ Q`. -/
  accept : Fin numStates
  /-- Reject state `r ∈ Q`. -/
  reject : Fin numStates
  /-- Finite transition relation `δ(q, a)`. -/
  trans : Fin numStates → LBASymbol → List (Fin numStates × LBASymbol × LBADir)
  /-- Left end marker `⊢` is unmodified and forces a right move. -/
  endMarker_left : ∀ q q' sym d, (q', sym, d) ∈ trans q .leftMarker →
    sym = .leftMarker ∧ d = .R
  /-- Right end marker `⊣` is unmodified and forces a left move. -/
  endMarker_right : ∀ q q' sym d, (q', sym, d) ∈ trans q .rightMarker →
    sym = .rightMarker ∧ d = .L
  /-- Interior cells only write symbols from `{0, 1}`. -/
  no_markers_interior : ∀ q b q' sym d, (q', sym, d) ∈ trans q (.bit b) →
    ∃ b', sym = .bit b'
  /-- Accept state has no outgoing transitions. -/
  accept_halting : ∀ sym, trans accept sym = []
  /-- Reject state has no outgoing transitions. -/
  reject_halting : ∀ sym, trans reject sym = []

/-- Configuration of an LBA `M` on an input tape of interior length `n`:
head position `0` is `⊢`, positions `1 .. n` hold `tape`, and position `n + 1` is `⊣`. -/
@[ext] structure LBAConfig (M : LBA) (n : ℕ) where
  /-- Current control state. -/
  state : Fin M.numStates
  /-- Current tape head position in `{0, 1, ..., n + 1}`. -/
  head : Fin (n + 2)
  /-- Contents of the `n` interior tape cells. -/
  tape : Fin n → Bool

/-- Symbol currently under the tape head of configuration `c`. -/
@[expose] def LBAConfig.read {M : LBA} {n : ℕ} (c : LBAConfig M n) : LBASymbol :=
  if h0 : c.head.val = 0 then .leftMarker
  else if h : c.head.val ≤ n then .bit (c.tape ⟨c.head.val - 1, by omega⟩)
  else .rightMarker

theorem LBAConfig.read_eq_bit_of_pos {M : LBA} {n : ℕ} (c : LBAConfig M n)
    (h1 : 1 ≤ c.head.val) (h2 : c.head.val ≤ n) :
    c.read = .bit (c.tape ⟨c.head.val - 1, by omega⟩) := by
  have h0 : c.head.val ≠ 0 := by omega
  simp [LBAConfig.read, h0, h2]

namespace LBA

/-- Next head position when moving in direction `d` from `h`. -/
@[expose] def moveHead {n : ℕ} (h : Fin (n + 2)) : LBADir → Fin (n + 2)
  | .L => ⟨h.val - 1, by omega⟩
  | .R => if hlt : h.val + 1 < n + 2 then ⟨h.val + 1, hlt⟩ else h

/-- One-step nondeterministic transition relation of `M` on length-`n` tapes. -/
@[expose] def Step (M : LBA) {n : ℕ} (c c' : LBAConfig M n) : Prop :=
  ∃ q' sym d, (q', sym, d) ∈ M.trans c.state c.read ∧
    c'.state = q' ∧
    c'.head = moveHead c.head d ∧
    c'.tape = match sym with
      | .bit b =>
        if h : 1 ≤ c.head.val ∧ c.head.val ≤ n then
          Function.update c.tape ⟨c.head.val - 1, by omega⟩ b
        else c.tape
      | _ => c.tape

/-- Initial configuration on input `w : List Bool` (`state = s`, `head = 1`, `tape = w`). -/
@[expose] def initConfig (M : LBA) (w : List Bool) : LBAConfig M w.length where
  state := M.start
  head := ⟨1, by omega⟩
  tape := fun i => w[i.val]'i.isLt

@[simp] theorem initConfig_state (M : LBA) (w : List Bool) :
    (M.initConfig w).state = M.start := rfl
@[simp] theorem initConfig_head (M : LBA) (w : List Bool) :
    (M.initConfig w).head = ⟨1, by omega⟩ := rfl
@[simp] theorem initConfig_tape (M : LBA) (w : List Bool) (i : Fin w.length) :
    (M.initConfig w).tape i = w[i.val]'i.isLt := rfl

/-- `M` accepts input word `w` iff some configuration in `M.accept` is reachable from
`M.initConfig w`. -/
@[expose] def Accepts (M : LBA) (w : List Bool) : Prop :=
  ∃ c : LBAConfig M w.length, Relation.ReflTransGen M.Step (M.initConfig w) c ∧
    c.state = M.accept

end LBA

/-! ### Binary Packet Encoding and MatchKAT Construction (`main.tex:949-980`) -/

/-- Number of state bits `⌊log₂ |Q|⌋ + 1`. -/
@[expose] def lbaStateBits (M : LBA) : ℕ := Nat.log 2 M.numStates + 1

/-- Number of head-position bits `⌊log₂ (n + 2)⌋ + 1`. -/
@[expose] def lbaHeadBits (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- Total packet width `N = n + stateBits + headBits` (`main.tex:949-957`). -/
@[expose] def lbaWidth (M : LBA) (n : ℕ) : ℕ := n + lbaStateBits M + lbaHeadBits n

private theorem lt_two_pow_log_succ (k : ℕ) : k < 2 ^ (Nat.log 2 k + 1) := by
  by_cases hk : k = 0
  · subst hk; simp
  · exact Nat.lt_pow_succ_log_self (by omega) k

private theorem nat_eq_of_testBit_eq {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j < k, a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hjk : j < k
  · exact h j hjk
  · have ha0 : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hb0 : b.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha0, hb0]

/-- Encode an LBA configuration `c` into a MatchKAT packet of width `lbaWidth M n`. -/
@[expose] def encodeLBAConfig (M : LBA) {n : ℕ} (c : LBAConfig M n) : Packet (lbaWidth M n) :=
  fun i =>
    if h1 : i.val < n then c.tape ⟨i.val, h1⟩
    else if i.val < n + lbaStateBits M then c.state.val.testBit (i.val - n)
    else c.head.val.testBit (i.val - (n + lbaStateBits M))

theorem encodeLBAConfig_injective (M : LBA) (n : ℕ) :
    Function.Injective (encodeLBAConfig M (n := n)) := by
  intro c₁ c₂ h
  apply LBAConfig.ext
  · apply Fin.ext
    refine nat_eq_of_testBit_eq (k := lbaStateBits M)
      (lt_trans c₁.state.isLt (lt_two_pow_log_succ M.numStates))
      (lt_trans c₂.state.isLt (lt_two_pow_log_succ M.numStates)) fun j hj => ?_
    have hi : n + j < lbaWidth M n := by simp [lbaWidth]; omega
    have hbit := congrFun h ⟨n + j, hi⟩
    have hnot : ¬ (n + j < n) := by omega
    have hlt : n + j < n + lbaStateBits M := by omega
    simpa [encodeLBAConfig, hnot, hlt] using hbit
  · apply Fin.ext
    refine nat_eq_of_testBit_eq (k := lbaHeadBits n)
      (lt_trans c₁.head.isLt (lt_two_pow_log_succ (n + 2)))
      (lt_trans c₂.head.isLt (lt_two_pow_log_succ (n + 2))) fun j hj => ?_
    have hi : n + lbaStateBits M + j < lbaWidth M n := by simp [lbaWidth]; omega
    have hbit := congrFun h ⟨n + lbaStateBits M + j, hi⟩
    have hnot1 : ¬ (n + lbaStateBits M + j < n) := by omega
    have hnot2 : ¬ (n + lbaStateBits M + j < n + lbaStateBits M) := by omega
    simpa [encodeLBAConfig, hnot1, hnot2] using hbit
  · funext i
    have hi : i.val < lbaWidth M n := by simp [lbaWidth]; omega
    have hbit := congrFun h ⟨i.val, hi⟩
    simpa [encodeLBAConfig, i.isLt] using hbit

/-- MatchKAT test checking that bits `off .. off + width - 1` equal the binary representation of
`val`. -/
@[expose] def natBitsTest (N off width val : ℕ) : MatchKAT :=
  .test (MatchExpr.interList N
    ((List.range width).map fun k => .bitTest N (off + k) (val.testBit k)))

/-- MatchKAT action assigning bits `off .. off + width - 1` to the binary representation of
`val`. -/
@[expose] def natBitsAssign (N off width val : ℕ) : MatchKAT :=
  MatchKAT.prodList N ((List.range width).map fun k => .assign (off + k) (val.testBit k))

private theorem wellFormed_natBitsTest {N off width val : ℕ} (h : off + width ≤ N) :
    (natBitsTest N off width val).WellFormed N := by
  have hwf : ∀ e ∈ (List.range width).map (fun k => MatchExpr.bitTest N (off + k) (val.testBit k)),
      e.WellFormed := by
    intro e he; rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    exact MatchExpr.wellFormed_bitTest N (off + k) (val.testBit k)
  have hw : ∀ e ∈ (List.range width).map (fun k => MatchExpr.bitTest N (off + k) (val.testBit k)),
      e.width = N := by
    intro e he; rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
    have hk' := List.mem_range.mp hk
    exact MatchExpr.width_bitTest (by omega) _
  exact ⟨MatchExpr.wellFormed_interList N _ hwf hw, MatchExpr.width_interList N _ hw⟩

private theorem wellFormed_natBitsAssign {N off width val : ℕ} (h : off + width ≤ N) :
    (natBitsAssign N off width val).WellFormed N := by
  refine MatchKAT.wellFormed_prodList N _ (fun p hp => ?_)
  rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
  have hk' := List.mem_range.mp hk
  change off + k < N
  omega

private theorem rel_natBitsTest {N off width val : ℕ} (h : off + width ≤ N) (π π' : Packet N) :
    MatchKAT.rel N (natBitsTest N off width val) π π' ↔
      π' = π ∧ ∀ k (hk : k < width), π ⟨off + k, by omega⟩ = val.testBit k := by
  simp only [natBitsTest, MatchKAT.rel_test, MatchExpr.mem_evalFin, MatchExpr.mem_eval_interList,
    List.length_ofFn, true_and, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hall k hk
    have hbit := (MatchExpr.mem_eval_bitTest (show off + k < N by omega) (val.testBit k)
      (List.ofFn π)).mp (hall k hk)
    simpa using hbit.2
  · intro hall k hk
    refine (MatchExpr.mem_eval_bitTest (show off + k < N by omega) (val.testBit k)
      (List.ofFn π)).mpr ⟨List.length_ofFn, ?_⟩
    simpa using hall k hk

private theorem rel_natBitsAssign {N off width val : ℕ} (h : off + width ≤ N) (π π' : Packet N) :
    MatchKAT.rel N (natBitsAssign N off width val) π π' ↔
      π' = fun i : Fin N =>
        if off ≤ i.val ∧ i.val < off + width then val.testBit (i.val - off) else π i := by
  have haux : ∀ (ks : List ℕ) (hks : ∀ k ∈ ks, off + k < N) (σ : Packet N),
      evalMatchKAT N (MatchKAT.prodList N (ks.map fun k => .assign (off + k) (val.testBit k)))
        {σ} =
      { fun i : Fin N =>
          if ∃ k ∈ ks, off + k = i.val then val.testBit (i.val - off) else σ i } := by
    intro ks
    induction ks with
    | nil =>
      intro _ σ; simp
    | cons k ks ih =>
      intro hks σ
      have hk : off + k < N := hks k (by simp)
      have hks' : ∀ j ∈ ks, off + j < N := fun j hj => hks j (by simp [hj])
      simp only [List.map_cons, MatchKAT.prodList_cons, evalMatchKAT_mul, evalMatchKAT_assign,
        hk, ↓reduceDIte, Set.image_singleton]
      rw [ih hks' (Function.update σ ⟨off + k, hk⟩ (val.testBit k))]
      congr 1
      funext i
      by_cases hex : ∃ j ∈ ks, off + j = i.val
      · have hex' : ∃ j ∈ k :: ks, off + j = i.val := by
          rcases hex with ⟨j, hj, heq⟩; exact ⟨j, List.mem_cons_of_mem k hj, heq⟩
        simp only [hex, hex', ↓reduceIte]
      · simp only [hex, ↓reduceIte]
        by_cases hik : off + k = i.val
        · have hex' : ∃ j ∈ k :: ks, off + j = i.val := ⟨k, List.mem_cons_self, hik⟩
          have hfin : i = ⟨off + k, hk⟩ := Fin.ext hik.symm
          simp only [hex', ↓reduceIte]
          conv_lhs => rw [hfin]
          rw [Function.update_self]
          simp [← hik]
        · have hnex' : ¬ ∃ j ∈ k :: ks, off + j = i.val := by
            rintro ⟨j, hj, heq⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hik heq
            · exact hex ⟨j, hj, heq⟩
          have hne : i ≠ ⟨off + k, hk⟩ := fun heq => hik (congrArg Fin.val heq).symm
          simp only [hnex', ↓reduceIte, Function.update_of_ne hne]
  have hlt : ∀ k ∈ List.range width, off + k < N := fun k hk => by
    have := List.mem_range.mp hk; omega
  rw [MatchKAT.rel_iff_mem, natBitsAssign, haux (List.range width) hlt π, Set.mem_singleton_iff]
  have hfun_eq : (fun i : Fin N =>
        if ∃ k ∈ List.range width, off + k = i.val then val.testBit (i.val - off) else π i) =
      (fun i : Fin N =>
        if off ≤ i.val ∧ i.val < off + width then val.testBit (i.val - off) else π i) := by
    funext i
    by_cases hr : off ≤ i.val ∧ i.val < off + width
    · have hex : ∃ k ∈ List.range width, off + k = i.val :=
        ⟨i.val - off, List.mem_range.mpr (by omega), by omega⟩
      simp only [hex, hr, and_self, ↓reduceIte]
    · have hnex : ¬ ∃ k ∈ List.range width, off + k = i.val := by
        rintro ⟨k, hk, heq⟩; have := List.mem_range.mp hk; omega
      simp only [hnex, hr, ↓reduceIte]
  rw [hfun_eq]

/-- Setup expression `α` (`main.tex:963-965`): sets `state ← s`, `head ← 1`, and
`tape_i ← w[i]`. -/
@[expose] def lbaSetup (M : LBA) (w : List Bool) : MatchKAT :=
  let n := w.length
  let N := lbaWidth M n
  let tapeInit :=
    MatchKAT.prodList N ((List.finRange n).map fun i => .assign i.val (w[i.val]'i.isLt))
  let stateInit := natBitsAssign N n (lbaStateBits M) M.start.val
  let headInit := natBitsAssign N (n + lbaStateBits M) (lbaHeadBits n) 1
  .mul (.mul tapeInit stateInit) headInit

/-- Transition expression `β` (`main.tex:966-969`): sum of guarded single-step rewrites over all
`(state, head, symbol)` triples and transitions in `M.trans`. -/
@[expose] def lbaStep (M : LBA) (n : ℕ) : MatchKAT :=
  let N := lbaWidth M n
  let sb := lbaStateBits M
  let hb := lbaHeadBits n
  let mkStateTest (q : Fin M.numStates) := natBitsTest N n sb q.val
  let mkHeadTest (h : Fin (n + 2)) := natBitsTest N (n + sb) hb h.val
  let mkStateAssign (q' : Fin M.numStates) := natBitsAssign N n sb q'.val
  let mkHeadAssign (h' : Fin (n + 2)) := natBitsAssign N (n + sb) hb h'.val
  let rulesFor (q : Fin M.numStates) (h : Fin (n + 2)) : List MatchKAT :=
    if h.val = 0 then
      (M.trans q .leftMarker).map fun tr =>
        .mul (.mul (mkStateTest q) (mkHeadTest h))
          (.mul (mkStateAssign tr.1) (mkHeadAssign (LBA.moveHead h tr.2.2)))
    else if h.val ≤ n then
      [false, true].flatMap fun b =>
        (M.trans q (.bit b)).map fun tr =>
          let tapeAct := match tr.2.1 with
            | .bit b' => MatchKAT.assign (h.val - 1) b'
            | _ => MatchKAT.top N
          .mul (.mul (.mul (mkStateTest q) (mkHeadTest h)) (.bitTest N (h.val - 1) b))
            (.mul (.mul tapeAct (mkStateAssign tr.1)) (mkHeadAssign (LBA.moveHead h tr.2.2)))
    else
      (M.trans q .rightMarker).map fun tr =>
        .mul (.mul (mkStateTest q) (mkHeadTest h))
          (.mul (mkStateAssign tr.1) (mkHeadAssign (LBA.moveHead h tr.2.2)))
  MatchKAT.sumList N ((List.finRange M.numStates).flatMap fun q =>
    (List.finRange (n + 2)).flatMap fun h => rulesFor q h)

/-- Decision expression `γ` (`main.tex:970-971`): tests `state = t`. -/
@[expose] def lbaDecision (M : LBA) (n : ℕ) : MatchKAT :=
  natBitsTest (lbaWidth M n) n (lbaStateBits M) M.accept.val

/-- Full MatchKAT term `α · β* · γ` encoding acceptance of `w` by `M` (`main.tex:973-974`). -/
@[expose] def lbaExpr (M : LBA) (w : List Bool) : MatchKAT :=
  .mul (.mul (lbaSetup M w) (.star (lbaStep M w.length))) (lbaDecision M w.length)

theorem lbaSetup_wellFormed (M : LBA) (w : List Bool) :
    (lbaSetup M w).WellFormed (lbaWidth M w.length) := by
  refine ⟨⟨MatchKAT.wellFormed_prodList _ _ (fun p hp => ?_),
    wellFormed_natBitsAssign (by simp [lbaWidth])⟩,
    wellFormed_natBitsAssign (by simp [lbaWidth])⟩
  rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
  change i.val < lbaWidth M w.length
  simp [lbaWidth]; omega

theorem lbaStep_wellFormed (M : LBA) (n : ℕ) :
    (lbaStep M n).WellFormed (lbaWidth M n) := by
  refine MatchKAT.wellFormed_sumList _ _ (fun x hx => ?_)
  rcases List.mem_flatMap.mp hx with ⟨q, _, hq⟩
  rcases List.mem_flatMap.mp hq with ⟨h, _, hh⟩
  have hst := wellFormed_natBitsTest (N := lbaWidth M n) (off := n) (width := lbaStateBits M)
    (val := q.val) (by simp [lbaWidth])
  have hht := wellFormed_natBitsTest (N := lbaWidth M n) (off := n + lbaStateBits M)
    (width := lbaHeadBits n) (val := h.val) (by simp [lbaWidth])
  dsimp only at hh
  split_ifs at hh with h0 hle
  · rcases List.mem_map.mp hh with ⟨tr, _, rfl⟩
    exact ⟨⟨hst, hht⟩, ⟨wellFormed_natBitsAssign (by simp [lbaWidth]),
      wellFormed_natBitsAssign (by simp [lbaWidth])⟩⟩
  · rcases List.mem_flatMap.mp hh with ⟨b, _, hb⟩
    rcases List.mem_map.mp hb with ⟨tr, _, rfl⟩
    have hidx : h.val - 1 < lbaWidth M n := by simp [lbaWidth]; omega
    have hta : (match tr.2.1 with
        | .bit b' => MatchKAT.assign (h.val - 1) b'
        | _ => MatchKAT.top (lbaWidth M n)).WellFormed (lbaWidth M n) := by
      cases tr.2.1 with
      | leftMarker => exact MatchKAT.wellFormed_top _
      | rightMarker => exact MatchKAT.wellFormed_top _
      | bit b' => exact hidx
    exact ⟨⟨⟨hst, hht⟩, MatchKAT.wellFormed_bitTest hidx b⟩,
      ⟨⟨hta, wellFormed_natBitsAssign (by simp [lbaWidth])⟩,
        wellFormed_natBitsAssign (by simp [lbaWidth])⟩⟩
  · rcases List.mem_map.mp hh with ⟨tr, _, rfl⟩
    exact ⟨⟨hst, hht⟩, ⟨wellFormed_natBitsAssign (by simp [lbaWidth]),
      wellFormed_natBitsAssign (by simp [lbaWidth])⟩⟩

theorem lbaDecision_wellFormed (M : LBA) (n : ℕ) :
    (lbaDecision M n).WellFormed (lbaWidth M n) :=
  wellFormed_natBitsTest (by simp [lbaWidth])

theorem lbaExpr_wellFormed (M : LBA) (w : List Bool) :
    (lbaExpr M w).WellFormed (lbaWidth M w.length) :=
  ⟨⟨lbaSetup_wellFormed M w, lbaStep_wellFormed M w.length⟩, lbaDecision_wellFormed M w.length⟩

private theorem rel_sumList {n : ℕ} (ps : List MatchKAT) (π π' : Packet n) :
    MatchKAT.rel n (MatchKAT.sumList n ps) π π' ↔ ∃ p ∈ ps, MatchKAT.rel n p π π' := by
  induction ps with
  | nil => simp [MatchKAT.rel_iff_mem]
  | cons p ps ih =>
    simp only [MatchKAT.sumList_cons, MatchKAT.rel_add, ih, List.mem_cons, exists_eq_or_imp]

private theorem rel_lbaSetup (M : LBA) (w : List Bool) (π π' : Packet (lbaWidth M w.length)) :
    MatchKAT.rel (lbaWidth M w.length) (lbaSetup M w) π π' ↔
      π' = encodeLBAConfig M (M.initConfig w) := by
  let n := w.length
  let N := lbaWidth M n
  have htape : ∀ (is : List (Fin n)) (σ : Packet N),
      evalMatchKAT N (MatchKAT.prodList N (is.map fun i => .assign i.val (w[i.val]'i.isLt))) {σ} =
      { fun j : Fin N =>
          if hj : ∃ i ∈ is, i.val = j.val then w[j.val]'(by rcases hj with ⟨i, _, hi⟩; omega)
          else σ j } := by
    intro is
    induction is with
    | nil => intro σ; simp
    | cons i is ih =>
      intro σ
      have hiN : i.val < N := by simp [N, lbaWidth]; omega
      simp only [List.map_cons, MatchKAT.prodList_cons, evalMatchKAT_mul, evalMatchKAT_assign,
        hiN, ↓reduceDIte, Set.image_singleton]
      rw [ih (Function.update σ ⟨i.val, hiN⟩ (w[i.val]'i.isLt))]
      congr 1; funext j
      by_cases hex : ∃ k ∈ is, k.val = j.val
      · have hex' : ∃ k ∈ i :: is, k.val = j.val := by
          rcases hex with ⟨k, hk, heq⟩; exact ⟨k, List.mem_cons_of_mem i hk, heq⟩
        simp only [hex, hex', ↓reduceDIte]
      · simp only [hex, ↓reduceDIte]
        by_cases hij : i.val = j.val
        · have hex' : ∃ k ∈ i :: is, k.val = j.val := ⟨i, List.mem_cons_self, hij⟩
          have hfin : j = ⟨i.val, hiN⟩ := Fin.ext hij.symm
          simp only [hex', ↓reduceDIte]
          conv_lhs => rw [hfin]
          rw [Function.update_self]
          congr 1
        · have hnex' : ¬ ∃ k ∈ i :: is, k.val = j.val := by
            rintro ⟨k, hk, heq⟩
            rcases List.mem_cons.mp hk with rfl | hk
            · exact hij heq
            · exact hex ⟨k, hk, heq⟩
          have hne : j ≠ ⟨i.val, hiN⟩ := fun h => hij (congrArg Fin.val h).symm
          simp only [hnex', ↓reduceDIte, Function.update_of_ne hne]
  simp only [lbaSetup, MatchKAT.rel_mul,
    rel_natBitsAssign (show w.length + lbaStateBits M ≤ lbaWidth M w.length by
      simp [lbaWidth]),
    rel_natBitsAssign (show w.length + lbaStateBits M + lbaHeadBits w.length ≤ lbaWidth M w.length
      from le_rfl)]
  constructor
  · rintro ⟨σ₂, ⟨σ₁, h1, rfl⟩, rfl⟩
    rw [MatchKAT.rel_iff_mem, htape (List.finRange n) π, Set.mem_singleton_iff] at h1
    subst h1
    funext i
    simp only [encodeLBAConfig, LBA.initConfig]
    by_cases h1 : i.val < w.length
    · have hex : ∃ k : Fin w.length, k.val = i.val := ⟨⟨i.val, h1⟩, rfl⟩
      have hnot1 : ¬ (w.length + lbaStateBits M ≤ i.val ∧
          i.val < w.length + lbaStateBits M + lbaHeadBits w.length) := by omega
      have hnot2 : ¬ (w.length ≤ i.val ∧ i.val < w.length + lbaStateBits M) := by omega
      simp only [h1, hnot1, hnot2, List.mem_finRange, true_and, ↓reduceIte, ↓reduceDIte]
      split_ifs with h'
      · rfl
      · exact absurd hex h'
    · by_cases h2 : i.val < w.length + lbaStateBits M
      · have hnot1 : ¬ (w.length + lbaStateBits M ≤ i.val ∧
            i.val < w.length + lbaStateBits M + lbaHeadBits w.length) := by omega
        have hyes2 : w.length ≤ i.val ∧ i.val < w.length + lbaStateBits M := by omega
        simp only [h1, h2, hnot1, hyes2, and_self, ↓reduceIte, ↓reduceDIte]
      · have hyes1 : w.length + lbaStateBits M ≤ i.val ∧
            i.val < w.length + lbaStateBits M + lbaHeadBits w.length := by
          have := i.isLt; simp only [lbaWidth] at this; omega
        simp only [h1, h2, hyes1, and_self, ↓reduceIte, ↓reduceDIte]
  · rintro rfl
    let σ₁ : Packet (lbaWidth M w.length) := fun j =>
      if hj : ∃ i ∈ List.finRange w.length, i.val = j.val then
        w[j.val]'(by rcases hj with ⟨i, _, hi⟩; omega)
      else π j
    refine ⟨_, ⟨σ₁, ?_, rfl⟩, ?_⟩
    · rw [MatchKAT.rel_iff_mem, htape (List.finRange w.length) π, Set.mem_singleton_iff]
    · funext i
      simp only [encodeLBAConfig, LBA.initConfig]
      by_cases h1 : i.val < w.length
      · have hex : ∃ k : Fin w.length, k.val = i.val := ⟨⟨i.val, h1⟩, rfl⟩
        have hnot1 : ¬ (w.length + lbaStateBits M ≤ i.val ∧
            i.val < w.length + lbaStateBits M + lbaHeadBits w.length) := by omega
        have hnot2 : ¬ (w.length ≤ i.val ∧ i.val < w.length + lbaStateBits M) := by omega
        simp only [σ₁, h1, hnot1, hnot2, List.mem_finRange, true_and, ↓reduceIte, ↓reduceDIte]
        split_ifs
        · rfl
      · by_cases h2 : i.val < w.length + lbaStateBits M
        · have hnot1 : ¬ (w.length + lbaStateBits M ≤ i.val ∧
              i.val < w.length + lbaStateBits M + lbaHeadBits w.length) := by omega
          have hyes2 : w.length ≤ i.val ∧ i.val < w.length + lbaStateBits M := by omega
          simp only [h1, h2, hnot1, hyes2, and_self, ↓reduceIte, ↓reduceDIte]
        · have hyes1 : w.length + lbaStateBits M ≤ i.val ∧
              i.val < w.length + lbaStateBits M + lbaHeadBits w.length := by
            have := i.isLt; simp only [lbaWidth] at this; omega
          simp only [h1, h2, hyes1, and_self, ↓reduceIte, ↓reduceDIte]

private theorem stateTest_encode_iff (M : LBA) {n : ℕ} (c : LBAConfig M n) (q : Fin M.numStates) :
    (∀ k (hk : k < lbaStateBits M),
      encodeLBAConfig M c ⟨n + k, by simp [lbaWidth]; omega⟩ = q.val.testBit k) ↔
    c.state = q := by
  constructor
  · intro h
    apply Fin.ext
    refine nat_eq_of_testBit_eq (k := lbaStateBits M)
      (lt_trans c.state.isLt (lt_two_pow_log_succ M.numStates))
      (lt_trans q.isLt (lt_two_pow_log_succ M.numStates)) fun k hk => ?_
    have hbit := h k hk
    have hnot : ¬ (n + k < n) := by omega
    have hlt : n + k < n + lbaStateBits M := by omega
    simpa [encodeLBAConfig, hnot, hlt] using hbit
  · rintro rfl k hk
    have hnot : ¬ (n + k < n) := by omega
    have hlt : n + k < n + lbaStateBits M := by omega
    simp [encodeLBAConfig, hnot, hlt]

private theorem headTest_encode_iff (M : LBA) {n : ℕ} (c : LBAConfig M n) (h : Fin (n + 2)) :
    (∀ k (hk : k < lbaHeadBits n),
      encodeLBAConfig M c ⟨n + lbaStateBits M + k, by simp [lbaWidth]; omega⟩ = h.val.testBit k) ↔
    c.head = h := by
  constructor
  · intro hall
    apply Fin.ext
    refine nat_eq_of_testBit_eq (k := lbaHeadBits n)
      (lt_trans c.head.isLt (lt_two_pow_log_succ (n + 2)))
      (lt_trans h.isLt (lt_two_pow_log_succ (n + 2))) fun k hk => ?_
    have hbit := hall k hk
    have hnot1 : ¬ (n + lbaStateBits M + k < n) := by omega
    have hnot2 : ¬ (n + lbaStateBits M + k < n + lbaStateBits M) := by omega
    simpa [encodeLBAConfig, hnot1, hnot2] using hbit
  · rintro rfl k hk
    have hnot1 : ¬ (n + lbaStateBits M + k < n) := by omega
    have hnot2 : ¬ (n + lbaStateBits M + k < n + lbaStateBits M) := by omega
    simp [encodeLBAConfig, hnot1, hnot2]

private theorem rel_stateHeadAssign (M : LBA) {n : ℕ} (c : LBAConfig M n) (q' : Fin M.numStates)
    (h' : Fin (n + 2)) (π' : Packet (lbaWidth M n)) :
    MatchKAT.rel (lbaWidth M n)
      (.mul (natBitsAssign (lbaWidth M n) n (lbaStateBits M) q'.val)
            (natBitsAssign (lbaWidth M n) (n + lbaStateBits M) (lbaHeadBits n) h'.val))
      (encodeLBAConfig M c) π' ↔
    π' = encodeLBAConfig M ⟨q', h', c.tape⟩ := by
  simp only [MatchKAT.rel_mul,
    rel_natBitsAssign (show n + lbaStateBits M ≤ lbaWidth M n by simp [lbaWidth]),
    rel_natBitsAssign (show n + lbaStateBits M + lbaHeadBits n ≤ lbaWidth M n from le_rfl)]
  constructor
  · rintro ⟨σ, rfl, rfl⟩
    funext i
    simp only [encodeLBAConfig]
    by_cases h1 : i.val < n
    · have hnot1 : ¬ (n + lbaStateBits M ≤ i.val ∧
          i.val < n + lbaStateBits M + lbaHeadBits n) := by omega
      have hnot2 : ¬ (n ≤ i.val ∧ i.val < n + lbaStateBits M) := by omega
      simp [h1, hnot1, hnot2]
    · by_cases h2 : i.val < n + lbaStateBits M
      · have hnot1 : ¬ (n + lbaStateBits M ≤ i.val ∧
            i.val < n + lbaStateBits M + lbaHeadBits n) := by omega
        have hyes2 : n ≤ i.val ∧ i.val < n + lbaStateBits M := by omega
        simp [h1, h2, hnot1, hyes2]
      · have hyes1 : n + lbaStateBits M ≤ i.val ∧
            i.val < n + lbaStateBits M + lbaHeadBits n := by
          have := i.isLt; simp [lbaWidth] at this; omega
        simp [h1, h2, hyes1]
  · rintro rfl
    refine ⟨_, rfl, ?_⟩
    funext i
    simp only [encodeLBAConfig]
    by_cases h1 : i.val < n
    · have hnot1 : ¬ (n + lbaStateBits M ≤ i.val ∧
          i.val < n + lbaStateBits M + lbaHeadBits n) := by omega
      have hnot2 : ¬ (n ≤ i.val ∧ i.val < n + lbaStateBits M) := by omega
      simp [h1, hnot1, hnot2]
    · by_cases h2 : i.val < n + lbaStateBits M
      · have hnot1 : ¬ (n + lbaStateBits M ≤ i.val ∧
            i.val < n + lbaStateBits M + lbaHeadBits n) := by omega
        have hyes2 : n ≤ i.val ∧ i.val < n + lbaStateBits M := by omega
        simp [h1, h2, hnot1, hyes2]
      · have hyes1 : n + lbaStateBits M ≤ i.val ∧
            i.val < n + lbaStateBits M + lbaHeadBits n := by
          have := i.isLt; simp [lbaWidth] at this; omega
        simp [h1, h2, hyes1]

private theorem encodeLBAConfig_update_tape (M : LBA) {n : ℕ} (c : LBAConfig M n)
    (idx : Fin n) (b' : Bool) :
    Function.update (encodeLBAConfig M c) ⟨idx.val, by simp [lbaWidth]; omega⟩ b' =
      encodeLBAConfig M ⟨c.state, c.head, Function.update c.tape idx b'⟩ := by
  funext i
  by_cases hi : i.val = idx.val
  · have hfin : i = ⟨idx.val, by simp [lbaWidth]; omega⟩ := Fin.ext hi
    simp [encodeLBAConfig, hfin]
  · have hne : i ≠ ⟨idx.val, by simp [lbaWidth]; omega⟩ := fun h => hi (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    simp only [encodeLBAConfig]
    split_ifs with h1
    · have hne' : (⟨i.val, h1⟩ : Fin n) ≠ idx := fun h => hi (congrArg Fin.val h)
      rw [Function.update_of_ne hne']
    · rfl
    · rfl

private theorem rel_lbaStep_encode (M : LBA) {n : ℕ} (c : LBAConfig M n)
    (π' : Packet (lbaWidth M n)) :
    MatchKAT.rel (lbaWidth M n) (lbaStep M n) (encodeLBAConfig M c) π' ↔
      ∃ c' : LBAConfig M n, M.Step c c' ∧ π' = encodeLBAConfig M c' := by
  rw [lbaStep, rel_sumList]
  constructor
  · rintro ⟨rule, hmem, hrel⟩
    rcases List.mem_flatMap.mp hmem with ⟨q, _, hq⟩
    rcases List.mem_flatMap.mp hq with ⟨h, _, hh⟩
    dsimp only at hh
    split_ifs at hh with h0 hle
    · rcases List.mem_map.mp hh with ⟨⟨q', sym, d⟩, htr, rfl⟩
      rw [MatchKAT.rel_mul] at hrel
      rcases hrel with ⟨σ₁, htests, hass⟩
      rw [MatchKAT.rel_mul] at htests
      rcases htests with ⟨σ₀, hst, hht⟩
      rw [rel_natBitsTest (by simp [lbaWidth])] at hst
      rcases hst with ⟨rfl, hst⟩
      rw [rel_natBitsTest (show n + lbaStateBits M + lbaHeadBits n ≤ lbaWidth M n from le_rfl)]
        at hht
      rcases hht with ⟨rfl, hht⟩
      have hq_eq : c.state = q := (stateTest_encode_iff M c q).mp hst
      have hh_eq : c.head = h := (headTest_encode_iff M c h).mp hht
      subst hq_eq; subst hh_eq
      rw [rel_stateHeadAssign] at hass
      rcases M.endMarker_left c.state q' sym d htr with ⟨rfl, rfl⟩
      have hread : c.read = .leftMarker := by simp [LBAConfig.read, h0]
      refine ⟨⟨q', LBA.moveHead c.head .R, c.tape⟩, ⟨q', .leftMarker, .R, ?_, rfl, rfl, rfl⟩,
        hass⟩
      rwa [hread]
    · rcases List.mem_flatMap.mp hh with ⟨b, _, hb⟩
      rcases List.mem_map.mp hb with ⟨⟨q', sym, d⟩, htr, rfl⟩
      rw [MatchKAT.rel_mul] at hrel
      rcases hrel with ⟨σ₂, htests, hass⟩
      rw [MatchKAT.rel_mul] at htests
      rcases htests with ⟨σ₁, htests0, hbt⟩
      rw [MatchKAT.rel_mul] at htests0
      rcases htests0 with ⟨σ₀, hst, hht⟩
      rw [rel_natBitsTest (by simp [lbaWidth])] at hst
      rcases hst with ⟨rfl, hst⟩
      rw [rel_natBitsTest (show n + lbaStateBits M + lbaHeadBits n ≤ lbaWidth M n from le_rfl)]
        at hht
      rcases hht with ⟨rfl, hht⟩
      have hq_eq : c.state = q := (stateTest_encode_iff M c q).mp hst
      have hh_eq : c.head = h := (headTest_encode_iff M c h).mp hht
      subst hq_eq; subst hh_eq
      have hidx_lt : c.head.val - 1 < lbaWidth M n := by simp [lbaWidth]; omega
      rw [MatchKAT.rel_bitTest hidx_lt] at hbt
      rcases hbt with ⟨rfl, hbit⟩
      have hbit_eq : c.tape ⟨c.head.val - 1, by omega⟩ = b := by
        simpa [encodeLBAConfig, show c.head.val - 1 < n by omega] using hbit
      rcases M.no_markers_interior c.state b q' sym d htr with ⟨b', rfl⟩
      rw [MatchKAT.rel_mul] at hass
      rcases hass with ⟨σ₄, hass0, hsh⟩
      rw [MatchKAT.rel_mul] at hass0
      rcases hass0 with ⟨σ₃, hta, hsq⟩
      rw [MatchKAT.rel_assign hidx_lt] at hta
      subst hta
      rw [encodeLBAConfig_update_tape M c ⟨c.head.val - 1, by omega⟩ b'] at hsq
      have hsh' : MatchKAT.rel (lbaWidth M n)
          (.mul (natBitsAssign (lbaWidth M n) n (lbaStateBits M) q'.val)
                (natBitsAssign (lbaWidth M n) (n + lbaStateBits M) (lbaHeadBits n)
                  (LBA.moveHead c.head d).val))
          (encodeLBAConfig M ⟨c.state, c.head,
            Function.update c.tape ⟨c.head.val - 1, by omega⟩ b'⟩) π' :=
        (MatchKAT.rel_mul ..).mpr ⟨σ₄, hsq, hsh⟩
      rw [rel_stateHeadAssign] at hsh'
      have hread : c.read = .bit b := by simp [LBAConfig.read, h0, hle, hbit_eq]
      have hrange : 1 ≤ c.head.val ∧ c.head.val ≤ n := by omega
      refine ⟨⟨q', LBA.moveHead c.head d,
          Function.update c.tape ⟨c.head.val - 1, by omega⟩ b'⟩,
        ⟨q', .bit b', d, ?_, rfl, rfl, by simp [hrange]⟩, hsh'⟩
      rwa [hread]
    · rcases List.mem_map.mp hh with ⟨⟨q', sym, d⟩, htr, rfl⟩
      rw [MatchKAT.rel_mul] at hrel
      rcases hrel with ⟨σ₁, htests, hass⟩
      rw [MatchKAT.rel_mul] at htests
      rcases htests with ⟨σ₀, hst, hht⟩
      rw [rel_natBitsTest (by simp [lbaWidth])] at hst
      rcases hst with ⟨rfl, hst⟩
      rw [rel_natBitsTest (show n + lbaStateBits M + lbaHeadBits n ≤ lbaWidth M n from le_rfl)]
        at hht
      rcases hht with ⟨rfl, hht⟩
      have hq_eq : c.state = q := (stateTest_encode_iff M c q).mp hst
      have hh_eq : c.head = h := (headTest_encode_iff M c h).mp hht
      subst hq_eq; subst hh_eq
      rw [rel_stateHeadAssign] at hass
      rcases M.endMarker_right c.state q' sym d htr with ⟨rfl, rfl⟩
      have hread : c.read = .rightMarker := by simp [LBAConfig.read, h0, hle]
      refine ⟨⟨q', LBA.moveHead c.head .L, c.tape⟩, ⟨q', .rightMarker, .L, ?_, rfl, rfl, rfl⟩,
        hass⟩
      rwa [hread]
  · rintro ⟨⟨q_c', h_c', t_c'⟩, ⟨q', sym, d, htr, hq', hh', htape'⟩, rfl⟩
    dsimp only at hq' hh' htape'
    subst q_c' h_c' t_c'
    have hst : MatchKAT.rel (lbaWidth M n)
        (natBitsTest (lbaWidth M n) n (lbaStateBits M) c.state.val)
        (encodeLBAConfig M c) (encodeLBAConfig M c) :=
      (rel_natBitsTest (by simp [lbaWidth]) ..).mpr
        ⟨rfl, (stateTest_encode_iff M c c.state).mpr rfl⟩
    have hht : MatchKAT.rel (lbaWidth M n)
        (natBitsTest (lbaWidth M n) (n + lbaStateBits M) (lbaHeadBits n) c.head.val)
        (encodeLBAConfig M c) (encodeLBAConfig M c) :=
      (rel_natBitsTest (show n + lbaStateBits M + lbaHeadBits n ≤ lbaWidth M n from le_rfl) ..).mpr
        ⟨rfl, (headTest_encode_iff M c c.head).mpr rfl⟩
    by_cases h0 : c.head.val = 0
    · have hread : c.read = .leftMarker := by simp [LBAConfig.read, h0]
      rw [hread] at htr
      rcases M.endMarker_left c.state q' sym d htr with ⟨rfl, rfl⟩
      refine ⟨_, List.mem_flatMap.mpr ⟨c.state, List.mem_finRange _,
          List.mem_flatMap.mpr ⟨c.head, List.mem_finRange _, by
            simp only [h0, ↓reduceIte]
            exact List.mem_map.mpr ⟨(q', .leftMarker, .R), htr, rfl⟩⟩⟩, ?_⟩
      rw [MatchKAT.rel_mul]
      exact ⟨encodeLBAConfig M c, (MatchKAT.rel_mul ..).mpr ⟨encodeLBAConfig M c, hst, h0 ▸ hht⟩,
        (rel_stateHeadAssign M c q' (LBA.moveHead c.head .R) _).mpr rfl⟩
    · by_cases hle : c.head.val ≤ n
      · let b := c.tape ⟨c.head.val - 1, by omega⟩
        have hread : c.read = .bit b := by simp [LBAConfig.read, h0, hle, b]
        rw [hread] at htr
        rcases M.no_markers_interior c.state b q' sym d htr with ⟨b', rfl⟩
        have hidx_lt : c.head.val - 1 < lbaWidth M n := by simp [lbaWidth]; omega
        have hrange : 1 ≤ c.head.val ∧ c.head.val ≤ n := by omega
        refine ⟨_, List.mem_flatMap.mpr ⟨c.state, List.mem_finRange _,
            List.mem_flatMap.mpr ⟨c.head, List.mem_finRange _, by
              simp only [h0, hle, ↓reduceIte]
              exact List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
                List.mem_map.mpr ⟨(q', .bit b', d), htr, rfl⟩⟩⟩⟩, ?_⟩
        have hbt : MatchKAT.rel (lbaWidth M n) (.bitTest (lbaWidth M n) (c.head.val - 1) b)
            (encodeLBAConfig M c) (encodeLBAConfig M c) := by
          rw [MatchKAT.rel_bitTest hidx_lt]
          simp [encodeLBAConfig, show c.head.val - 1 < n by omega, b]
        have hsh := (rel_stateHeadAssign M
          ⟨c.state, c.head, Function.update c.tape ⟨c.head.val - 1, by omega⟩ b'⟩
          q' (LBA.moveHead c.head d) _).mpr rfl
        rw [MatchKAT.rel_mul] at hsh
        rcases hsh with ⟨σmid, hsq, hsh⟩
        have hta : MatchKAT.rel (lbaWidth M n) (.assign (c.head.val - 1) b')
            (encodeLBAConfig M c)
            (encodeLBAConfig M ⟨c.state, c.head,
              Function.update c.tape ⟨c.head.val - 1, by omega⟩ b'⟩) := by
          rw [MatchKAT.rel_assign hidx_lt]
          exact (encodeLBAConfig_update_tape M c ⟨c.head.val - 1, by omega⟩ b').symm
        simp only [hrange, and_self, ↓reduceDIte]
        exact (MatchKAT.rel_mul ..).mpr ⟨encodeLBAConfig M c,
          (MatchKAT.rel_mul ..).mpr ⟨encodeLBAConfig M c,
            (MatchKAT.rel_mul ..).mpr ⟨encodeLBAConfig M c, hst, hht⟩, hbt⟩,
          (MatchKAT.rel_mul ..).mpr ⟨σmid,
            (MatchKAT.rel_mul ..).mpr ⟨_, hta, hsq⟩, hsh⟩⟩
      · have hread : c.read = .rightMarker := by simp [LBAConfig.read, h0, hle]
        rw [hread] at htr
        rcases M.endMarker_right c.state q' sym d htr with ⟨rfl, rfl⟩
        refine ⟨_, List.mem_flatMap.mpr ⟨c.state, List.mem_finRange _,
            List.mem_flatMap.mpr ⟨c.head, List.mem_finRange _, by
              simp only [h0, hle, ↓reduceIte]
              exact List.mem_map.mpr ⟨(q', .rightMarker, .L), htr, rfl⟩⟩⟩, ?_⟩
        rw [MatchKAT.rel_mul]
        exact ⟨encodeLBAConfig M c, (MatchKAT.rel_mul ..).mpr ⟨encodeLBAConfig M c, hst, hht⟩,
          (rel_stateHeadAssign M c q' (LBA.moveHead c.head .L) _).mpr rfl⟩

private theorem rel_lbaStep_star_encode (M : LBA) {n : ℕ} (c : LBAConfig M n)
    (π' : Packet (lbaWidth M n)) :
    MatchKAT.rel (lbaWidth M n) (.star (lbaStep M n)) (encodeLBAConfig M c) π' ↔
      ∃ c' : LBAConfig M n, Relation.ReflTransGen M.Step c c' ∧ π' = encodeLBAConfig M c' := by
  rw [MatchKAT.rel_star]
  constructor
  · intro h
    have hgen : ∀ x y, Relation.ReflTransGen (MatchKAT.rel (lbaWidth M n) (lbaStep M n)) x y →
        ∀ c₀, x = encodeLBAConfig M c₀ →
          ∃ c', Relation.ReflTransGen M.Step c₀ c' ∧ y = encodeLBAConfig M c' := by
      intro x y hrt
      induction hrt with
      | refl =>
        intro c₀ hx; exact ⟨c₀, .refl, hx⟩
      | tail _ hstep ih =>
        intro c₀ hx
        rcases ih c₀ hx with ⟨c₁, hreach, rfl⟩
        rcases (rel_lbaStep_encode M c₁ _).mp hstep with ⟨c₂, hstep', rfl⟩
        exact ⟨c₂, .tail hreach hstep', rfl⟩
    exact hgen _ _ h c rfl
  · rintro ⟨c', hreach, rfl⟩
    induction hreach with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact .tail ih ((rel_lbaStep_encode M _ _).mpr ⟨_, hstep, rfl⟩)

/-- Appendix correctness theorem (`main.tex:973-978`): an LBA `M` accepts word `w` if and only if
the MatchKAT term `α · β* · γ` is not equivalent to `⊥`. -/
theorem lba_accepts_iff_not_equiv_bot (M : LBA) (w : List Bool) :
    M.Accepts w ↔
      ¬ MatchKATEquiv (lbaWidth M w.length) (lbaExpr M w) (.bot (lbaWidth M w.length)) := by
  rw [thm_soundness_and_completeness (lbaExpr_wellFormed M w) (MatchKAT.wellFormed_bot _)]
  rw [evalMatchKAT_eq_iff_rel_eq]
  have hbot : ∀ π π', ¬ MatchKAT.rel (lbaWidth M w.length) (.bot (lbaWidth M w.length)) π π' := by
    intro π π'; simp [MatchKAT.rel_iff_mem]
  constructor
  · rintro ⟨c, hreach, hacc⟩ heq
    let π₀ : Packet (lbaWidth M w.length) := fun _ => false
    have hrel : MatchKAT.rel (lbaWidth M w.length) (lbaExpr M w) π₀ (encodeLBAConfig M c) := by
      rw [lbaExpr, MatchKAT.rel_mul]
      refine ⟨encodeLBAConfig M c, ?_, ?_⟩
      · rw [MatchKAT.rel_mul]
        exact ⟨encodeLBAConfig M (M.initConfig w), (rel_lbaSetup M w π₀ _).mpr rfl,
          (rel_lbaStep_star_encode M (M.initConfig w) _).mpr ⟨c, hreach, rfl⟩⟩
      · rw [lbaDecision, rel_natBitsTest (by simp [lbaWidth])]
        exact ⟨rfl, (stateTest_encode_iff M c M.accept).mpr hacc⟩
    have := congrFun (congrFun heq π₀) (encodeLBAConfig M c)
    exact hbot π₀ (encodeLBAConfig M c) (this ▸ hrel)
  · intro hne
    by_contra hnot
    apply hne
    funext π π'
    apply propext
    refine ⟨fun hrel => False.elim ?_, fun hb => False.elim (hbot π π' hb)⟩
    rw [lbaExpr, MatchKAT.rel_mul] at hrel
    rcases hrel with ⟨σ₂, hss, hdec⟩
    rw [MatchKAT.rel_mul] at hss
    rcases hss with ⟨σ₁, hsetup, hstar⟩
    rw [rel_lbaSetup] at hsetup
    subst hsetup
    rcases (rel_lbaStep_star_encode M (M.initConfig w) σ₂).mp hstar with ⟨c, hreach, rfl⟩
    rw [lbaDecision, rel_natBitsTest (by simp [lbaWidth])] at hdec
    exact hnot ⟨c, hreach, (stateTest_encode_iff M c M.accept).mp hdec.2⟩

/-! ### Polynomial Expression Size Bound (`main.tex:979-980`) -/

/-- AST node count of a `MatchExpr`. -/
@[expose] def MatchExpr.astSize : MatchExpr → ℕ
  | .empty => 1
  | .bit _ => 1
  | .any => 1
  | .bot _ => 1
  | .concat a₁ a₂ => 1 + a₁.astSize + a₂.astSize
  | .add a₁ a₂ => 1 + a₁.astSize + a₂.astSize
  | .inter a₁ a₂ => 1 + a₁.astSize + a₂.astSize
  | .compl a => 1 + a.astSize

/-- AST node count of a `MatchKAT` term. -/
@[expose] def MatchKAT.astSize : MatchKAT → ℕ
  | .test a => 1 + a.astSize
  | .assign _ _ => 1
  | .add p q => 1 + p.astSize + q.astSize
  | .mul p q => 1 + p.astSize + q.astSize
  | .star p => 1 + p.astSize

private theorem astSize_top (n : ℕ) : (MatchExpr.top n).astSize = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [MatchExpr.astSize, ih]; omega

private theorem astSize_bitTest {N i : ℕ} (hi : i < N) (b : Bool) :
    (MatchExpr.bitTest N i b).astSize = 2 * N + 3 := by
  simp only [MatchExpr.bitTest_eq_concat, MatchExpr.astSize, astSize_top]
  omega

private theorem astSize_interList_le (N : ℕ) (es : List MatchExpr) (B : ℕ)
    (hB : ∀ e ∈ es, e.astSize ≤ B) :
    (MatchExpr.interList N es).astSize ≤ es.length * (B + 1) + (2 * N + 1) := by
  induction es with
  | nil => simp [astSize_top]
  | cons e es ih =>
    have he := hB e (by simp)
    have hes := ih (fun x hx => hB x (by simp [hx]))
    simp only [MatchExpr.interList_cons, MatchExpr.astSize, List.length_cons]
    nlinarith

private theorem astSize_sumList_le (N : ℕ) (ps : List MatchKAT) (B : ℕ)
    (hB : ∀ p ∈ ps, p.astSize ≤ B) :
    (MatchKAT.sumList N ps).astSize ≤ ps.length * (B + 1) + 2 := by
  induction ps with
  | nil => simp [MatchKAT.bot_eq_test, MatchKAT.astSize, MatchExpr.astSize]
  | cons p ps ih =>
    have hp := hB p (by simp)
    have hps := ih (fun x hx => hB x (by simp [hx]))
    simp only [MatchKAT.sumList_cons, MatchKAT.astSize, List.length_cons]
    nlinarith

private theorem astSize_prodList_le (N : ℕ) (ps : List MatchKAT) (B : ℕ)
    (hB : ∀ p ∈ ps, p.astSize ≤ B) :
    (MatchKAT.prodList N ps).astSize ≤ ps.length * (B + 1) + (2 * N + 2) := by
  induction ps with
  | nil => simp [MatchKAT.top_eq_test, MatchKAT.astSize, astSize_top]; omega
  | cons p ps ih =>
    have hp := hB p (by simp)
    have hps := ih (fun x hx => hB x (by simp [hx]))
    simp only [MatchKAT.prodList_cons, MatchKAT.astSize, List.length_cons]
    nlinarith

private theorem astSize_natBitsTest_le {N off width val : ℕ} (h : off + width ≤ N) :
    (natBitsTest N off width val).astSize ≤ width * (2 * N + 4) + (2 * N + 2) := by
  have hle := astSize_interList_le N
    ((List.range width).map fun k => MatchExpr.bitTest N (off + k) (val.testBit k)) (2 * N + 3)
    (fun e he => by
      rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
      have := List.mem_range.mp hk
      rw [astSize_bitTest (by omega)])
  simp only [natBitsTest, MatchKAT.astSize, List.length_map, List.length_range] at hle ⊢
  nlinarith

private theorem astSize_natBitsAssign_le (N off width val : ℕ) :
    (natBitsAssign N off width val).astSize ≤ 2 * width + 2 * N + 2 := by
  have hle := astSize_prodList_le N
    ((List.range width).map fun k => MatchKAT.assign (off + k) (val.testBit k)) 1
    (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl)
  simp only [natBitsAssign, List.length_map, List.length_range] at hle ⊢
  omega

/-- Maximum branching degree of `M.trans` across all `(state, symbol)` pairs. -/
@[expose] def LBA.maxTransDeg (M : LBA) : ℕ :=
  ((List.finRange M.numStates).flatMap fun q =>
    [.leftMarker, .rightMarker, .bit false, .bit true].map fun s => (M.trans q s).length).foldl
      Nat.max 0

private theorem trans_length_le_maxTransDeg (M : LBA) (q : Fin M.numStates) (s : LBASymbol) :
    (M.trans q s).length ≤ M.maxTransDeg := by
  have hfold : ∀ (l : List ℕ) (a x : ℕ), x ∈ l ∨ x ≤ a → x ≤ l.foldl Nat.max a := by
    intro l
    induction l with
    | nil =>
      intro a x hx
      rcases hx with hm | hle
      · cases hm
      · exact hle
    | cons y ys ih =>
      intro a x hx
      simp only [List.foldl_cons]
      apply ih
      rcases hx with hm | hle
      · rcases List.mem_cons.mp hm with rfl | hys
        · exact Or.inr (Nat.le_max_right a x)
        · exact Or.inl hys
      · exact Or.inr (le_trans hle (Nat.le_max_left a y))
  apply hfold
  left
  refine List.mem_flatMap.mpr ⟨q, List.mem_finRange q, List.mem_map.mpr ⟨s, ?_, rfl⟩⟩
  cases s with
  | leftMarker => simp
  | rightMarker => simp
  | bit b => cases b <;> simp

/-- Explicit polynomial upper bound on the MatchKAT AST size of `lbaExpr M w` in terms of
`|Q|`, `n = w.length`, `N = lbaWidth M n ≤ n + |Q| + (n + 2) + 2`, and `M.maxTransDeg`
(`main.tex:979-980`). -/
theorem lbaExpr_astSize_le (M : LBA) (w : List Bool) :
    let n := w.length
    let N := lbaWidth M n
    (lbaExpr M w).astSize ≤
      (M.numStates * (n + 2) * (2 * M.maxTransDeg) + 1) * (10 * N * N + 25 * N + 30) := by
  intro n N
  have hsb : lbaStateBits M ≤ N := by simp only [N, lbaWidth]; omega
  have hhb : lbaHeadBits n ≤ N := by simp only [N, lbaWidth]; omega
  have hnN : n ≤ N := by simp only [N, lbaWidth]; omega
  have hsetup : (lbaSetup M w).astSize ≤ 10 * N + 10 := by
    have ht := astSize_prodList_le (lbaWidth M w.length)
      ((List.finRange w.length).map fun i => MatchKAT.assign i.val (w[i.val]'i.isLt)) 1
      (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl)
    simp only [List.length_map, List.length_finRange] at ht
    have hs := astSize_natBitsAssign_le (lbaWidth M w.length) w.length (lbaStateBits M) M.start.val
    have hh := astSize_natBitsAssign_le (lbaWidth M w.length)
      (w.length + lbaStateBits M) (lbaHeadBits w.length) 1
    simp only [lbaSetup, MatchKAT.astSize]
    change _ ≤ 10 * lbaWidth M w.length + 10
    have hsum_w : w.length + lbaStateBits M + lbaHeadBits w.length = lbaWidth M w.length := rfl
    omega
  have hdec : (lbaDecision M n).astSize ≤ N * (2 * N + 4) + (2 * N + 2) :=
    le_trans (astSize_natBitsTest_le (by simp only [lbaWidth]; omega)) (by nlinarith)
  let B := 6 * N * N + 24 * N + 25
  have hrule_le : ∀ r ∈ ((List.finRange M.numStates).flatMap fun q =>
      (List.finRange (n + 2)).flatMap fun h =>
        if h.val = 0 then
          (M.trans q .leftMarker).map fun tr =>
            MatchKAT.mul (.mul (natBitsTest N n (lbaStateBits M) q.val)
              (natBitsTest N (n + lbaStateBits M) (lbaHeadBits n) h.val))
              (.mul (natBitsAssign N n (lbaStateBits M) tr.1.val)
                (natBitsAssign N (n + lbaStateBits M) (lbaHeadBits n) (LBA.moveHead h tr.2.2).val))
        else if h.val ≤ n then
          [false, true].flatMap fun b =>
            (M.trans q (.bit b)).map fun tr =>
              let tapeAct := match tr.2.1 with
                | .bit b' => MatchKAT.assign (h.val - 1) b'
                | _ => MatchKAT.top N
              MatchKAT.mul (.mul (.mul (natBitsTest N n (lbaStateBits M) q.val)
                (natBitsTest N (n + lbaStateBits M) (lbaHeadBits n) h.val))
                (.bitTest N (h.val - 1) b))
                (.mul (.mul tapeAct (natBitsAssign N n (lbaStateBits M) tr.1.val))
                  (natBitsAssign N (n + lbaStateBits M) (lbaHeadBits n)
                    (LBA.moveHead h tr.2.2).val))
        else
          (M.trans q .rightMarker).map fun tr =>
            MatchKAT.mul (.mul (natBitsTest N n (lbaStateBits M) q.val)
              (natBitsTest N (n + lbaStateBits M) (lbaHeadBits n) h.val))
              (.mul (natBitsAssign N n (lbaStateBits M) tr.1.val)
                (natBitsAssign N (n + lbaStateBits M) (lbaHeadBits n)
                  (LBA.moveHead h tr.2.2).val))), r.astSize ≤ B := by
    intro r hr
    rcases List.mem_flatMap.mp hr with ⟨q, _, hq⟩
    rcases List.mem_flatMap.mp hq with ⟨h, _, hh⟩
    have hst := astSize_natBitsTest_le (N := N) (off := n) (width := lbaStateBits M)
      (val := q.val) (by simp [N, lbaWidth])
    have hht := astSize_natBitsTest_le (N := N) (off := n + lbaStateBits M)
      (width := lbaHeadBits n) (val := h.val) (by simp [N, lbaWidth])
    split_ifs at hh with h0 hle
    · rcases List.mem_map.mp hh with ⟨tr, _, rfl⟩
      have hsa := astSize_natBitsAssign_le N n (lbaStateBits M) tr.1.val
      have hha := astSize_natBitsAssign_le N (n + lbaStateBits M) (lbaHeadBits n)
        (LBA.moveHead h tr.2.2).val
      simp only [MatchKAT.astSize, B]
      nlinarith
    · rcases List.mem_flatMap.mp hh with ⟨b, _, hb⟩
      rcases List.mem_map.mp hb with ⟨tr, _, rfl⟩
      have hsa := astSize_natBitsAssign_le N n (lbaStateBits M) tr.1.val
      have hha := astSize_natBitsAssign_le N (n + lbaStateBits M) (lbaHeadBits n)
        (LBA.moveHead h tr.2.2).val
      have hbt : (MatchKAT.bitTest N (h.val - 1) b).astSize = 2 * N + 4 := by
        have hltN : h.val - 1 < N := by simp [N, lbaWidth]; omega
        simp only [MatchKAT.bitTest_eq_test, MatchKAT.astSize, astSize_bitTest hltN]
        omega
      have hta : (match tr.2.1 with
          | .bit b' => MatchKAT.assign (h.val - 1) b'
          | _ => MatchKAT.top N).astSize ≤ 2 * N + 2 := by
        cases tr.2.1 with
        | leftMarker => simp [MatchKAT.top_eq_test, MatchKAT.astSize, astSize_top]; omega
        | rightMarker => simp [MatchKAT.top_eq_test, MatchKAT.astSize, astSize_top]; omega
        | bit b' => simp [MatchKAT.astSize]
      simp only [MatchKAT.astSize, B]
      nlinarith
    · rcases List.mem_map.mp hh with ⟨tr, _, rfl⟩
      have hsa := astSize_natBitsAssign_le N n (lbaStateBits M) tr.1.val
      have hha := astSize_natBitsAssign_le N (n + lbaStateBits M) (lbaHeadBits n)
        (LBA.moveHead h tr.2.2).val
      simp only [MatchKAT.astSize, B]
      nlinarith
  have hlen_flat : ∀ {α β : Type} (l : List α) (f : α → List β) (K : ℕ),
      (∀ x ∈ l, (f x).length ≤ K) → (l.flatMap f).length ≤ l.length * K := by
    intro α β l f K hK
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := hK x (by simp)
      have hxs := ih (fun y hy => hK y (by simp [hy]))
      nlinarith
  have hlen_rules : (((List.finRange M.numStates).flatMap fun q =>
      (List.finRange (n + 2)).flatMap fun h =>
        if h.val = 0 then
          (M.trans q .leftMarker).map fun tr =>
            MatchKAT.mul (.mul (natBitsTest N n (lbaStateBits M) q.val)
              (natBitsTest N (n + lbaStateBits M) (lbaHeadBits n) h.val))
              (.mul (natBitsAssign N n (lbaStateBits M) tr.1.val)
                (natBitsAssign N (n + lbaStateBits M) (lbaHeadBits n) (LBA.moveHead h tr.2.2).val))
        else if h.val ≤ n then
          [false, true].flatMap fun b =>
            (M.trans q (.bit b)).map fun tr =>
              let tapeAct := match tr.2.1 with
                | .bit b' => MatchKAT.assign (h.val - 1) b'
                | _ => MatchKAT.top N
              MatchKAT.mul (.mul (.mul (natBitsTest N n (lbaStateBits M) q.val)
                (natBitsTest N (n + lbaStateBits M) (lbaHeadBits n) h.val))
                (.bitTest N (h.val - 1) b))
                (.mul (.mul tapeAct (natBitsAssign N n (lbaStateBits M) tr.1.val))
                  (natBitsAssign N (n + lbaStateBits M) (lbaHeadBits n)
                    (LBA.moveHead h tr.2.2).val))
        else
          (M.trans q .rightMarker).map fun tr =>
            MatchKAT.mul (.mul (natBitsTest N n (lbaStateBits M) q.val)
              (natBitsTest N (n + lbaStateBits M) (lbaHeadBits n) h.val))
              (.mul (natBitsAssign N n (lbaStateBits M) tr.1.val)
                (natBitsAssign N (n + lbaStateBits M) (lbaHeadBits n)
                  (LBA.moveHead h tr.2.2).val)))).length ≤
      M.numStates * (n + 2) * (2 * M.maxTransDeg) := by
    rw [Nat.mul_assoc]
    refine le_trans (hlen_flat _ _ ((n + 2) * (2 * M.maxTransDeg)) fun q _ => ?_) (by simp)
    refine le_trans (hlen_flat _ _ (2 * M.maxTransDeg) fun h _ => ?_) (by simp)
    split_ifs with h0 hle
    · simp only [List.length_map]
      have := trans_length_le_maxTransDeg M q .leftMarker; omega
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_map]
      have hbf := trans_length_le_maxTransDeg M q (.bit false)
      have hbt := trans_length_le_maxTransDeg M q (.bit true)
      omega
    · simp only [List.length_map]
      have := trans_length_le_maxTransDeg M q .rightMarker; omega
  have hstep : (lbaStep M n).astSize ≤
      M.numStates * (n + 2) * (2 * M.maxTransDeg) * (B + 1) + 2 := by
    have hsum := astSize_sumList_le N _ B hrule_le
    exact le_trans hsum (by nlinarith)
  change 1 + (1 + (lbaSetup M w).astSize + (1 + (lbaStep M n).astSize)) +
      (lbaDecision M n).astSize ≤ _
  have hB : B + 1 ≤ 10 * N * N + 25 * N + 30 := by dsimp [B]; nlinarith
  nlinarith

end Papers.arxiv_2102_07374
