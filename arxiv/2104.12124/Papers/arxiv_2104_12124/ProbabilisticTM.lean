module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Ugo Dal Lago, Paolo
   Pistone, "On Measure Quantifiers in First-Order Arithmetic (Long Version)", arXiv:2104.12124
   (v1), https://arxiv.org/abs/2104.12124. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12124.RandomFunctions
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Computability.TuringMachine.StackTuringMachine

import Mathlib.Computability.Primrec.List

/-!
# Gill Probabilistic Turing Machines and PR Simulation

This module formalizes Gill's one-tape probabilistic Turing machines and the machine-to-algebra
direction of Proposition 1 from Section 4 (`Arit.tex`, lines 50–78 and 320–322) of Antonelli, Dal
Lago, and Pistone, *On Measure Quantifiers in First-Order Arithmetic (Long Version)*
(`arXiv:2104.12124v1`):

- **Gill one-tape probabilistic Turing machines**: `PTMBaseSym`, `PTMStep`, `ProbabilisticTM`,
  configurations `PTMCfg`, single-step coin-driven execution `ptmStep`, infinite-stream trace
  `ptmTrace`, finite-word execution `ptmRunWord`, canonical binary-stack input/output encoding
  (`ptmInitTape`, `ptmDecodeTape`, `ptmDecodeTape_of_trCfg_halt`), halting events `ptmHaltSet`,
  induced random functions `ptmRandomFunction`, and `IsComputableRandomFunction`.
- **Bounded-step halting measure API**: `ptmHaltsFrom`, `ptmHaltsWithin`, and inductive step
  recurrences used by `PTMCompiler.lean` to prove the converse direction of Proposition 1.
- **PTM to $\mathcal{PR}$ (`inPR_of_isComputableRandomFunction`)**: every computable random
  function belongs to $\mathcal{PR}$, proved via finitary primitive-recursive tape simulation and
  the dyadic tree sampler `inPR_of_primrec_dyadic_tree`.

## Main declarations

- `Papers.arxiv_2104_12124.PTMBaseSym`, `Papers.arxiv_2104_12124.PTMStep`,
  `Papers.arxiv_2104_12124.ProbabilisticTM`, `Papers.arxiv_2104_12124.PTMCfg`: Gill one-tape
  probabilistic Turing machine carrier and configuration space.
- `Papers.arxiv_2104_12124.ptmMoveTape`, `Papers.arxiv_2104_12124.ptmStep`,
  `Papers.arxiv_2104_12124.ptmTrace`, `Papers.arxiv_2104_12124.ptmRunWord`,
  `Papers.arxiv_2104_12124.ptmInitTape`, `Papers.arxiv_2104_12124.ptmDecodeTape`,
  `Papers.arxiv_2104_12124.ptmDecodeTape_of_trCfg_halt`: operational semantics and canonical
  input/output tape conventions.
- `Papers.arxiv_2104_12124.ptmHaltSet`, `Papers.arxiv_2104_12124.measurableSet_ptmHaltSet`,
  `Papers.arxiv_2104_12124.ptmRandomFunction`,
  `Papers.arxiv_2104_12124.IsComputableRandomFunction`: halting cylinder events and the random
  function $\langle \mathcal{M} \rangle$ computed by a PTM.
- `Papers.arxiv_2104_12124.inPR_of_isComputableRandomFunction`: machine-to-algebra direction
  of Proposition 1.

## Source correspondence

Corresponds to `Arit.tex`, lines 50–78 and 320–322
(`arXiv:2104.12124v1`):

- Definition (`Probabilistic Turing Machine`, `Arit.tex`, lines 50–55) and random function
  $\langle \mathcal{M} \rangle$ (`Arit.tex`, lines 57–78): `ProbabilisticTM`, `ptmStep`,
  `ptmTrace`, `ptmRandomFunction`, `IsComputableRandomFunction`.
- Proposition 1 (``, `Arit.tex`, lines 320–322): PTM-to-$\mathcal{PR}$ half
  `inPR_of_isComputableRandomFunction`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12124

open scoped ENNReal

section GillPTM

/-- Canonical 4-stack emulator alphabet `Bool × (K' → Option Γ')` used by Mathlib's
`PartrecToTM2` / `TM2to1` / `TM1to0` pipeline for natural-number lists. -/
abbrev PTMBaseSym : Type :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')

private def ptmBaseSymEquivTuple :
    PTMBaseSym ≃
      Bool × Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ' ×
        Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ' where
  toFun s := (s.1, s.2 .main, s.2 .rev, s.2 .aux, s.2 .stack)
  invFun t := (t.1, fun k ↦ match k with
    | .main => t.2.1
    | .rev => t.2.2.1
    | .aux => t.2.2.2.1
    | .stack => t.2.2.2.2)
  left_inv s := by
    rcases s with ⟨b, f⟩
    refine Prod.ext rfl (funext fun k ↦ ?_)
    cases k <;> rfl
  right_inv t := by rcases t with ⟨b, m, r, a, st⟩; rfl

/-- Explicit `DecidableEq` witness on `PTMBaseSym`. -/
@[instance_reducible] def decEqPTMBaseSym : DecidableEq PTMBaseSym :=
  ptmBaseSymEquivTuple.decidableEq

/-- Explicit `Fintype` witness on `PTMBaseSym`. -/
@[instance_reducible] def fintypePTMBaseSym : Fintype PTMBaseSym :=
  Fintype.ofEquiv _ ptmBaseSymEquivTuple.symm

private def allOptΓ' : List (Option Turing.PartrecToTM2.Γ') :=
  [none, some .consₗ, some .cons, some .bit0, some .bit1]

private lemma mem_allOptΓ' (x : Option Turing.PartrecToTM2.Γ') : x ∈ allOptΓ' := by
  rcases x with _ | g
  · simp [allOptΓ']
  · cases g <;> simp [allOptΓ']

private def allPTMBaseSyms : List PTMBaseSym :=
  ([false, true].flatMap fun b ↦
    allOptΓ'.flatMap fun m ↦
      allOptΓ'.flatMap fun r ↦
        allOptΓ'.flatMap fun a ↦
          allOptΓ'.map fun st ↦ ptmBaseSymEquivTuple.symm (b, m, r, a, st))

private lemma mem_allPTMBaseSyms (s : PTMBaseSym) : s ∈ allPTMBaseSyms := by
  have hs : ptmBaseSymEquivTuple.symm (ptmBaseSymEquivTuple s) = s :=
    ptmBaseSymEquivTuple.symm_apply_apply s
  rw [← hs]
  rcases h : ptmBaseSymEquivTuple s with ⟨b, m, r, a, st⟩
  simp only [allPTMBaseSyms, List.mem_flatMap, List.mem_map]
  exact ⟨b, by cases b <;> simp, m, mem_allOptΓ' m, r, mem_allOptΓ' r,
    a, mem_allOptΓ' a, st, mem_allOptΓ' st, rfl⟩

/-- Single deterministic transition branch `(q', a', mv)` of a one-tape Turing machine: next state
`q'`, written tape-cell content `a' ∈ Sym ∪ {blank}`, and head motion `mv ∈ {left, right, stay}`. -/
abbrev PTMStep (Q Sym : Type) : Type :=
  Q × Option Sym × Option Turing.Dir

/-- Gill's one-tape probabilistic Turing machine `(Q, Σ, δ, q₀, Q_f)` (`Arit.tex`, lines 50–55),
equipped with an embedding `ioSym` of `PTMBaseSym` into its tape alphabet `Σ` for canonical
natural-number tuple input and natural-number output. -/
structure ProbabilisticTM where
  /-- Finite set of states `Q`. -/
  State : Type
  /-- Finiteness witness for the state space `Q`. -/
  [fintypeState : Fintype State]
  /-- Decidable equality on the state space `Q`. -/
  [decEqState : DecidableEq State]
  /-- Finite tape alphabet `Σ`. -/
  Symbol : Type
  /-- Finiteness witness for the tape alphabet `Σ`. -/
  [fintypeSymbol : Fintype Symbol]
  /-- Decidable equality on the tape alphabet `Σ`. -/
  [decEqSymbol : DecidableEq Symbol]
  /-- Embedding of the canonical input/output symbols into `Σ`. -/
  ioSym : PTMBaseSym ↪ Symbol
  /-- Probabilistic transition function `δ` specifying two equally-likely transition steps on
  every `(q, a) ∈ Q × (Σ ∪ {blank})`. -/
  trans : State → Option Symbol → PTMStep State Symbol × PTMStep State Symbol
  /-- Initial state `q₀ ∈ Q`. -/
  initState : State
  /-- Set of final halting states `Q_f ⊆ Q`. -/
  finalStates : Finset State

attribute [local instance] ProbabilisticTM.fintypeState ProbabilisticTM.decEqState
  ProbabilisticTM.fintypeSymbol ProbabilisticTM.decEqSymbol

/-- Instantaneous configuration `(q, T)` of a Gill probabilistic Turing machine `M`. -/
abbrev PTMCfg (M : ProbabilisticTM) : Type :=
  M.State × Turing.Tape (Option M.Symbol)

/-- Move a Turing tape by `Option Turing.Dir` (`none` means stay in place). -/
def ptmMoveTape {α : Type*} [Inhabited α] (mv : Option Turing.Dir) (T : Turing.Tape α) :
    Turing.Tape α :=
  match mv with
  | some d => T.move d
  | none => T

@[simp] lemma ptmMoveTape_none {α : Type*} [Inhabited α] (T : Turing.Tape α) :
    ptmMoveTape none T = T := by rfl

@[simp] lemma ptmMoveTape_some {α : Type*} [Inhabited α] (d : Turing.Dir) (T : Turing.Tape α) :
    ptmMoveTape (some d) T = T.move d := by rfl

/-- Single-step execution of `M` driven by fair coin bit `b : Bool` (`false` selects branch `.1`,
`true` selects branch `.2`; final states in `M.finalStates` are absorbing). -/
def ptmStep (M : ProbabilisticTM) (b : Bool) (c : PTMCfg M) : PTMCfg M := by
  classical
  exact if c.1 ∈ M.finalStates then
    c
  else
    let s := if b then (M.trans c.1 c.2.head).2 else (M.trans c.1 c.2.head).1
    (s.1, ptmMoveTape s.2.2 (c.2.write s.2.1))

lemma ptmStep_def (M : ProbabilisticTM) (b : Bool) (c : PTMCfg M) :
    ptmStep M b c = by
      classical
      exact if c.1 ∈ M.finalStates then c
      else
        let s := if b then (M.trans c.1 c.2.head).2 else (M.trans c.1 c.2.head).1
        (s.1, ptmMoveTape s.2.2 (c.2.write s.2.1)) := by rfl

@[simp] lemma ptmStep_of_mem_finalStates (M : ProbabilisticTM) (b : Bool) {c : PTMCfg M}
    (hc : c.1 ∈ M.finalStates) : ptmStep M b c = c := by
  simp [ptmStep, hc]

@[simp] lemma ptmStep_of_not_mem_finalStates (M : ProbabilisticTM) (b : Bool) {c : PTMCfg M}
    (hc : c.1 ∉ M.finalStates) :
    ptmStep M b c =
      let s := if b then (M.trans c.1 c.2.head).2 else (M.trans c.1 c.2.head).1
      (s.1, ptmMoveTape s.2.2 (c.2.write s.2.1)) := by
  simp [ptmStep, hc]

/-- Infinite execution trace of `M` from configuration `c` along coin stream `ω : CantorSpace`. -/
def ptmTrace (M : ProbabilisticTM) (c : PTMCfg M) (ω : CantorSpace) : ℕ → PTMCfg M
  | 0 => c
  | n + 1 => ptmStep M (ω n) (ptmTrace M c ω n)

@[simp] lemma ptmTrace_zero (M : ProbabilisticTM) (c : PTMCfg M) (ω : CantorSpace) :
    ptmTrace M c ω 0 = c := by rfl

@[simp] lemma ptmTrace_succ (M : ProbabilisticTM) (c : PTMCfg M) (ω : CantorSpace) (n : ℕ) :
    ptmTrace M c ω (n + 1) = ptmStep M (ω n) (ptmTrace M c ω n) := by rfl

/-- Finite-word execution of `M` from configuration `c` along coin word `w : List Bool`. -/
def ptmRunWord (M : ProbabilisticTM) (c : PTMCfg M) : List Bool → PTMCfg M
  | [] => c
  | b :: bs => ptmRunWord M (ptmStep M b c) bs

@[simp] lemma ptmRunWord_nil (M : ProbabilisticTM) (c : PTMCfg M) :
    ptmRunWord M c [] = c := by rfl

@[simp] lemma ptmRunWord_cons (M : ProbabilisticTM) (c : PTMCfg M) (b : Bool) (bs : List Bool) :
    ptmRunWord M c (b :: bs) = ptmRunWord M (ptmStep M b c) bs := by rfl

@[simp] lemma ptmRunWord_append (M : ProbabilisticTM) (c : PTMCfg M) (w₁ w₂ : List Bool) :
    ptmRunWord M c (w₁ ++ w₂) = ptmRunWord M (ptmRunWord M c w₁) w₂ := by
  induction w₁ generalizing c with
  | nil => rfl
  | cons b bs ih => exact ih (ptmStep M b c)

lemma ptmRunWord_prefixWord (M : ProbabilisticTM) (c : PTMCfg M) (ω : CantorSpace) (n : ℕ) :
    ptmRunWord M c (Computability.prefixWord ω n) = ptmTrace M c ω n := by
  induction n with
  | zero => simp [Computability.prefixWord_zero]
  | succ n ih => simp [Computability.prefixWord_succ, ih]

lemma ptmTrace_eq_of_mem_finalStates (M : ProbabilisticTM) (c : PTMCfg M) (ω : CantorSpace)
    {t t' : ℕ} (ht : (ptmTrace M c ω t).1 ∈ M.finalStates) (hle : t ≤ t') :
    ptmTrace M c ω t' = ptmTrace M c ω t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ptmTrace_succ, ih, ptmStep_of_mem_finalStates _ _ ht]

/-- Canonical initial tape encoding `xs : List ℕ` on the `.main` stack via `PartrecToTM2.trList`
and `TM2to1.trInit`, mapped into `Option M.Symbol` via `some ∘ M.ioSym`. -/
def ptmInitTape (M : ProbabilisticTM) (xs : List ℕ) : Turing.Tape (Option M.Symbol) :=
  Turing.Tape.mk₁
    ((Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList xs)).map fun s ↦ some (M.ioSym s))

lemma ptmInitTape_def (M : ProbabilisticTM) (xs : List ℕ) :
    ptmInitTape M xs =
      Turing.Tape.mk₁ ((Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList xs)).map
        fun s ↦ some (M.ioSym s)) := by rfl

/-- Extract the `.main`-stack component of a cell `o : Option M.Symbol` (`some none` on blank
`none`, `some (b.2 .main)` when `o = some (M.ioSym b)`, and `none` on non-I/O symbols). -/
def ptmCellMain (M : ProbabilisticTM) :
    Option M.Symbol → Option (Option Turing.PartrecToTM2.Γ')
  | none => some none
  | some sym =>
      (allPTMBaseSyms.find? fun b ↦ decide (M.ioSym b = sym)).map fun b ↦ b.2 .main

@[simp] lemma ptmCellMain_none (M : ProbabilisticTM) :
    ptmCellMain M none = some none := by rfl

@[simp] lemma ptmCellMain_ioSym (M : ProbabilisticTM) (b : PTMBaseSym) :
    ptmCellMain M (some (M.ioSym b)) = some (b.2 .main) := by
  simp only [ptmCellMain]
  have hfind : (allPTMBaseSyms.find? fun b' ↦ decide (M.ioSym b' = M.ioSym b)) = some b := by
    have hmem := mem_allPTMBaseSyms b
    cases h : allPTMBaseSyms.find? fun b' ↦ decide (M.ioSym b' = M.ioSym b) with
    | none =>
      have hall := List.find?_eq_none.mp h b hmem
      simp at hall
    | some b₀ =>
      have hb₀ := List.find?_some h
      simp only [decide_eq_true_eq] at hb₀
      exact congrArg some (M.ioSym.injective hb₀)
  rw [hfind, Option.map_some]

/-- Pointed map lifting `PTMBaseSym` to `Option M.Symbol` while sending the blank symbol `default`
to `none`. -/
def ptmLiftSym (M : ProbabilisticTM) : Turing.PointedMap PTMBaseSym (Option M.Symbol) where
  f b := @ite _ (b = default) (decEqPTMBaseSym b default) none (some (M.ioSym b))
  map_pt' := @ite_eq_left_iff _ _ (decEqPTMBaseSym default default) _ _ |>.mpr fun h ↦ absurd rfl h

@[simp] lemma ptmCellMain_ptmLiftSym (M : ProbabilisticTM) (b : PTMBaseSym) :
    ptmCellMain M (ptmLiftSym M b) = some (b.2 .main) := by
  change ptmCellMain M (@ite _ (b = default) (decEqPTMBaseSym b default) none (some (M.ioSym b))) =
    some (b.2 .main)
  split_ifs with hb
  · subst hb; rfl
  · exact ptmCellMain_ioSym M b

private def decodeStep (M : ProbabilisticTM) (st : Option (ℕ × Bool))
    (o : Option M.Symbol) : Option (ℕ × Bool) :=
  match st with
  | none => none
  | some (acc, true) => some (acc, true)
  | some (acc, false) =>
      match ptmCellMain M o with
      | some (some .bit0) => some (2 * acc, false)
      | some (some .bit1) => some (2 * acc + 1, false)
      | some none => some (acc, true)
      | _ => none

private def decodeMainBits (M : ProbabilisticTM) (l : List (Option M.Symbol)) : Option ℕ :=
  (l.foldl (decodeStep M) (some (0, false))).map Prod.fst

private lemma foldl_decodeStep_replicate_none (M : ProbabilisticTM) (st : Option (ℕ × Bool))
    (n : ℕ) :
    ((List.replicate n (none : Option M.Symbol)).foldl (decodeStep M) st).map Prod.fst =
      st.map Prod.fst := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    rcases st with _ | ⟨acc, done⟩
    · simp [decodeStep, ih]
    · cases done <;> simp [decodeStep, ih]

private lemma decodeMainBits_blankExtends (M : ProbabilisticTM)
    (l₁ l₂ : List (Option M.Symbol)) (h : Turing.BlankExtends l₁ l₂) :
    decodeMainBits M l₁ = decodeMainBits M l₂ := by
  obtain ⟨n, rfl⟩ := h
  simp only [decodeMainBits, List.foldl_append]
  exact (foldl_decodeStep_replicate_none M _ n).symm

/-- Canonical natural-number output decoder on a Gill PTM tape `T`: checks that cell `0` carries
`Γ'.cons` on `.main` and decodes the big-endian binary digits (`bit0`, `bit1`) on `.main` in cells
`1, 2, …` up to the first `.main = none`. -/
def ptmDecodeTape (M : ProbabilisticTM) (T : Turing.Tape (Option M.Symbol)) : Option ℕ :=
  match ptmCellMain M T.head with
  | some (some .cons) => T.right.liftOn (decodeMainBits M) (decodeMainBits_blankExtends M)
  | _ => none

private def evalΓ'Bits : List Turing.PartrecToTM2.Γ' → ℕ → Option ℕ
  | [], acc => some acc
  | .bit0 :: bs, acc => evalΓ'Bits bs (2 * acc)
  | .bit1 :: bs, acc => evalΓ'Bits bs (2 * acc + 1)
  | .cons :: _, _ => none
  | .consₗ :: _, _ => none

private lemma evalΓ'Bits_append_bit0 (bs : List Turing.PartrecToTM2.Γ') (acc : ℕ) :
    evalΓ'Bits (bs ++ [.bit0]) acc = (evalΓ'Bits bs acc).map (2 * ·) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [evalΓ'Bits, ih]

private lemma evalΓ'Bits_append_bit1 (bs : List Turing.PartrecToTM2.Γ') (acc : ℕ) :
    evalΓ'Bits (bs ++ [.bit1]) acc = (evalΓ'Bits bs acc).map (2 * · + 1) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [evalΓ'Bits, ih]

private lemma evalΓ'Bits_trPosNum_reverse (p : PosNum) :
    evalΓ'Bits (Turing.PartrecToTM2.trPosNum p).reverse 0 = some (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [Turing.PartrecToTM2.trPosNum, List.reverse_cons, evalΓ'Bits_append_bit0, ih,
      Option.map_some, PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [Turing.PartrecToTM2.trPosNum, List.reverse_cons, evalΓ'Bits_append_bit1, ih,
      Option.map_some, PosNum.cast_bit1, two_mul]

private lemma nat_cast_num_toNat (n : ℕ) : ((n : Num) : ℕ) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, Num.add_to_nat, ih]; rfl

private lemma evalΓ'Bits_trNat_reverse (y : ℕ) :
    evalΓ'Bits (Turing.PartrecToTM2.trNat y).reverse 0 = some y := by
  rw [Turing.PartrecToTM2.trNat]
  have hy := nat_cast_num_toNat y
  rcases h : (y : Num) with _ | p
  · rw [h] at hy; subst hy; rfl
  · rw [h] at hy; subst hy; exact evalΓ'Bits_trPosNum_reverse p

private lemma foldl_decodeStep_done (M : ProbabilisticTM) (acc : ℕ)
    (rest : List (Option M.Symbol)) :
    rest.foldl (decodeStep M) (some (acc, true)) = some (acc, true) := by
  induction rest with
  | nil => rfl
  | cons _ rs ih => exact ih

private lemma foldl_decodeStep_of_bits (M : ProbabilisticTM) :
    ∀ (bs : List Turing.PartrecToTM2.Γ') (r : List (Option M.Symbol)) (acc : ℕ)
      (_ : ∀ b ∈ bs, b = .bit0 ∨ b = .bit1) (hlen : bs.length < r.length),
      (∀ i (hi : i < bs.length),
        ptmCellMain M (r[i]'(Nat.lt_trans hi hlen)) = some (some bs[i])) →
      ptmCellMain M (r[bs.length]'hlen) = some none →
      (r.foldl (decodeStep M) (some (acc, false))).map Prod.fst = evalΓ'Bits bs acc
  | [], r, acc, _, hlen, _, hstop => by
    rcases r with _ | ⟨o, rs⟩
    · simp at hlen
    · simp only [List.length_nil, List.getElem_cons_zero] at hstop
      rw [List.foldl_cons, decodeStep, hstop, foldl_decodeStep_done]
      rfl
  | b :: bs, r, acc, hbs, hlen, hmatch, hstop => by
    rcases r with _ | ⟨o, rs⟩
    · simp at hlen
    · have hb0 : ptmCellMain M o = some (some b) := hmatch 0 (Nat.zero_lt_succ _)
      have hbs' : ∀ x ∈ bs, x = .bit0 ∨ x = .bit1 := fun x hx ↦ hbs x (List.mem_cons_of_mem b hx)
      have hlen' : bs.length < rs.length := Nat.lt_of_succ_lt_succ hlen
      have hmatch' : ∀ i (hi : i < bs.length),
          ptmCellMain M (rs[i]'(Nat.lt_trans hi hlen')) = some (some bs[i]) :=
        fun i hi ↦ hmatch (i + 1) (Nat.succ_lt_succ hi)
      have hstop' : ptmCellMain M (rs[bs.length]'hlen') = some none := hstop
      rcases hbs b (List.mem_cons_self) with rfl | rfl
      · simpa [List.foldl_cons, decodeStep, hb0, evalΓ'Bits] using
          foldl_decodeStep_of_bits M bs rs (2 * acc) hbs' hlen' hmatch' hstop'
      · simpa [List.foldl_cons, decodeStep, hb0, evalΓ'Bits] using
          foldl_decodeStep_of_bits M bs rs (2 * acc + 1) hbs' hlen' hmatch' hstop'

lemma trNat_bits_only (y : ℕ) :
    ∀ b ∈ (Turing.PartrecToTM2.trNat y).reverse, b = .bit0 ∨ b = .bit1 := by
  intro b hb
  have hne := Turing.PartrecToTM2.trNat_natEnd y b (List.mem_reverse.mp hb)
  cases b <;> simp [Turing.PartrecToTM2.natEnd] at hne ⊢

lemma tape_map_nth {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (f : Turing.PointedMap Γ₁ Γ₂) (T : Turing.Tape Γ₁) (i : ℤ) :
    (T.map f).nth i = f (T.nth i) := by
  rcases i with (_ | n) | n <;> simp [Turing.Tape.nth, Turing.Tape.map]

lemma trCfg_halt_nth_main {y : ℕ} {v : Option Turing.PartrecToTM2.Γ'}
    {T₀ : Turing.Tape PTMBaseSym}
    (hcfg : Turing.TM2to1.TrCfg (Turing.PartrecToTM2.halt [y]) ⟨none, v, T₀⟩) (i : ℕ) :
    (T₀.nth i).2 .main = (Turing.PartrecToTM2.trList [y]).reverse[i]? := by
  cases hcfg with
  | mk L hL =>
    rw [Turing.Tape.mk'_nth_nat, Turing.TM2to1.addBottom_nth_snd,
      Turing.TM2to1.stk_nth_val i (hL .main)]
    rfl

/-- General decoding theorem: any Gill PTM tape `T` whose `.main` cells at nonnegative positions
agree with a `TM2to1` halting tape `T₀` for `PartrecToTM2.halt [y]` decodes to `some y`. -/
theorem ptmDecodeTape_of_trCfg_halt_of_nth (M : ProbabilisticTM) {y : ℕ}
    {v : Option Turing.PartrecToTM2.Γ'} {T₀ : Turing.Tape PTMBaseSym}
    (hcfg : Turing.TM2to1.TrCfg (Turing.PartrecToTM2.halt [y]) ⟨none, v, T₀⟩)
    {T : Turing.Tape (Option M.Symbol)}
    (hnth : ∀ i : ℕ, ptmCellMain M (T.nth i) = some ((T₀.nth i).2 .main)) :
    ptmDecodeTape M T = some y := by
  have hrev : (Turing.PartrecToTM2.trList [y]).reverse =
      .cons :: (Turing.PartrecToTM2.trNat y).reverse := by
    simp [Turing.PartrecToTM2.trList]
  have h0 : ptmCellMain M T.head = some (some .cons) := by
    have := hnth 0
    rw [trCfg_halt_nth_main hcfg 0, hrev] at this
    simpa using this
  simp only [ptmDecodeTape, h0]
  generalize hr : T.right = R
  revert hr hnth
  refine Turing.ListBlank.induction_on R fun l hnth hr ↦ ?_
  let bs := (Turing.PartrecToTM2.trNat y).reverse
  let r := l ++ List.replicate (bs.length + 1) (none : Option M.Symbol)
  have hbe : Turing.BlankExtends l r := ⟨bs.length + 1, rfl⟩
  change decodeMainBits M l = some y
  rw [decodeMainBits_blankExtends M l r hbe]
  have hr_mk : Turing.ListBlank.mk r = Turing.ListBlank.mk l := Quotient.sound' (Or.inr hbe)
  have hlen : bs.length < r.length := by simp [r]; omega
  have hr_cell : ∀ i (hi : i < r.length),
      ptmCellMain M (r[i]'hi) = some (bs[i]?) := by
    intro i hi
    have hget : r[i]'hi = (Turing.ListBlank.mk r).nth i := by
      rw [Turing.ListBlank.nth_mk, List.getI_eq_getElem _ hi]
    rw [hget, hr_mk, ← hr]
    have hsucc := hnth (i + 1)
    rw [trCfg_halt_nth_main hcfg (i + 1), hrev, List.getElem?_cons_succ] at hsucc
    simpa [Turing.Tape.nth, bs] using hsucc
  have hmatch : ∀ i (hi : i < bs.length),
      ptmCellMain M (r[i]'(Nat.lt_trans hi hlen)) = some (some bs[i]) := by
    intro i hi
    rw [hr_cell i (Nat.lt_trans hi hlen), List.getElem?_eq_getElem hi]
  have hstop : ptmCellMain M (r[bs.length]'hlen) = some none := by
    rw [hr_cell bs.length hlen, List.getElem?_eq_none le_rfl]
  change (r.foldl (decodeStep M) (some (0, false))).map Prod.fst = some y
  rw [foldl_decodeStep_of_bits M bs r 0 (trNat_bits_only y) hlen hmatch hstop]
  exact evalΓ'Bits_trNat_reverse y

/-- Canonical output decoding soundness: whenever `TM2to1.TrCfg (PartrecToTM2.halt [y])` holds of
`⟨none, v, T₀⟩`, lifting `T₀` to `Option M.Symbol` via `ptmLiftSym M` decodes to `some y`. -/
theorem ptmDecodeTape_of_trCfg_halt (M : ProbabilisticTM) {y : ℕ}
    {v : Option Turing.PartrecToTM2.Γ'} {T₀ : Turing.Tape PTMBaseSym}
    (hcfg : Turing.TM2to1.TrCfg (Turing.PartrecToTM2.halt [y]) ⟨none, v, T₀⟩) :
    ptmDecodeTape M (T₀.map (ptmLiftSym M)) = some y :=
  ptmDecodeTape_of_trCfg_halt_of_nth M hcfg fun i ↦ by
    rw [tape_map_nth, ptmCellMain_ptmLiftSym]

/-- Halting event of `M` on $m$-tuple `xs` with output `y`: coin streams `ω` reaching a final state
for the first time at some step `t` with decoded tape output `some y`. -/
def ptmHaltSet (M : ProbabilisticTM) {m : ℕ} (xs : List.Vector ℕ m) (y : ℕ) : Set CantorSpace :=
  let c₀ : PTMCfg M := (M.initState, ptmInitTape M xs.toList)
  {ω : CantorSpace | ∃ t : ℕ,
    (ptmTrace M c₀ ω t).1 ∈ M.finalStates ∧
    (∀ j < t, (ptmTrace M c₀ ω j).1 ∉ M.finalStates) ∧
    ptmDecodeTape M (ptmTrace M c₀ ω t).2 = some y}

/-- Halting event of `M` starting from arbitrary configuration `c` with decoded output `y`. -/
def ptmHaltsFrom (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) : Set CantorSpace :=
  {ω : CantorSpace | ∃ t : ℕ,
    (ptmTrace M c ω t).1 ∈ M.finalStates ∧
    (∀ j < t, (ptmTrace M c ω j).1 ∉ M.finalStates) ∧
    ptmDecodeTape M (ptmTrace M c ω t).2 = some y}

lemma ptmHaltSet_eq_ptmHaltsFrom (M : ProbabilisticTM) {m : ℕ} (xs : List.Vector ℕ m)
    (y : ℕ) : ptmHaltSet M xs y = ptmHaltsFrom M (M.initState, ptmInitTape M xs.toList) y := by rfl

private lemma mem_ptmHaltsFrom_iff_exists (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ)
    (ω : CantorSpace) :
    ω ∈ ptmHaltsFrom M c y ↔
      ∃ t : ℕ, (ptmTrace M c ω t).1 ∈ M.finalStates ∧
        ptmDecodeTape M (ptmTrace M c ω t).2 = some y := by
  refine ⟨fun ⟨t, ht, _, hdec⟩ ↦ ⟨t, ht, hdec⟩, fun ⟨t, ht, hdec⟩ ↦ ?_⟩
  classical
  have hex : ∃ k : ℕ, (ptmTrace M c ω k).1 ∈ M.finalStates := ⟨t, ht⟩
  let t₀ := Nat.find hex
  have ht₀ : (ptmTrace M c ω t₀).1 ∈ M.finalStates := Nat.find_spec hex
  have hle : t₀ ≤ t := Nat.find_min' hex ht
  have heq := ptmTrace_eq_of_mem_finalStates M c ω ht₀ hle
  exact ⟨t₀, ht₀, fun j hj ↦ Nat.find_min hex hj, heq ▸ hdec⟩

/-- Absorbing-state characterization of `ptmHaltSet`. -/
theorem mem_ptmHaltSet_iff_exists (M : ProbabilisticTM) {m : ℕ} (xs : List.Vector ℕ m) (y : ℕ)
    (ω : CantorSpace) :
    ω ∈ ptmHaltSet M xs y ↔
      ∃ t : ℕ,
        (ptmTrace M (M.initState, ptmInitTape M xs.toList) ω t).1 ∈ M.finalStates ∧
        ptmDecodeTape M (ptmTrace M (M.initState, ptmInitTape M xs.toList) ω t).2 = some y :=
  mem_ptmHaltsFrom_iff_exists M _ y ω

private def minHaltWords (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) : Set (List Bool) :=
  {w : List Bool |
    (ptmRunWord M c w).1 ∈ M.finalStates ∧
    (∀ j < w.length, (ptmRunWord M c (w.take j)).1 ∉ M.finalStates) ∧
    ptmDecodeTape M (ptmRunWord M c w).2 = some y}

private lemma isPrefixFree_minHaltWords (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) :
    InformationTheory.IsPrefixFree (minHaltWords M c y) := by
  intro w₁ hw₁ w₂ hw₂ hpref
  by_contra hne
  have hlt : w₁.length < w₂.length :=
    lt_of_le_of_ne hpref.length_le fun hlen ↦ hne (List.IsPrefix.eq_of_length hpref hlen)
  obtain ⟨u, rfl⟩ := hpref
  have htake : (w₁ ++ u).take w₁.length = w₁ := by simp
  have hnot := hw₂.2.1 w₁.length hlt
  rw [htake] at hnot
  exact hnot hw₁.1

private lemma ptmHaltsFrom_eq_biUnion (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) :
    ptmHaltsFrom M c y = ⋃ w ∈ minHaltWords M c y, PiNat.wordCylinder w := by
  ext ω
  simp only [ptmHaltsFrom, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
    Computability.mem_wordCylinder_iff_prefixWord]
  refine ⟨fun ⟨t, ht, hmin, hdec⟩ ↦ ?_, fun ⟨w, ⟨hw, hmin, hdec⟩, hpref⟩ ↦ ?_⟩
  · refine ⟨Computability.prefixWord ω t, ⟨?_, ?_, ?_⟩, by rw [Computability.length_prefixWord]⟩
    · rwa [ptmRunWord_prefixWord]
    · intro j hj
      rw [Computability.length_prefixWord] at hj
      rw [Computability.take_prefixWord ω (Nat.le_of_lt hj), ptmRunWord_prefixWord]
      exact hmin j hj
    · rwa [ptmRunWord_prefixWord]
  · refine ⟨w.length, ?_, ?_, ?_⟩
    · rwa [← ptmRunWord_prefixWord, hpref]
    · intro j hj
      have htake : Computability.prefixWord ω j = w.take j := by
        rw [← Computability.take_prefixWord ω (m := j) (n := w.length) (Nat.le_of_lt hj), hpref]
      rw [← ptmRunWord_prefixWord, htake]
      exact hmin j hj
    · rwa [← ptmRunWord_prefixWord, hpref]

private lemma measurableSet_ptmHaltsFrom (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) :
    MeasurableSet (ptmHaltsFrom M c y) := by
  rw [ptmHaltsFrom_eq_biUnion]
  exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ PiNat.measurableSet_wordCylinder w

/-- Every halting event `ptmHaltSet M xs y` is measurable in Cantor space. -/
theorem measurableSet_ptmHaltSet (M : ProbabilisticTM) {m : ℕ} (xs : List.Vector ℕ m) (y : ℕ) :
    MeasurableSet (ptmHaltSet M xs y) :=
  measurableSet_ptmHaltsFrom M (M.initState, ptmInitTape M xs.toList) y

/-- Distinct outputs `y₁ ≠ y₂` yield disjoint halting events `ptmHaltSet M xs y₁` and
`ptmHaltSet M xs y₂`. -/
theorem pairwise_disjoint_ptmHaltSet (M : ProbabilisticTM) {m : ℕ} (xs : List.Vector ℕ m) :
    Pairwise (Function.onFun Disjoint (ptmHaltSet M xs)) := by
  intro y₁ y₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_ptmHaltSet_iff_exists] at h₁ h₂
  obtain ⟨t₁, ht₁, hd₁⟩ := h₁
  obtain ⟨t₂, ht₂, hd₂⟩ := h₂
  let c₀ : PTMCfg M := (M.initState, ptmInitTape M xs.toList)
  have heq₁ := ptmTrace_eq_of_mem_finalStates M c₀ ω ht₁ (le_max_left t₁ t₂)
  have heq₂ := ptmTrace_eq_of_mem_finalStates M c₀ ω ht₂ (le_max_right t₁ t₂)
  have hsome : some y₁ = some y₂ := by rw [← hd₁, ← heq₁, heq₂, hd₂]
  exact hne (Option.some.inj hsome)

private lemma tsum_fairCoinMeasure_ptmHaltSet_le_one (M : ProbabilisticTM) {m : ℕ}
    (xs : List.Vector ℕ m) :
    (∑' y : ℕ, Computability.fairCoinMeasure (ptmHaltSet M xs y)) ≤ 1 := by
  rw [← MeasureTheory.measure_iUnion (pairwise_disjoint_ptmHaltSet M xs)
    (measurableSet_ptmHaltSet M xs)]
  exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans
    Computability.fairCoinMeasure_univ.le

/-- The $m$-ary random function
$\langle \mathcal{M} \rangle : \mathbb{N}^m \to \mathcal{D}(\mathbb{N})$
computed by a Gill probabilistic Turing machine `M` (`Arit.tex`, lines 60–65). -/
noncomputable def ptmRandomFunction (M : ProbabilisticTM) (m : ℕ) : RandomFunction m :=
  fun xs ↦ PseudoDist.ofENNReal
    (fun y ↦ Computability.fairCoinMeasure (ptmHaltSet M xs y))
    (tsum_fairCoinMeasure_ptmHaltSet_le_one M xs)

@[simp] theorem ptmRandomFunction_apply (M : ProbabilisticTM) (m : ℕ)
    (xs : List.Vector ℕ m) (y : ℕ) :
    ptmRandomFunction M m xs y = Computability.fairCoinMeasure.real (ptmHaltSet M xs y) := by
  rw [ptmRandomFunction, PseudoDist.ofENNReal_apply, MeasureTheory.measureReal_def]

/-- An $m$-ary random function `f` is computable iff `ptmRandomFunction M m = f` for some Gill
probabilistic Turing machine `M` (`Arit.tex`, lines 74–78). -/
def IsComputableRandomFunction {m : ℕ} (f : RandomFunction m) : Prop :=
  ∃ M : ProbabilisticTM, ptmRandomFunction M m = f

lemma isComputableRandomFunction_def {m : ℕ} (f : RandomFunction m) :
    IsComputableRandomFunction f ↔ ∃ M : ProbabilisticTM, ptmRandomFunction M m = f := Iff.rfl

private lemma fairCoinMeasure_ptmHaltsFrom_eq_tsum (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsFrom M c y) =
      ∑' w : minHaltWords M c y, (2 : ℝ≥0∞)⁻¹ ^ w.1.length := by
  rw [ptmHaltsFrom_eq_biUnion,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree (isPrefixFree_minHaltWords M c y)]

lemma fairCoinMeasure_ptmHaltsFrom_of_final (M : ProbabilisticTM) {c : PTMCfg M}
    (hc : c.1 ∈ M.finalStates) (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsFrom M c y) =
      if ptmDecodeTape M c.2 = some y then 1 else 0 := by
  have hset : ptmHaltsFrom M c y = if ptmDecodeTape M c.2 = some y then Set.univ else ∅ := by
    ext ω
    rw [mem_ptmHaltsFrom_iff_exists]
    by_cases hd : ptmDecodeTape M c.2 = some y
    · simp only [hd, ↓reduceIte, Set.mem_univ, iff_true]
      exact ⟨0, hc, hd⟩
    · simp only [hd, ↓reduceIte, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t _
      have heq := ptmTrace_eq_of_mem_finalStates M c ω (t := 0) hc (Nat.zero_le t)
      rw [heq]; exact hd
  rw [hset]
  split_ifs <;> simp

/-- Bounded-step halting event of `M` from configuration `c` within `K` steps with output `y`. -/
def ptmHaltsWithin (M : ProbabilisticTM) (K : ℕ) (c : PTMCfg M) (y : ℕ) :
    Set CantorSpace :=
  {ω : CantorSpace |
    (ptmTrace M c ω K).1 ∈ M.finalStates ∧ ptmDecodeTape M (ptmTrace M c ω K).2 = some y}

lemma ptmHaltsWithin_mono (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) :
    Monotone (fun K ↦ ptmHaltsWithin M K c y) := by
  intro K₁ K₂ hle ω ⟨hfin, hdec⟩
  have heq := ptmTrace_eq_of_mem_finalStates M c ω hfin hle
  exact ⟨heq ▸ hfin, heq ▸ hdec⟩

private lemma iUnion_ptmHaltsWithin (M : ProbabilisticTM) (c : PTMCfg M) (y : ℕ) :
    (⋃ K : ℕ, ptmHaltsWithin M K c y) = ptmHaltsFrom M c y := by
  ext ω
  simp only [Set.mem_iUnion, ptmHaltsWithin, Set.mem_ofPred_eq, mem_ptmHaltsFrom_iff_exists]

private lemma ptmHaltsWithin_eq_biUnion (M : ProbabilisticTM) (K : ℕ) (c : PTMCfg M) (y : ℕ) :
    ptmHaltsWithin M K c y =
      ⋃ w ∈ (Computability.wordsOfLength K).filter (fun w ↦
        decide ((ptmRunWord M c w).1 ∈ M.finalStates ∧
          ptmDecodeTape M (ptmRunWord M c w).2 = some y)),
        PiNat.wordCylinder w := by
  ext ω
  simp only [ptmHaltsWithin, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_filter,
    Computability.mem_wordsOfLength, decide_eq_true_eq, exists_prop,
    Computability.mem_wordCylinder_iff_prefixWord]
  refine ⟨fun h ↦ ⟨Computability.prefixWord ω K, ⟨Computability.length_prefixWord ω K, ?_⟩,
    by rw [Computability.length_prefixWord]⟩, fun ⟨w, ⟨hlen_w, hw⟩, hpref⟩ ↦ ?_⟩
  · rwa [ptmRunWord_prefixWord]
  · subst hlen_w; rwa [← ptmRunWord_prefixWord, hpref]

private lemma measurableSet_ptmHaltsWithin (M : ProbabilisticTM) (K : ℕ) (c : PTMCfg M)
    (y : ℕ) : MeasurableSet (ptmHaltsWithin M K c y) := by
  rw [ptmHaltsWithin_eq_biUnion]
  exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ PiNat.measurableSet_wordCylinder w

lemma fairCoinMeasure_ptmHaltsFrom_eq_iSup (M : ProbabilisticTM) (c : PTMCfg M)
    (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsFrom M c y) =
      ⨆ K : ℕ, Computability.fairCoinMeasure (ptmHaltsWithin M K c y) := by
  rw [← iUnion_ptmHaltsWithin, (ptmHaltsWithin_mono M c y).measure_iUnion]

lemma fairCoinMeasure_ptmHaltsWithin_zero_of_not_final (M : ProbabilisticTM)
    {c : PTMCfg M} (hc : c.1 ∉ M.finalStates) (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsWithin M 0 c y) = 0 := by
  have hemp : ptmHaltsWithin M 0 c y = ∅ := by
    ext ω; simp [ptmHaltsWithin, hc]
  simp [hemp]

lemma fairCoinMeasure_ptmHaltsWithin_of_final (M : ProbabilisticTM) (K : ℕ)
    {c : PTMCfg M} (hc : c.1 ∈ M.finalStates) (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsWithin M K c y) =
      if ptmDecodeTape M c.2 = some y then 1 else 0 := by
  have hset : ptmHaltsWithin M K c y = if ptmDecodeTape M c.2 = some y then Set.univ else ∅ := by
    ext ω
    have heq := ptmTrace_eq_of_mem_finalStates M c ω (t := 0) hc (Nat.zero_le K)
    simp only [ptmHaltsWithin, Set.mem_ofPred_eq, heq, ptmTrace_zero, hc, true_and]
    split_ifs with hd <;> simp [hd]
  rw [hset]
  split_ifs <;> simp

lemma fairCoinMeasure_ptmHaltsWithin_succ (M : ProbabilisticTM) (K : ℕ)
    (c : PTMCfg M) (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsWithin M (K + 1) c y) =
      (2 : ℝ≥0∞)⁻¹ * Computability.fairCoinMeasure (ptmHaltsWithin M K (ptmStep M false c) y) +
      (2 : ℝ≥0∞)⁻¹ * Computability.fairCoinMeasure (ptmHaltsWithin M K (ptmStep M true c) y) := by
  classical
  let S (k : ℕ) (c' : PTMCfg M) : Finset (List Bool) :=
    ((Computability.wordsOfLength k).toFinset).filter fun w ↦
      (ptmRunWord M c' w).1 ∈ M.finalStates ∧ ptmDecodeTape M (ptmRunWord M c' w).2 = some y
  have hmeas : ∀ k c',
      Computability.fairCoinMeasure (ptmHaltsWithin M k c' y) =
        ((S k c').card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k c'
    have heq : ptmHaltsWithin M k c' y = wordCylinderOfFinset (S k c') := by
      rw [ptmHaltsWithin_eq_biUnion, wordCylinderOfFinset_def]
      ext ω; simp [S]
    rw [heq, fairCoinMeasure_wordCylinderOfFinset (n := k) fun w hw ↦ by
      simpa [S, Computability.mem_wordsOfLength] using (Finset.mem_filter.mp hw).1]
  have hS_eq : S (K + 1) c =
      (S K (ptmStep M false c)).image (false :: ·) ∪
        (S K (ptmStep M true c)).image (true :: ·) := by
    ext w
    simp only [S, Finset.mem_filter, List.mem_toFinset, Computability.mem_wordsOfLength,
      Finset.mem_union, Finset.mem_image]
    rcases w with _ | ⟨b, w'⟩
    · simp
    · cases b <;> simp [ptmRunWord_cons]
  have hdisj : Disjoint ((S K (ptmStep M false c)).image (false :: ·))
      ((S K (ptmStep M true c)).image (true :: ·)) := by
    rw [Finset.disjoint_left]
    rintro _ h₀ h₁
    rcases Finset.mem_image.mp h₀ with ⟨w₀, _, rfl⟩
    rcases Finset.mem_image.mp h₁ with ⟨w₁, _, heq⟩
    cases heq
  have hinj : ∀ b : Bool, Function.Injective (b :: ·) := fun _ _ _ h ↦ (List.cons.inj h).2
  rw [hmeas (K + 1) c, hmeas K (ptmStep M false c), hmeas K (ptmStep M true c), hS_eq,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (hinj false),
    Finset.card_image_of_injective _ (hinj true), Nat.cast_add, pow_succ', add_mul]
  ring

lemma fairCoinMeasure_ptmHaltsWithin_det (M : ProbabilisticTM) (K : ℕ)
    {c c' : PTMCfg M}
    (hf : ptmStep M false c = c') (ht : ptmStep M true c = c') (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsWithin M (K + 1) c y) =
      Computability.fairCoinMeasure (ptmHaltsWithin M K c' y) := by
  rw [fairCoinMeasure_ptmHaltsWithin_succ M K c y, hf, ht, ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

lemma monotone_iSup_add {u v : ℕ → ℝ≥0∞} (hu : Monotone u) (hv : Monotone v) :
    (⨆ K : ℕ, (u K + v K)) = (⨆ K : ℕ, u K) + (⨆ K : ℕ, v K) := by
  refine le_antisymm (iSup_le fun K ↦ add_le_add (le_iSup u K) (le_iSup v K)) ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun j ↦ ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun i ↦ ?_
  exact (add_le_add (hu (le_max_left i j)) (hv (le_max_right i j))).trans
    (le_iSup (fun K ↦ u K + v K) (max i j))

lemma fairCoinMeasure_ptmHaltsFrom_step (M : ProbabilisticTM) {c : PTMCfg M}
    (hc : c.1 ∉ M.finalStates) (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsFrom M c y) =
      (2 : ℝ≥0∞)⁻¹ * Computability.fairCoinMeasure (ptmHaltsFrom M (ptmStep M false c) y) +
      (2 : ℝ≥0∞)⁻¹ * Computability.fairCoinMeasure (ptmHaltsFrom M (ptmStep M true c) y) := by
  have hshift : (⨆ K : ℕ, Computability.fairCoinMeasure (ptmHaltsWithin M K c y)) =
      ⨆ K : ℕ, Computability.fairCoinMeasure (ptmHaltsWithin M (K + 1) c y) := by
    refine le_antisymm (iSup_le fun K ↦ ?_) (iSup_le fun K ↦
      le_iSup (fun k ↦ Computability.fairCoinMeasure (ptmHaltsWithin M k c y)) (K + 1))
    rcases K with _ | K
    · simp [fairCoinMeasure_ptmHaltsWithin_zero_of_not_final M hc y]
    · exact le_iSup (fun k ↦ Computability.fairCoinMeasure (ptmHaltsWithin M (k + 1) c y)) K
  rw [fairCoinMeasure_ptmHaltsFrom_eq_iSup M c y, hshift]
  simp_rw [fun K ↦ fairCoinMeasure_ptmHaltsWithin_succ M K c y]
  have hm₀ : Monotone (fun K ↦ (2 : ℝ≥0∞)⁻¹ *
      Computability.fairCoinMeasure (ptmHaltsWithin M K (ptmStep M false c) y)) :=
    fun _ _ h ↦ mul_le_mul_right (MeasureTheory.measure_mono (ptmHaltsWithin_mono M _ y h)) _
  have hm₁ : Monotone (fun K ↦ (2 : ℝ≥0∞)⁻¹ *
      Computability.fairCoinMeasure (ptmHaltsWithin M K (ptmStep M true c) y)) :=
    fun _ _ h ↦ mul_le_mul_right (MeasureTheory.measure_mono (ptmHaltsWithin_mono M _ y h)) _
  rw [monotone_iSup_add hm₀ hm₁, ← ENNReal.mul_iSup, ← ENNReal.mul_iSup,
    ← fairCoinMeasure_ptmHaltsFrom_eq_iSup, ← fairCoinMeasure_ptmHaltsFrom_eq_iSup]

lemma fairCoinMeasure_ptmHaltsFrom_det (M : ProbabilisticTM) {c c' : PTMCfg M}
    (hc : c.1 ∉ M.finalStates) (hf : ptmStep M false c = c') (ht : ptmStep M true c = c')
    (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsFrom M c y) =
      Computability.fairCoinMeasure (ptmHaltsFrom M c' y) := by
  rw [fairCoinMeasure_ptmHaltsFrom_step M hc y, hf, ht, ← add_mul, ENNReal.inv_two_add_inv_two,
    one_mul]

end GillPTM

section PTMToPR

attribute [local instance] ProbabilisticTM.fintypeState ProbabilisticTM.decEqState
  ProbabilisticTM.fintypeSymbol ProbabilisticTM.decEqSymbol

private noncomputable local instance instPrimcodablePTMState (M : ProbabilisticTM) :
    Primcodable M.State :=
  Primcodable.ofEquiv (Fin (Fintype.card M.State)) (Fintype.equivFin M.State)

private noncomputable local instance instPrimcodablePTMSymbol (M : ProbabilisticTM) :
    Primcodable M.Symbol :=
  Primcodable.ofEquiv (Fin (Fintype.card M.Symbol)) (Fintype.equivFin M.Symbol)

private def lookupList {α β : Type*} [DecidableEq α] (dflt : β) (g : α → β) : List α → α → β
  | [], _ => dflt
  | a :: as, x => if x = a then g a else lookupList dflt g as x

private lemma primrec_of_finite {α β : Type*} [Finite α] [Primcodable α] [Primcodable β]
    (dflt : β) (g : α → β) : Primrec g := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hprim : ∀ l : List α, Primrec (lookupList dflt g l) := fun l ↦ by
    induction l with
    | nil => exact Primrec.const dflt
    | cons a as ih =>
      exact (Primrec.ite (Primrec.eq.comp .id (Primrec.const a))
        (Primrec.const (g a)) ih).of_eq fun _ ↦ rfl
  have heq : ∀ (l : List α) (x : α), x ∈ l → lookupList dflt g l x = g x := fun l x hx ↦ by
    induction l with
    | nil => cases hx
    | cons a as ih =>
      simp only [lookupList]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa, ih (List.mem_of_ne_of_mem hxa hx)]
  exact (hprim Finset.univ.toList).of_eq fun x ↦
    heq _ x (Finset.mem_toList.mpr (Finset.mem_univ x))

private def decodeWord (z : ℕ) : Option (List Bool) :=
  match Encodable.decode (α := List Bool) z with
  | some w => if Encodable.encode w = z then some w else none
  | none => none

private lemma primrec_decodeWord : Primrec decodeWord :=
  (Primrec.option_casesOn (Primrec.decode (α := List Bool)) (Primrec.const none)
    (Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂).of_eq fun z ↦ by
    rcases h : Encodable.decode (α := List Bool) z <;> simp [decodeWord, h]

private lemma decodeWord_encode (w : List Bool) :
    decodeWord (Encodable.encode w) = some w := by simp [decodeWord]

private lemma encode_of_decodeWord_eq_some {z : ℕ} {w : List Bool}
    (h : decodeWord z = some w) : Encodable.encode w = z := by
  rcases hd : Encodable.decode (α := List Bool) z with _ | w'
  · simp only [decodeWord, hd, reduceCtorEq] at h
  · simp only [decodeWord, hd] at h
    split_ifs at h with he
    simp only [Option.some.injEq] at h
    exact h ▸ he

private def gOfFin4 : Fin 4 → Turing.PartrecToTM2.Γ'
  | ⟨0, _⟩ => .consₗ | ⟨1, _⟩ => .cons | ⟨2, _⟩ => .bit0 | ⟨3, _⟩ => .bit1

private def stepBinFin (p : ℕ × List (Fin 4)) : ℕ × List (Fin 4) :=
  if p.1 = 0 then p
  else (p.1 / 2, (if p.1 % 2 = 1 then (3 : Fin 4) else (2 : Fin 4)) :: p.2)

private def trNatFin (n : ℕ) : List (Fin 4) := ((stepBinFin^[n] (n, [])).2).reverse

private lemma primrec_trNatFin : Primrec trNatFin := by
  have hbit : Primrec (fun p : ℕ × List (Fin 4) ↦
      if p.1 % 2 = 1 then (3 : Fin 4) else (2 : Fin 4)) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 1)) (Primrec.const 3) (Primrec.const 2)
  have hstep : Primrec stepBinFin :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) .id
      (Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
        (Primrec.list_cons.comp hbit Primrec.snd))
  exact Primrec.list_reverse.comp (Primrec.snd.comp
    (Primrec.nat_iterate .id (Primrec.pair .id (Primrec.const [])) (hstep.comp Primrec.snd).to₂))

private lemma trNat_pos_div2 {k : ℕ} (hk : 0 < k) :
    Turing.PartrecToTM2.trNat k =
      (if k % 2 = 1 then .bit1 else .bit0) :: Turing.PartrecToTM2.trNat (k / 2) := by
  have hdiv := nat_cast_num_toNat (k / 2)
  rcases hq : ((k / 2 : ℕ) : Num) with _ | p
  · rw [hq] at hdiv
    have hk1 : k = 1 := by change 0 = k / 2 at hdiv; omega
    subst hk1; rfl
  · rw [hq] at hdiv
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · have hk_num : (k : Num) = .pos (.bit0 p) := Num.to_nat_inj.mp (by
        rw [nat_cast_num_toNat]; change k = (p.bit0 : ℕ); rw [PosNum.cast_bit0]
        change (p : ℕ) = k / 2 at hdiv; omega)
      simp [Turing.PartrecToTM2.trNat, Turing.PartrecToTM2.trNum, Turing.PartrecToTM2.trPosNum,
        hk_num, hq, hmod]
    · have hk_num : (k : Num) = .pos (.bit1 p) := Num.to_nat_inj.mp (by
        rw [nat_cast_num_toNat]; change k = (p.bit1 : ℕ); rw [PosNum.cast_bit1]
        change (p : ℕ) = k / 2 at hdiv; omega)
      simp [Turing.PartrecToTM2.trNat, Turing.PartrecToTM2.trNum, Turing.PartrecToTM2.trPosNum,
        hk_num, hq, hmod]

private lemma stepBinFin_iter_snd :
    ∀ (k K : ℕ) (acc : List (Fin 4)), k ≤ K →
      ((stepBinFin^[K] (k, acc)).2).map gOfFin4 =
        (Turing.PartrecToTM2.trNat k).reverse ++ acc.map gOfFin4 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro K acc hkK
    by_cases hk0 : k = 0
    · subst hk0
      have hfix : ∀ m, stepBinFin^[m] (0, acc) = (0, acc) := fun m ↦ by
        induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
      rw [hfix, Turing.PartrecToTM2.trNat_zero, List.reverse_nil, List.nil_append]
    · rcases K with _ | K'
      · omega
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        rw [Function.iterate_succ_apply]
        have hstep : stepBinFin (k, acc) =
            (k / 2, (if k % 2 = 1 then (3 : Fin 4) else (2 : Fin 4)) :: acc) := by
          simp [stepBinFin, hk0]
        rw [hstep, ih (k / 2) (Nat.div_lt_self hk_pos (by decide)) K' _ (by omega),
          trNat_pos_div2 hk_pos, List.reverse_cons, List.append_assoc]
        rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod <;> simp [hmod, gOfFin4]

private lemma map_gOfFin4_trNatFin (n : ℕ) :
    (trNatFin n).map gOfFin4 = Turing.PartrecToTM2.trNat n := by
  rw [trNatFin, List.map_reverse, stepBinFin_iter_snd n n [] le_rfl,
    List.map_nil, List.append_nil, List.reverse_reverse]

private def trListFin (xs : List ℕ) : List (Fin 4) :=
  xs.reverse.foldl (fun acc n ↦ trNatFin n ++ ((1 : Fin 4) :: acc)) []

private lemma primrec_trListFin : Primrec trListFin :=
  Primrec.list_foldl Primrec.list_reverse (Primrec.const [])
    (Primrec.list_append.comp (primrec_trNatFin.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.const 1) (Primrec.fst.comp Primrec.snd))).to₂

private lemma map_gOfFin4_trListFin (xs : List ℕ) :
    (trListFin xs).map gOfFin4 = Turing.PartrecToTM2.trList xs := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    simp only [trListFin, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [List.map_append, map_gOfFin4_trNatFin, List.map_cons, ih,
      show gOfFin4 1 = .cons from rfl, Turing.PartrecToTM2.trList.eq_2]

private abbrev FinTape (M : ProbabilisticTM) : Type :=
  Option M.Symbol × List (Option M.Symbol) × List (Option M.Symbol)

private def finToTape (M : ProbabilisticTM) (t : FinTape M) : Turing.Tape (Option M.Symbol) :=
  ⟨t.1, Turing.ListBlank.mk t.2.1, Turing.ListBlank.mk t.2.2⟩

private def symOfMain (M : ProbabilisticTM) (p : Bool × Option (Fin 4)) : Option M.Symbol :=
  let b : PTMBaseSym := (p.1, Function.update (fun _ ↦ none) .main (p.2.map gOfFin4))
  some (M.ioSym b)

private def finInitTape (M : ProbabilisticTM) (xs : List ℕ) : FinTape M :=
  let R := (trListFin xs).reverse
  let l := symOfMain M (true, R.head?) :: R.tail.map (fun x ↦ symOfMain M (false, some x))
  (l.head?.getD none, [], l.tail)

private lemma primrec_finInitTape (M : ProbabilisticTM) : Primrec (finInitTape M) := by
  have hsym : Primrec (symOfMain M) := primrec_of_finite none (symOfMain M)
  have hR : Primrec (fun xs : List ℕ ↦ (trListFin xs).reverse) :=
    Primrec.list_reverse.comp primrec_trListFin
  have hhd : Primrec (fun xs : List ℕ ↦ symOfMain M (true, (trListFin xs).reverse.head?)) :=
    hsym.comp (Primrec.pair (Primrec.const true) (Primrec.list_head?.comp hR))
  have htl : Primrec (fun xs : List ℕ ↦
      (trListFin xs).reverse.tail.map (fun x ↦ symOfMain M (false, some x))) :=
    Primrec.list_map (Primrec.list_tail.comp hR)
      (hsym.comp (Primrec.pair (Primrec.const false) (Primrec.option_some.comp Primrec.snd))).to₂
  have hl := Primrec.list_cons.comp hhd htl
  exact Primrec.pair (Primrec.option_getD.comp (Primrec.list_head?.comp hl) (Primrec.const none))
    (Primrec.pair (Primrec.const []) (Primrec.list_tail.comp hl))

private lemma finToTape_finInitTape (M : ProbabilisticTM) (xs : List ℕ) :
    finToTape M (finInitTape M xs) = ptmInitTape M xs := by
  set l₀ := (Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList xs)).map
    (fun s ↦ some (M.ioSym s))
  have hlist :
      (let R := (trListFin xs).reverse
       symOfMain M (true, R.head?) :: R.tail.map (fun x ↦ symOfMain M (false, some x))) = l₀ := by
    change _ = (Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList xs)).map
      (fun s ↦ some (M.ioSym s))
    rw [← map_gOfFin4_trListFin xs, Turing.TM2to1.trInit, ← List.map_reverse]
    rcases (trListFin xs).reverse with _ | ⟨x, rs⟩
    · simp only [List.map_nil, List.head?_nil, List.tail_nil, symOfMain, Option.map_none]
      have hupd : Function.update (fun _ : Turing.PartrecToTM2.K' ↦
          (none : Option Turing.PartrecToTM2.Γ')) .main none = fun _ ↦ none := by
        ext k; cases k <;> rfl
      rw [hupd]; rfl
    · simp only [List.head?_cons, List.tail_cons]
      rw [List.map_cons]
      exact congrArg₂ List.cons rfl
        (by induction rs with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih)
  have hhd : l₀.head?.getD none = (Turing.ListBlank.mk l₀).head := by
    rw [Turing.ListBlank.head_mk]; rcases l₀ with _ | ⟨a, as⟩ <;> rfl
  dsimp only [finInitTape, ptmInitTape]
  rw [hlist, finToTape, hhd, ← Turing.ListBlank.tail_mk]
  rfl

private def dirToFin3 : Option Turing.Dir → Fin 3
  | none => 0 | some .left => 1 | some .right => 2

private def finMove3 (M : ProbabilisticTM) (mv : Fin 3) (t : FinTape M) : FinTape M :=
  if mv = 0 then t
  else if mv = 1 then (t.2.1.head?.getD none, t.2.1.tail, t.1 :: t.2.2)
  else (t.2.2.head?.getD none, t.1 :: t.2.1, t.2.2.tail)

private lemma finToTape_finMove3 (M : ProbabilisticTM) (mv : Option Turing.Dir) (t : FinTape M) :
    finToTape M (finMove3 M (dirToFin3 mv) t) = ptmMoveTape mv (finToTape M t) := by
  rcases t with ⟨hd, L, R⟩
  rcases mv with _ | (_ | _)
  · rfl
  · change finToTape M (L.head?.getD none, L.tail, hd :: R) =
      ⟨(Turing.ListBlank.mk L).head, (Turing.ListBlank.mk L).tail,
        Turing.ListBlank.cons hd (Turing.ListBlank.mk R)⟩
    rw [Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]
    rcases L with _ | ⟨x, xs⟩ <;> rfl
  · change finToTape M (R.head?.getD none, hd :: L, R.tail) =
      ⟨(Turing.ListBlank.mk R).head, Turing.ListBlank.cons hd (Turing.ListBlank.mk L),
        (Turing.ListBlank.mk R).tail⟩
    rw [Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]
    rcases R with _ | ⟨x, xs⟩ <;> rfl

private def finStep (M : ProbabilisticTM) (b : Bool) (c : M.State × FinTape M) :
    M.State × FinTape M :=
  if c.1 ∈ M.finalStates then c
  else
    let br := if b then (M.trans c.1 c.2.1).2 else (M.trans c.1 c.2.1).1
    (br.1, finMove3 M (dirToFin3 br.2.2) (br.2.1, c.2.2.1, c.2.2.2))

private lemma primrec_finStep (M : ProbabilisticTM) :
    Primrec₂ (fun (c : M.State × FinTape M) (b : Bool) ↦ finStep M b c) := by
  let P := (M.State × FinTape M) × Bool
  have hfin : PrimrecPred (fun p : P ↦ p.1.1 ∈ M.finalStates) := by
    have hf : Primrec (fun q : M.State ↦ decide (q ∈ M.finalStates)) := primrec_of_finite false _
    simpa using PrimrecRel.comp Primrec.eq
      (hf.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const true)
  let branchFn (x : Bool × M.State × Option M.Symbol) : M.State × Option M.Symbol × Fin 3 :=
    let br := if x.1 then (M.trans x.2.1 x.2.2).2 else (M.trans x.2.1 x.2.2).1
    (br.1, br.2.1, dirToFin3 br.2.2)
  have hbr : Primrec (fun p : P ↦ branchFn (p.2, p.1.1, p.1.2.1)) :=
    (primrec_of_finite (M.initState, none, 0) branchFn).comp
      (Primrec.pair Primrec.snd (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  have hL : Primrec (fun p : P ↦ p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hR : Primrec (fun p : P ↦ p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hw := Primrec.fst.comp (Primrec.snd.comp hbr)
  have hmv := Primrec.snd.comp (Primrec.snd.comp hbr)
  have ht0 := Primrec.pair hw (Primrec.pair hL hR)
  have ht1 := Primrec.pair
    (Primrec.option_getD.comp (Primrec.list_head?.comp hL) (Primrec.const none))
    (Primrec.pair (Primrec.list_tail.comp hL) (Primrec.list_cons.comp hw hR))
  have ht2 := Primrec.pair
    (Primrec.option_getD.comp (Primrec.list_head?.comp hR) (Primrec.const none))
    (Primrec.pair (Primrec.list_cons.comp hw hL) (Primrec.list_tail.comp hR))
  exact (Primrec.ite hfin Primrec.fst (Primrec.pair (Primrec.fst.comp hbr)
    (Primrec.ite (Primrec.eq.comp hmv (Primrec.const 0)) ht0
      (Primrec.ite (Primrec.eq.comp hmv (Primrec.const 1)) ht1 ht2)))).to₂

private lemma finToTape_finStep (M : ProbabilisticTM) (b : Bool) (c : M.State × FinTape M) :
    ((finStep M b c).1, finToTape M (finStep M b c).2) =
      ptmStep M b (c.1, finToTape M c.2) := by
  by_cases hfin : c.1 ∈ M.finalStates
  · simp [finStep, ptmStep, hfin]
  · simp only [finStep, ptmStep, hfin, ↓reduceIte]
    exact Prod.ext rfl (finToTape_finMove3 M _ _)

private def finTrackStep (M : ProbabilisticTM) (st : (M.State × FinTape M) × Bool) (b : Bool) :
    (M.State × FinTape M) × Bool :=
  (finStep M b st.1, st.2 || decide (st.1.1 ∈ M.finalStates))

private lemma foldl_finTrackStep (M : ProbabilisticTM) :
    ∀ (w : List Bool) (c : M.State × FinTape M) (acc : Bool),
      ((w.foldl (finTrackStep M) (c, acc)).1.1,
        finToTape M (w.foldl (finTrackStep M) (c, acc)).1.2) =
          ptmRunWord M (c.1, finToTape M c.2) w ∧
      ((w.foldl (finTrackStep M) (c, acc)).2 = true ↔
        acc = true ∨ ∃ j < w.length,
          (ptmRunWord M (c.1, finToTape M c.2) (w.take j)).1 ∈ M.finalStates) := by
  intro w
  induction w with
  | nil => intro c acc; simp
  | cons b bs ih =>
    intro c acc
    simp only [List.foldl_cons, finTrackStep]
    have ⟨hrun, hseen⟩ := ih (finStep M b c) (acc || decide (c.1 ∈ M.finalStates))
    rw [finToTape_finStep] at hrun hseen
    refine ⟨hrun, ?_⟩
    rw [hseen, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((hacc | hc) | ⟨k, hk, hmem⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨0, Nat.zero_lt_succ _, hc⟩
      · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, hmem⟩
    · rintro (hacc | ⟨_ | k, hj, hmem⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hmem)
      · exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hj, hmem⟩

private def finDecode (M : ProbabilisticTM) (t : FinTape M) : Option ℕ :=
  match ptmCellMain M t.1 with
  | some (some .cons) => decodeMainBits M t.2.2
  | _ => none

private lemma finDecode_eq (M : ProbabilisticTM) (t : FinTape M) :
    finDecode M t = ptmDecodeTape M (finToTape M t) := rfl

private lemma primrec_finDecode (M : ProbabilisticTM) : Primrec (finDecode M) := by
  let cellTag (o : Option M.Symbol) : Fin 4 :=
    match ptmCellMain M o with
    | some (some .bit0) => 0 | some (some .bit1) => 1 | some none => 2 | _ => 3
  have htag : Primrec cellTag := primrec_of_finite 3 cellTag
  have hstep : Primrec₂ (decodeStep M) := by
    let Q := (Option (ℕ × Bool) × Option M.Symbol) × (ℕ × Bool)
    have htg : Primrec (fun x : Q ↦ cellTag x.1.2) :=
      htag.comp (Primrec.snd.comp Primrec.fst)
    have hab1 : Primrec (fun x : Q ↦ x.2.1) := Primrec.fst.comp Primrec.snd
    have h2a : Primrec (fun x : Q ↦ 2 * x.2.1) := Primrec.nat_mul.comp (Primrec.const 2) hab1
    have hsome : Primrec₂ (fun (p : Option (ℕ × Bool) × Option M.Symbol) (ab : ℕ × Bool) ↦
        if ab.2 then some ab
        else if cellTag p.2 = 0 then some (2 * ab.1, false)
        else if cellTag p.2 = 1 then some (2 * ab.1 + 1, false)
        else if cellTag p.2 = 2 then some (ab.1, true)
        else none) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
        (Primrec.option_some.comp Primrec.snd)
        (Primrec.ite (Primrec.eq.comp htg (Primrec.const 0))
          (Primrec.option_some.comp (Primrec.pair h2a (Primrec.const false)))
          (Primrec.ite (Primrec.eq.comp htg (Primrec.const 1))
            (Primrec.option_some.comp
              (Primrec.pair (Primrec.nat_add.comp h2a (Primrec.const 1)) (Primrec.const false)))
            (Primrec.ite (Primrec.eq.comp htg (Primrec.const 2))
              (Primrec.option_some.comp (Primrec.pair hab1 (Primrec.const true)))
              (Primrec.const none))))).to₂
    refine (Primrec.option_casesOn Primrec.fst (Primrec.const none) hsome).to₂.of_eq
      fun st o ↦ ?_
    rcases st with _ | ⟨acc, _ | _⟩
    · rfl
    · rcases hm : ptmCellMain M o with _ | (_ | g)
      · simp [decodeStep, cellTag, hm]
      · simp [decodeStep, cellTag, hm]
      · cases g <;> simp [decodeStep, cellTag, hm]
    · rfl
  have hbits : Primrec (decodeMainBits M) := by
    have hfold : Primrec (fun l : List (Option M.Symbol) ↦
        l.foldl (decodeStep M) (some (0, false))) :=
      Primrec.list_foldl .id (Primrec.const (some (0, false)))
        (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    exact (Primrec.option_map hfold (Primrec.fst.comp Primrec.snd).to₂).of_eq fun _ ↦ rfl
  have hisCons : PrimrecPred (fun t : FinTape M ↦ ptmCellMain M t.1 = some (some .cons)) := by
    have hc : Primrec (fun o : Option M.Symbol ↦ decide (ptmCellMain M o = some (some .cons))) :=
      primrec_of_finite false _
    simpa using PrimrecRel.comp Primrec.eq (hc.comp Primrec.fst) (Primrec.const true)
  refine (Primrec.ite hisCons (hbits.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const none)).of_eq fun t ↦ ?_
  dsimp [finDecode]
  rcases ptmCellMain M t.1 with _ | (_ | g) <;> [simp; simp; cases g <;> simp]

private def allMinHaltWords (M : ProbabilisticTM) (c : PTMCfg M) : Set (List Bool) :=
  {w : List Bool |
    (ptmRunWord M c w).1 ∈ M.finalStates ∧
    (∀ j < w.length, (ptmRunWord M c (w.take j)).1 ∉ M.finalStates) ∧
    (ptmDecodeTape M (ptmRunWord M c w).2).isSome = true}

private lemma isPrefixFree_allMinHaltWords (M : ProbabilisticTM) (c : PTMCfg M) :
    InformationTheory.IsPrefixFree (allMinHaltWords M c) := by
  intro w₁ hw₁ w₂ hw₂ hpref
  by_contra hne
  have hlt : w₁.length < w₂.length :=
    lt_of_le_of_ne hpref.length_le fun hlen ↦ hne (List.IsPrefix.eq_of_length hpref hlen)
  obtain ⟨u, rfl⟩ := hpref
  have hnot := hw₂.2.1 w₁.length hlt
  simp only [List.take_left] at hnot
  exact hnot hw₁.1

/-- Direction 1 of Proposition 1 (`Arit.tex`, lines 320–322): every computable random function
belongs to the algebra $\mathcal{PR}$ of probabilistic recursive functions. -/
theorem inPR_of_isComputableRandomFunction {m : ℕ} {f : RandomFunction m}
    (hf : IsComputableRandomFunction f) : InPR f := by
  obtain ⟨M, rfl⟩ := hf
  have hVecInit : Primrec (vecInit (α := ℕ) (k := m)) :=
    (Primrec.vector_ofFn fun i : Fin m ↦
      Primrec.vector_get.comp .id (Primrec.const i.castSucc)).of_eq fun v ↦ by ext i; simp
  have hVecLast : Primrec (fun v : List.Vector ℕ (m + 1) ↦ v.last) :=
    (Primrec.vector_get.comp .id (Primrec.const (Fin.last m))).of_eq fun v ↦ v.last_def.symm
  let evalCode (v : List.Vector ℕ (m + 1)) : Option (ℕ × ℕ) :=
    match decodeWord v.last with
    | none => none
    | some w =>
        let c₀ : M.State × FinTape M := (M.initState, finInitTape M (vecInit v).toList)
        let res := w.foldl (finTrackStep M) (c₀, false)
        if res.1.1 ∈ M.finalStates ∧ res.2 = false then
          (finDecode M res.1.2).map fun y ↦ (w.length, y)
        else none
  have hEvalPrim : Primrec evalCode := by
    have hc0 : Primrec (fun v : List.Vector ℕ (m + 1) ↦
        ((M.initState, finInitTape M (vecInit v).toList), false)) :=
      Primrec.pair (Primrec.pair (Primrec.const M.initState)
        ((primrec_finInitTape M).comp (Primrec.vector_toList.comp hVecInit)))
        (Primrec.const false)
    have htrk : Primrec₂ (finTrackStep M) := by
      have hf : Primrec (fun q : M.State ↦ decide (q ∈ M.finalStates)) :=
        primrec_of_finite false _
      exact (Primrec.pair
        ((primrec_finStep M).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.dom_bool₂ Bool.or).comp (Primrec.snd.comp Primrec.fst)
          (hf.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).to₂
    let runFn (p : List.Vector ℕ (m + 1) × List Bool) :=
      p.2.foldl (finTrackStep M) ((M.initState, finInitTape M (vecInit p.1).toList), false)
    have hfold : Primrec runFn :=
      Primrec.list_foldl Primrec.snd (hc0.comp Primrec.fst)
        (htrk.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    have hcond : PrimrecPred (fun p : List.Vector ℕ (m + 1) × List Bool ↦
        (runFn p).1.1 ∈ M.finalStates ∧ (runFn p).2 = false) := by
      have hf : Primrec (fun q : M.State ↦ decide (q ∈ M.finalStates)) :=
        primrec_of_finite false _
      have hb : Primrec (fun p ↦ decide ((runFn p).1.1 ∈ M.finalStates) && !(runFn p).2) :=
        (Primrec.dom_bool₂ Bool.and).comp (hf.comp (Primrec.fst.comp (Primrec.fst.comp hfold)))
          ((Primrec.dom_bool Bool.not).comp (Primrec.snd.comp hfold))
      simpa [Bool.and_eq_true, decide_eq_true_eq] using
        PrimrecRel.comp Primrec.eq hb (Primrec.const true)
    have hmap : Primrec (fun p : List.Vector ℕ (m + 1) × List Bool ↦
        (finDecode M (runFn p).1.2).map fun y ↦ (p.2.length, y)) :=
      Primrec.option_map ((primrec_finDecode M).comp (Primrec.snd.comp (Primrec.fst.comp hfold)))
        (Primrec.pair (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
    exact (Primrec.option_casesOn (primrec_decodeWord.comp hVecLast) (Primrec.const none)
      (Primrec.ite hcond hmap (Primrec.const none)).to₂).of_eq fun v ↦ by
      rcases h : decodeWord v.last <;> simp [evalCode, runFn, h]
  let active (v : List.Vector ℕ (m + 1)) : Bool := (evalCode v).isSome
  let bitLen (v : List.Vector ℕ (m + 1)) : ℕ := ((evalCode v).map Prod.fst).getD 0
  let out (v : List.Vector ℕ (m + 1)) : ℕ := ((evalCode v).map Prod.snd).getD 0
  have hActPrim : Nat.Primrec' (fun v ↦ if active v = true then 1 else 0) :=
    Nat.Primrec'.of_prim (Primrec.ite
      (PrimrecRel.comp Primrec.eq (Primrec.option_isSome.comp hEvalPrim) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0))
  have hLenPrim : Nat.Primrec' bitLen :=
    Nat.Primrec'.of_prim (Primrec.option_getD.comp
      (Primrec.option_map hEvalPrim (Primrec.fst.comp Primrec.snd).to₂) (Primrec.const 0))
  have hOutPrim : Nat.Primrec' out :=
    Nat.Primrec'.of_prim (Primrec.option_getD.comp
      (Primrec.option_map hEvalPrim (Primrec.snd.comp Primrec.snd).to₂) (Primrec.const 0))
  classical
  let initCfg (xs : List.Vector ℕ m) : PTMCfg M := (M.initState, ptmInitTape M xs.toList)
  let specOpt (xs : List.Vector ℕ m) (z : ℕ) : Option (ℕ × ℕ) :=
    match decodeWord z with
    | none => none
    | some w =>
        if (ptmRunWord M (initCfg xs) w).1 ∈ M.finalStates ∧
            (∀ j < w.length, (ptmRunWord M (initCfg xs) (w.take j)).1 ∉ M.finalStates) then
          (ptmDecodeTape M (ptmRunWord M (initCfg xs) w).2).map fun y ↦ (w.length, y)
        else none
  have hSpec : ∀ (xs : List.Vector ℕ m) (z : ℕ), evalCode (vecSnoc xs z) = specOpt xs z := by
    intro xs z
    dsimp only [evalCode, specOpt, initCfg]
    rw [last_vecSnoc, vecInit_vecSnoc]
    rcases decodeWord z with _ | w
    · rfl
    · dsimp only
      have ⟨hrun, hseen⟩ := foldl_finTrackStep M w (M.initState, finInitTape M xs.toList) false
      rw [finToTape_finInitTape] at hrun hseen
      set res := w.foldl (finTrackStep M) ((M.initState, finInitTape M xs.toList), false)
      set c₀ : PTMCfg M := (M.initState, ptmInitTape M xs.toList)
      have hq : res.1.1 = (ptmRunWord M c₀ w).1 := congrArg Prod.fst hrun
      have hdec : finDecode M res.1.2 = ptmDecodeTape M (ptmRunWord M c₀ w).2 := by
        rw [finDecode_eq, ← congrArg Prod.snd hrun]
      have hnot : (res.2 = false) ↔
          ∀ j < w.length, (ptmRunWord M c₀ (w.take j)).1 ∉ M.finalStates := by
        rw [← Bool.not_eq_true, hseen]
        simp
      rw [hq, hdec]
      exact if_congr (and_congr_right fun _ ↦ hnot) rfl rfl
  have hAct : ∀ xs z, active (vecSnoc xs z) = (specOpt xs z).isSome :=
    fun xs z ↦ congrArg Option.isSome (hSpec xs z)
  have hLen : ∀ xs z, bitLen (vecSnoc xs z) = ((specOpt xs z).map Prod.fst).getD 0 :=
    fun xs z ↦ congrArg (fun o ↦ (o.map Prod.fst).getD 0) (hSpec xs z)
  have hOut : ∀ xs z, out (vecSnoc xs z) = ((specOpt xs z).map Prod.snd).getD 0 :=
    fun xs z ↦ congrArg (fun o ↦ (o.map Prod.snd).getD 0) (hSpec xs z)
  have hSum : ∀ xs : List.Vector ℕ m,
      (∑' z : ℕ, if active (vecSnoc xs z) = true then
        (2 : ℝ≥0∞)⁻¹ ^ bitLen (vecSnoc xs z) else 0) ≤ 1 := by
    intro xs
    let g : ℕ → ℝ≥0∞ := fun z ↦
      if active (vecSnoc xs z) = true then (2 : ℝ≥0∞)⁻¹ ^ bitLen (vecSnoc xs z) else 0
    have hg_enc : ∀ w : List Bool,
        g (Encodable.encode w) = (allMinHaltWords M (initCfg xs)).indicator
          (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length) w := by
      intro w
      by_cases hcond : (ptmRunWord M (initCfg xs) w).1 ∈ M.finalStates ∧
          (∀ j < w.length, (ptmRunWord M (initCfg xs) (w.take j)).1 ∉ M.finalStates)
      · have hopt : specOpt xs (Encodable.encode w) =
            (ptmDecodeTape M (ptmRunWord M (initCfg xs) w).2).map fun u ↦ (w.length, u) := by
          dsimp only [specOpt]; rw [decodeWord_encode]; dsimp only
          exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
        simp only [g, hAct, hLen, hopt]
        rcases hd : ptmDecodeTape M (ptmRunWord M (initCfg xs) w).2 with _ | y
        · rw [Set.indicator_of_notMem (s := allMinHaltWords M (initCfg xs))
            (by simp [allMinHaltWords, hd])]; simp
        · rw [Set.indicator_of_mem (s := allMinHaltWords M (initCfg xs))
            ⟨hcond.1, hcond.2, by simp [hd]⟩]; simp
      · have hopt : specOpt xs (Encodable.encode w) = none := by
          dsimp only [specOpt]; rw [decodeWord_encode]; dsimp only
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
        rw [Set.indicator_of_notMem (s := allMinHaltWords M (initCfg xs))
          (fun h : w ∈ allMinHaltWords M (initCfg xs) ↦ hcond ⟨h.1, h.2.1⟩)]
        simp [g, hAct, hopt]
    have hsupp : Function.support g ⊆ Set.range (Encodable.encode : List Bool → ℕ) := by
      intro z hz
      rw [Function.mem_support] at hz
      rcases hd : decodeWord z with _ | w
      · exfalso; apply hz; simp [g, hAct, specOpt, hd]
      · exact ⟨w, encode_of_decodeWord_eq_some hd⟩
    rw [← (Encodable.encode_injective (α := List Bool)).tsum_eq hsupp]
    simp_rw [hg_enc]
    rw [← tsum_subtype (allMinHaltWords M (initCfg xs)) (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length),
      ← Computability.fairCoinMeasure_biUnion_of_isPrefixFree
        (isPrefixFree_allMinHaltWords M (initCfg xs))]
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans
      Computability.fairCoinMeasure_univ.le
  obtain ⟨f', hf'PR, hf'Eq⟩ :=
    inPR_of_primrec_dyadic_tree active bitLen out hActPrim hLenPrim hOutPrim hSum
  suffices hfeq : ptmRandomFunction M m = f' by rwa [hfeq]
  funext xs
  ext y
  rw [ptmRandomFunction_apply, show (f' xs : ℕ → ℝ) y = (f' xs).toFun y from rfl, hf'Eq xs y]
  let pE : ℕ → ℝ≥0∞ := fun z ↦
    if active (vecSnoc xs z) = true ∧ out (vecSnoc xs z) = y then
      (2 : ℝ≥0∞)⁻¹ ^ bitLen (vecSnoc xs z) else 0
  have hpE_enc : ∀ w : List Bool,
      pE (Encodable.encode w) = (minHaltWords M (initCfg xs) y).indicator
        (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length) w := by
    intro w
    by_cases hcond : (ptmRunWord M (initCfg xs) w).1 ∈ M.finalStates ∧
        (∀ j < w.length, (ptmRunWord M (initCfg xs) (w.take j)).1 ∉ M.finalStates)
    · have hopt : specOpt xs (Encodable.encode w) =
          (ptmDecodeTape M (ptmRunWord M (initCfg xs) w).2).map fun u ↦ (w.length, u) := by
        dsimp only [specOpt]; rw [decodeWord_encode]; dsimp only
        exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
      simp only [pE, hAct, hOut, hLen, hopt]
      rcases hd : ptmDecodeTape M (ptmRunWord M (initCfg xs) w).2 with _ | y'
      · rw [Set.indicator_of_notMem (s := minHaltWords M (initCfg xs) y)
          (by simp [minHaltWords, hd])]; simp
      · by_cases hy : y' = y
        · subst y'
          rw [Set.indicator_of_mem (s := minHaltWords M (initCfg xs) y) ⟨hcond.1, hcond.2, hd⟩]
          simp
        · rw [Set.indicator_of_notMem (s := minHaltWords M (initCfg xs) y)
            (by simp [minHaltWords, hd, hy])]
          simp [hy]
    · have hopt : specOpt xs (Encodable.encode w) = none := by
        dsimp only [specOpt]; rw [decodeWord_encode]; dsimp only
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
      rw [Set.indicator_of_notMem (s := minHaltWords M (initCfg xs) y)
        (fun h : w ∈ minHaltWords M (initCfg xs) y ↦ hcond ⟨h.1, h.2.1⟩)]
      simp [pE, hAct, hopt]
  have hpE_supp : Function.support pE ⊆ Set.range (Encodable.encode : List Bool → ℕ) := by
    intro z hz
    rw [Function.mem_support] at hz
    rcases hd : decodeWord z with _ | w
    · exfalso; apply hz; simp [pE, hAct, specOpt, hd]
    · exact ⟨w, encode_of_decodeWord_eq_some hd⟩
  have hmeas : Computability.fairCoinMeasure (ptmHaltSet M xs y) = ∑' z : ℕ, pE z := by
    rw [ptmHaltSet_eq_ptmHaltsFrom,
      show (M.initState, ptmInitTape M xs.toList) = initCfg xs from rfl,
      fairCoinMeasure_ptmHaltsFrom_eq_tsum,
      tsum_subtype (minHaltWords M (initCfg xs) y) (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)]
    simp_rw [← hpE_enc]
    exact (Encodable.encode_injective (α := List Bool)).tsum_eq hpE_supp
  have hne_top : ∀ z : ℕ, pE z ≠ ⊤ := fun z ↦ by
    dsimp only [pE]; split_ifs; · exact ENNReal.pow_ne_top (by simp)
    · simp
  rw [MeasureTheory.measureReal_def, hmeas, ENNReal.tsum_toReal_eq hne_top]
  refine tsum_congr fun z ↦ ?_
  dsimp only [pE]
  split_ifs
  · rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  · simp

end PTMToPR


end Papers.arxiv_2104_12124
