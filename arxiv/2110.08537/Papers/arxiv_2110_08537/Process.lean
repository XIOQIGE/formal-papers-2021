module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Pairwise
public import Papers.arxiv_2110_08537.Signature

import Mathlib.Data.Set.Lattice.Disjoint

/-!
# Sequential Processes, Distributed Processes, and Labelled Transition Semantics

This module formalizes sequential processes (Section 4.2), distributed processes (Section 4.3),
and auxiliary-variable augmentations (Section 4.4) from Andrew M. Mironov, *"Verification of MPI
programs"* (`arXiv:2110.08537`), connecting distributed process executions directly to
`Cslib.LTS`, `Cslib.LTS.Execution`, and `Cslib.LTS.OmegaExecution`.

## Main definitions

- `Pattern`, `Pattern.Updates`: left-hand-side target patterns for assignments (`e := e'`) and
  message receptions (`c?e`) with frame-minimal valuation updates.
- `ElemAction`, `Action`: elementary actions (`c!e`, `c?e`, `e := e'`, `⟦φ⟧`) and finite actions
  with at most one send/receive.
- `ProcessState`, `ElemAction.Step`, `Action.Step`: states `(θ^s, {[c]^s})` and step semantics.
- `SeqProcess`, `SeqProcess.reduce`: sequential processes `(P, X, φ)` and node reduction.
- `DistProcess`, `DistProcess.lts`: distributed processes `𝒫 = {P_i | i ∈ I}` as a `Cslib.LTS`
  with `IsInitial`, `IsTerminal`, `IsDeadlock`, and `Reachable`.

## Main results

- `DistProcess.tr_emptyStep_other`: every distributed transition leaves all non-acting processes'
  variables unchanged (Section 4.3, equation (7)).
- `DistProcess.reachable_inv`: inductive invariant principle on reachable states via
  `Cslib.LTS.mtrInv_of_trInv`.
- Auxiliary-variable simulation transfer theorems for deadlock freedom, termination, execution
  bounds, and terminal-state specifications (Section 4.4).
-/

public section

namespace Papers.arxiv_2110_08537

universe u v w z

/-- Left-hand-side target pattern for assignments `e := e'` and message receptions `c?e`
(Section 4.2). Supports single variables, constant-value pattern guards (such as `0` in
`c_i?(Y_i, 0, j_i)`), product tuples, and indexed array element updates (such as `C_j` in
`c_0?(C_j, p, j)`). -/
inductive Pattern (sig : Signature.{u, v, w, z}) : sig.Ty → Type (max u v w z) where
  /-- Assign to a single variable `x`. -/
  | var {τ : sig.Ty} (x : sig.Var τ) : Pattern sig τ
  /-- Match an exact constant value `d` without modifying any variable. -/
  | const {τ : sig.Ty} (d : sig.Val τ) : Pattern sig τ
  /-- Match and decompose a product value via a type equivalence. -/
  | pair {τ₁ τ₂ τ : sig.Ty} (iso : sig.Val τ ≃ sig.Val τ₁ × sig.Val τ₂)
      (p₁ : Pattern sig τ₁) (p₂ : Pattern sig τ₂) : Pattern sig τ
  /-- Update an array-valued variable `arr` at index term `idx`, leaving all other indices fixed. -/
  | arrayElem {κ ν τArr : sig.Ty} (iso : sig.Val τArr ≃ (sig.Val κ → sig.Val ν))
      (arr : sig.Var τArr) (idx : Term sig κ) : Pattern sig ν

namespace Pattern

variable {sig : Signature.{u, v, w, z}}

/-- Evaluate a pattern as a term under valuation `ρ`. -/
def eval (ρ : Valuation sig) : ∀ {τ : sig.Ty}, Pattern sig τ → sig.Val τ
  | _, .var x => ρ.get x
  | _, .const d => d
  | _, .pair iso p₁ p₂ => iso.symm (eval ρ p₁, eval ρ p₂)
  | _, .arrayElem iso arr idx => iso (ρ.get arr) (idx.eval ρ)

@[simp]
theorem eval_var (ρ : Valuation sig) {τ : sig.Ty} (x : sig.Var τ) :
    (Pattern.var x).eval ρ = ρ.get x := by rfl

@[simp]
theorem eval_const (ρ : Valuation sig) {τ : sig.Ty} (d : sig.Val τ) :
    (Pattern.const d).eval ρ = d := by rfl

@[simp]
theorem eval_pair (ρ : Valuation sig) {τ₁ τ₂ τ : sig.Ty}
    (iso : sig.Val τ ≃ sig.Val τ₁ × sig.Val τ₂) (p₁ : Pattern sig τ₁) (p₂ : Pattern sig τ₂) :
    (Pattern.pair iso p₁ p₂).eval ρ = iso.symm (p₁.eval ρ, p₂.eval ρ) := by rfl

@[simp]
theorem eval_arrayElem (ρ : Valuation sig) {κ ν τArr : sig.Ty}
    (iso : sig.Val τArr ≃ (sig.Val κ → sig.Val ν)) (arr : sig.Var τArr) (idx : Term sig κ) :
    (Pattern.arrayElem iso arr idx).eval ρ = iso (ρ.get arr) (idx.eval ρ) := by rfl

/-- Variables directly written by matching a pattern. -/
def targetVars : ∀ {τ : sig.Ty}, Pattern sig τ → Set (TypedVar sig)
  | τ, .var x => {⟨τ, x⟩}
  | _, .const _ => ∅
  | _, .pair _ p₁ p₂ => targetVars p₁ ∪ targetVars p₂
  | _, .arrayElem (τArr := τArr) _ arr _ => {⟨τArr, arr⟩}

@[simp]
theorem targetVars_var {τ : sig.Ty} (x : sig.Var τ) :
    (Pattern.var x).targetVars = {⟨τ, x⟩} := by rfl

@[simp]
theorem targetVars_const {τ : sig.Ty} (d : sig.Val τ) :
    (Pattern.const d).targetVars = ∅ := by rfl

@[simp]
theorem targetVars_pair {τ₁ τ₂ τ : sig.Ty} (iso : sig.Val τ ≃ sig.Val τ₁ × sig.Val τ₂)
    (p₁ : Pattern sig τ₁) (p₂ : Pattern sig τ₂) :
    (Pattern.pair iso p₁ p₂).targetVars = p₁.targetVars ∪ p₂.targetVars := by rfl

@[simp]
theorem targetVars_arrayElem {κ ν τArr : sig.Ty}
    (iso : sig.Val τArr ≃ (sig.Val κ → sig.Val ν)) (arr : sig.Var τArr) (idx : Term sig κ) :
    (Pattern.arrayElem iso arr idx).targetVars = {⟨τArr, arr⟩} := by rfl

/-- Frame condition for array-element targets: every index other than the evaluated index retains
its previous value. -/
def arrayGuard (ρ ρ' : Valuation sig) : ∀ {τ : sig.Ty}, Pattern sig τ → Prop
  | _, .var _ => True
  | _, .const _ => True
  | _, .pair _ p₁ p₂ => arrayGuard ρ ρ' p₁ ∧ arrayGuard ρ ρ' p₂
  | _, .arrayElem iso arr idx => ∀ k, k ≠ idx.eval ρ' → iso (ρ'.get arr) k = iso (ρ.get arr) k

@[simp]
theorem arrayGuard_var (ρ ρ' : Valuation sig) {τ : sig.Ty} (x : sig.Var τ) :
    (Pattern.var x).arrayGuard ρ ρ' ↔ True := Iff.rfl

@[simp]
theorem arrayGuard_const (ρ ρ' : Valuation sig) {τ : sig.Ty} (d : sig.Val τ) :
    (Pattern.const d).arrayGuard ρ ρ' ↔ True := Iff.rfl

theorem arrayGuard_pair (ρ ρ' : Valuation sig) {τ₁ τ₂ τ : sig.Ty}
    (iso : sig.Val τ ≃ sig.Val τ₁ × sig.Val τ₂) (p₁ : Pattern sig τ₁) (p₂ : Pattern sig τ₂) :
    (Pattern.pair iso p₁ p₂).arrayGuard ρ ρ' ↔ p₁.arrayGuard ρ ρ' ∧ p₂.arrayGuard ρ ρ' := Iff.rfl

theorem arrayGuard_arrayElem (ρ ρ' : Valuation sig) {κ ν τArr : sig.Ty}
    (iso : sig.Val τArr ≃ (sig.Val κ → sig.Val ν)) (arr : sig.Var τArr) (idx : Term sig κ) :
    (Pattern.arrayElem iso arr idx).arrayGuard ρ ρ' ↔
      ∀ k, k ≠ idx.eval ρ' → iso (ρ'.get arr) k = iso (ρ.get arr) k := Iff.rfl

/-- Frame-minimal pattern update semantics: `ρ'` satisfies `pat.eval ρ' = v`, writes only variables
in `pat.targetVars ⊆ mutVars`, leaves all other variables equal to `ρ`, and preserves untouched
entries of array targets. -/
def Updates (mutVars : Set (TypedVar sig)) {τ : sig.Ty} (pat : Pattern sig τ)
    (ρ : Valuation sig) (v : sig.Val τ) (ρ' : Valuation sig) : Prop :=
  pat.eval ρ' = v ∧
  (∀ x ∈ pat.targetVars, x ∈ mutVars) ∧
  (∀ {τ' : sig.Ty} (x : sig.Var τ'), ⟨τ', x⟩ ∉ pat.targetVars → ρ'.get x = ρ.get x) ∧
  pat.arrayGuard ρ ρ'

theorem updates_iff (mutVars : Set (TypedVar sig)) {τ : sig.Ty} (pat : Pattern sig τ)
    (ρ : Valuation sig) (v : sig.Val τ) (ρ' : Valuation sig) :
    pat.Updates mutVars ρ v ρ' ↔
      pat.eval ρ' = v ∧
      (∀ x ∈ pat.targetVars, x ∈ mutVars) ∧
      (∀ {τ' : sig.Ty} (x : sig.Var τ'), ⟨τ', x⟩ ∉ pat.targetVars → ρ'.get x = ρ.get x) ∧
      pat.arrayGuard ρ ρ' := Iff.rfl

/-- Any variable outside `mutVars` is preserved by a pattern update. -/
theorem Updates.preserves_not_mem {mutVars : Set (TypedVar sig)} {τ : sig.Ty}
    {pat : Pattern sig τ} {ρ ρ' : Valuation sig} {v : sig.Val τ}
    (h : pat.Updates mutVars ρ v ρ') {τ' : sig.Ty} (x : sig.Var τ')
    (hx : ⟨τ', x⟩ ∉ mutVars) : ρ'.get x = ρ.get x := by
  apply h.2.2.1
  intro hmem
  exact hx (h.2.1 _ hmem)

/-- Updating a single-variable pattern `var x` is equivalent to `Valuation.update` when
`x ∈ mutVars`. -/
theorem updates_var_iff {mutVars : Set (TypedVar sig)} {τ : sig.Ty} (x : sig.Var τ)
    (ρ ρ' : Valuation sig) (v : sig.Val τ) :
    (Pattern.var x).Updates mutVars ρ v ρ' ↔ ⟨τ, x⟩ ∈ mutVars ∧ ρ' = ρ.update x v := by
  constructor
  · rintro ⟨heval, hmut, hframe, _⟩
    refine ⟨hmut _ (Set.mem_singleton _), ?_⟩
    ext τ' y
    by_cases hxy : (⟨τ', y⟩ : TypedVar sig) = ⟨τ, x⟩
    · cases hxy
      simp only [Valuation.update_self]
      exact heval
    · rw [Valuation.update_of_ne ρ v hxy]
      exact hframe y (by simpa [targetVars] using hxy)
  · rintro ⟨hmut, rfl⟩
    refine ⟨by simp [eval], ?_, ?_, trivial⟩
    · intro y hy
      rw [targetVars_var, Set.mem_singleton_iff] at hy
      rwa [hy]
    · intro τ' y hy
      exact Valuation.update_of_ne ρ v (by simpa [targetVars] using hy)

/-- Updating a constant pattern `const d` succeeds iff `v = d` and `ρ' = ρ`. -/
theorem updates_const_iff {mutVars : Set (TypedVar sig)} {τ : sig.Ty} (d : sig.Val τ)
    (ρ ρ' : Valuation sig) (v : sig.Val τ) :
    (Pattern.const d).Updates mutVars ρ v ρ' ↔ d = v ∧ ρ' = ρ := by
  constructor
  · rintro ⟨heval, _, hframe, _⟩
    refine ⟨heval, ?_⟩
    ext τ' y
    exact hframe y (by simp [targetVars])
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ h ↦ False.elim h, fun _ _ ↦ rfl, trivial⟩

end Pattern

/-- Elementary actions (EA) in Mironov's sequential-process model (Section 4.2):
`c!e` (send), `c?e` (receive), `e := e'` (assignment), and `⟦φ⟧` (conditional guard). -/
inductive ElemAction (sig : Signature.{u, v, w, z}) : Type (max u v w z) where
  /-- Sending message `e` to channel `c` (`c!e`). -/
  | send (c : ChanTerm sig) {τ : sig.Ty} (e : Term sig τ) : ElemAction sig
  /-- Receiving a message from channel `c` into pattern `pat` (`c?e`). -/
  | recv (c : ChanTerm sig) {τ : sig.Ty} (pat : Pattern sig τ) : ElemAction sig
  /-- Assignment `pat := rhs`. -/
  | assign {τ : sig.Ty} (pat : Pattern sig τ) (rhs : Term sig τ) : ElemAction sig
  /-- Conditional transition guard `⟦φ⟧`. -/
  | guard (φ : Formula sig) : ElemAction sig

namespace ElemAction

variable {sig : Signature.{u, v, w, z}}

/-- Returns `true` iff the elementary action is a message send. -/
def isSend : ElemAction sig → Bool
  | .send _ _ => true
  | _ => false

/-- Returns `true` iff the elementary action is a message receive. -/
def isRecv : ElemAction sig → Bool
  | .recv _ _ => true
  | _ => false

/-- Returns `true` iff the elementary action is a communication action (send or receive). -/
def isComm : ElemAction sig → Bool
  | .send _ _ => true
  | .recv _ _ => true
  | _ => false

@[simp]
theorem isComm_send (c : ChanTerm sig) {τ : sig.Ty} (e : Term sig τ) :
    (ElemAction.send c e).isComm = true := by rfl

@[simp]
theorem isComm_recv (c : ChanTerm sig) {τ : sig.Ty} (pat : Pattern sig τ) :
    (ElemAction.recv c pat).isComm = true := by rfl

@[simp]
theorem isComm_assign {τ : sig.Ty} (pat : Pattern sig τ) (rhs : Term sig τ) :
    (ElemAction.assign pat rhs).isComm = false := by rfl

@[simp]
theorem isComm_guard (φ : Formula sig) :
    (ElemAction.guard φ).isComm = false := by rfl

end ElemAction

/-- An action `α ∈ 𝒜` is a finite sequence of elementary actions containing at most one send or
receive (Section 4.2). -/
@[ext]
structure Action (sig : Signature.{u, v, w, z}) : Type (max u v w z) where
  /-- The sequence of elementary actions. -/
  elems : List (ElemAction sig)
  /-- At most one elementary action in the sequence is a send or receive. -/
  comm_le_one : elems.countP ElemAction.isComm ≤ 1

namespace Action

variable {sig : Signature.{u, v, w, z}}

/-- An action is a sending action if it contains a send EA. -/
def isSending (a : Action sig) : Bool :=
  a.elems.any ElemAction.isSend

/-- An action is a receiving action if it contains a receive EA. -/
def isReceiving (a : Action sig) : Bool :=
  a.elems.any ElemAction.isRecv

/-- An action is internal if it contains neither a send nor a receive EA. -/
def isInternal (a : Action sig) : Bool :=
  !a.elems.any ElemAction.isComm

/-- An empty internal action. -/
def nil : Action sig where
  elems := []
  comm_le_one := by simp

/-- A single elementary action viewed as an action. -/
def singleton (ea : ElemAction sig) : Action sig where
  elems := [ea]
  comm_le_one := by cases ea <;> simp

/-- Concatenation of two actions when at least one is internal (used in graph reduction,
Section 4.2). -/
def append (a₁ a₂ : Action sig) (h : a₁.isInternal = true ∨ a₂.isInternal = true) :
    Action sig where
  elems := a₁.elems ++ a₂.elems
  comm_le_one := by
    rw [List.countP_append]
    rcases h with h₁ | h₂
    · have hzero : a₁.elems.countP ElemAction.isComm = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have hfalse : a₁.elems.any ElemAction.isComm = false := by
          simpa [isInternal] using h₁
        exact List.any_eq_false.mp hfalse x hx
      rw [hzero, zero_add]
      exact a₂.comm_le_one
    · have hzero : a₂.elems.countP ElemAction.isComm = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have hfalse : a₂.elems.any ElemAction.isComm = false := by
          simpa [isInternal] using h₂
        exact List.any_eq_false.mp hfalse x hx
      rw [hzero, add_zero]
      exact a₁.comm_le_one

end Action

/-- A state `s = (θ^s, {[c]^s | c ∈ 𝒟_C})` of a sequential or distributed process
(Sections 4.2–4.3). -/
@[ext]
structure ProcessState (sig : Signature.{u, v, w, z}) : Type (max u v w) where
  /-- Ground valuation `θ^s` of all variables. -/
  val : Valuation sig
  /-- Message queue `[c]^s ∈ 𝒟*` for each channel `c`. -/
  chan : Channel → Queue sig

namespace ProcessState

variable {sig : Signature.{u, v, w, z}}

/-- Update a single variable in a process state, keeping all channels unchanged. -/
@[expose]
noncomputable def updateVal (s : ProcessState sig) {τ : sig.Ty} (x : sig.Var τ) (v : sig.Val τ) :
    ProcessState sig where
  val := s.val.update x v
  chan := s.chan

/-- Update a single channel queue in a process state, keeping the valuation unchanged. -/
@[expose]
def updateChan (s : ProcessState sig) (c : Channel) (q : Queue sig) : ProcessState sig where
  val := s.val
  chan := Function.update s.chan c q

@[simp]
theorem updateVal_val (s : ProcessState sig) {τ : sig.Ty} (x : sig.Var τ) (v : sig.Val τ) :
    (s.updateVal x v).val = s.val.update x v := by rfl

theorem updateVal_val_self (s : ProcessState sig) {τ : sig.Ty} (x : sig.Var τ) (v : sig.Val τ) :
    (s.updateVal x v).val.get x = v :=
  Valuation.update_self s.val x v

@[simp]
theorem updateVal_chan (s : ProcessState sig) {τ : sig.Ty} (x : sig.Var τ) (v : sig.Val τ) :
    (s.updateVal x v).chan = s.chan := by rfl

@[simp]
theorem updateChan_val (s : ProcessState sig) (c : Channel) (q : Queue sig) :
    (s.updateChan c q).val = s.val := by rfl

@[simp]
theorem updateChan_chan (s : ProcessState sig) (c : Channel) (q : Queue sig) :
    (s.updateChan c q).chan = Function.update s.chan c q := by rfl

@[simp]
theorem updateChan_chan_self (s : ProcessState sig) (c : Channel) (q : Queue sig) :
    (s.updateChan c q).chan c = q := by
  rw [updateChan_chan, Function.update_self]

/-- Constructing a state with an updated valuation equals `updateVal` on the base state. -/
theorem mk_val_update (v : Valuation sig) (ch : Channel → Queue sig)
    {τ : sig.Ty} (x : sig.Var τ) (val : sig.Val τ) :
    (⟨v.update x val, ch⟩ : ProcessState sig) = (⟨v, ch⟩ : ProcessState sig).updateVal x val :=
  rfl

/-- Constructing a state with an updated channel queue equals `updateChan` on the base state. -/
theorem mk_chan_update (s : ProcessState sig) (c : Channel) (q : Queue sig) :
    (⟨s.val, Function.update s.chan c q⟩ : ProcessState sig) = s.updateChan c q :=
  rfl

theorem updateChan_chan_of_ne (s : ProcessState sig) {c c' : Channel} (q : Queue sig)
    (h : c' ≠ c) : (s.updateChan c q).chan c' = s.chan c' := by
  rw [updateChan_chan, Function.update_of_ne h]

end ProcessState

namespace ElemAction

variable {sig : Signature.{u, v, w, z}}

/-- Single-step semantics `s →^α s'` of an elementary action `α` with mutable variable set
`mutVars` (Section 4.2, items (a)–(d)). -/
def Step (mutVars : Set (TypedVar sig)) :
    ElemAction sig → ProcessState sig → ProcessState sig → Prop
  | .send c (τ := τ) e, s, s' =>
      s' = s.updateChan (c.evalChan s.val)
        (s.chan (c.evalChan s.val) ++ [⟨τ, e.eval s.val⟩])
  | .recv c (τ := τ) pat, s, s' =>
      ∃ (v : sig.Val τ) (rest : Queue sig),
        s.chan (c.evalChan s.val) = ⟨τ, v⟩ :: rest ∧
        pat.Updates mutVars s.val v s'.val ∧
        s'.chan = Function.update s.chan (c.evalChan s.val) rest
  | .assign pat rhs, s, s' =>
      pat.Updates mutVars s.val (rhs.eval s.val) s'.val ∧
      s'.chan = s.chan
  | .guard φ, s, s' =>
      φ.evalBool s.val = true ∧ s' = s

theorem step_send_iff {mutVars : Set (TypedVar sig)} (c : ChanTerm sig) {τ : sig.Ty}
    (e : Term sig τ) (s s' : ProcessState sig) :
    (ElemAction.send c e).Step mutVars s s' ↔
      s' = s.updateChan (c.evalChan s.val)
        (s.chan (c.evalChan s.val) ++ [⟨τ, e.eval s.val⟩]) := Iff.rfl

theorem step_recv_iff {mutVars : Set (TypedVar sig)} (c : ChanTerm sig) {τ : sig.Ty}
    (pat : Pattern sig τ) (s s' : ProcessState sig) :
    (ElemAction.recv c pat).Step mutVars s s' ↔
      ∃ (v : sig.Val τ) (rest : Queue sig),
        s.chan (c.evalChan s.val) = ⟨τ, v⟩ :: rest ∧
        pat.Updates mutVars s.val v s'.val ∧
        s'.chan = Function.update s.chan (c.evalChan s.val) rest := Iff.rfl

theorem step_assign_iff {mutVars : Set (TypedVar sig)} {τ : sig.Ty}
    (pat : Pattern sig τ) (rhs : Term sig τ) (s s' : ProcessState sig) :
    (ElemAction.assign pat rhs).Step mutVars s s' ↔
      pat.Updates mutVars s.val (rhs.eval s.val) s'.val ∧ s'.chan = s.chan := Iff.rfl

theorem step_guard_iff {mutVars : Set (TypedVar sig)} (φ : Formula sig)
    (s s' : ProcessState sig) :
    (ElemAction.guard φ).Step mutVars s s' ↔ φ.evalBool s.val = true ∧ s' = s := Iff.rfl

/-- Every elementary action step preserves variables outside `mutVars`. -/
theorem Step.preserves_not_mem {mutVars : Set (TypedVar sig)} {ea : ElemAction sig}
    {s s' : ProcessState sig} (h : ea.Step mutVars s s') {τ : sig.Ty} (x : sig.Var τ)
    (hx : ⟨τ, x⟩ ∉ mutVars) : s'.val.get x = s.val.get x := by
  cases ea with
  | send c e =>
    rcases h with rfl
    rfl
  | recv c pat =>
    rcases h with ⟨_, _, _, hupd, _⟩
    exact hupd.preserves_not_mem x hx
  | assign pat rhs =>
    rcases h with ⟨hupd, _⟩
    exact hupd.preserves_not_mem x hx
  | guard φ =>
    rcases h with ⟨_, rfl⟩
    rfl

end ElemAction

namespace Action

variable {sig : Signature.{u, v, w, z}}

/-- Sequential execution `s →^{α₁ ... α_n} s'` of a list of elementary actions (Section 4.2). -/
inductive StepList (mutVars : Set (TypedVar sig)) :
    List (ElemAction sig) → ProcessState sig → ProcessState sig → Prop where
  | nil (s : ProcessState sig) : StepList mutVars [] s s
  | cons {ea : ElemAction sig} {eas : List (ElemAction sig)}
      {s₁ s₂ s₃ : ProcessState sig} :
      ea.Step mutVars s₁ s₂ → StepList mutVars eas s₂ s₃ →
      StepList mutVars (ea :: eas) s₁ s₃

/-- Transition semantics `s →^α s'` of an action `α`. -/
def Step (mutVars : Set (TypedVar sig)) (a : Action sig)
    (s s' : ProcessState sig) : Prop :=
  StepList mutVars a.elems s s'

theorem step_iff {mutVars : Set (TypedVar sig)} (a : Action sig) (s s' : ProcessState sig) :
    a.Step mutVars s s' ↔ StepList mutVars a.elems s s' := Iff.rfl

/-- Executing a list of elementary actions preserves every variable outside `mutVars`. -/
theorem StepList.preserves_not_mem {mutVars : Set (TypedVar sig)} {eas : List (ElemAction sig)}
    {s s' : ProcessState sig} (h : StepList mutVars eas s s') {τ : sig.Ty} (x : sig.Var τ)
    (hx : ⟨τ, x⟩ ∉ mutVars) : s'.val.get x = s.val.get x := by
  induction h with
  | nil => rfl
  | cons hstep _ ih => exact ih.trans (hstep.preserves_not_mem x hx)

/-- Executing a concatenated list of elementary actions decomposes at an intermediate state. -/
theorem StepList.append_iff {mutVars : Set (TypedVar sig)} {l₁ l₂ : List (ElemAction sig)}
    {s₁ s₃ : ProcessState sig} :
    StepList mutVars (l₁ ++ l₂) s₁ s₃ ↔
      ∃ s₂, StepList mutVars l₁ s₁ s₂ ∧ StepList mutVars l₂ s₂ s₃ := by
  induction l₁ generalizing s₁ with
  | nil =>
    constructor
    · intro h
      exact ⟨s₁, .nil s₁, h⟩
    · rintro ⟨s₂, h₁, h₂⟩
      cases h₁
      exact h₂
  | cons ea eas ih =>
    constructor
    · intro h
      cases h with
      | cons hstep hrest =>
        obtain ⟨sMid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨sMid, .cons hstep h₁, h₂⟩
    · rintro ⟨sMid, h₁, h₂⟩
      cases h₁ with
      | cons hstep hrest =>
        exact .cons hstep (ih.mpr ⟨sMid, hrest, h₂⟩)

theorem StepList.nil_iff {mutVars : Set (TypedVar sig)} {s₁ s₂ : ProcessState sig} :
    StepList mutVars [] s₁ s₂ ↔ s₁ = s₂ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil s₁

theorem StepList.cons_iff {mutVars : Set (TypedVar sig)} {ea : ElemAction sig}
    {eas : List (ElemAction sig)} {s₁ s₃ : ProcessState sig} :
    StepList mutVars (ea :: eas) s₁ s₃ ↔
      ∃ s₂, ea.Step mutVars s₁ s₂ ∧ StepList mutVars eas s₂ s₃ := by
  constructor
  · intro h; cases h with | cons h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨_, h₁, h₂⟩; exact .cons h₁ h₂

end Action

/-- A labeled directed edge `v →^α v'` in the control-flow graph of a sequential process. -/
@[ext]
structure SPEdge (sig : Signature.{u, v, w, z}) (Node : Type v) : Type (max u v w z) where
  /-- Source control node `v`. -/
  src : Node
  /-- Target control node `v'`. -/
  dst : Node
  /-- Action label `α ∈ 𝒜`. -/
  action : Action sig

/-- A sequential process `(P, X, φ)` (Section 4.2): a control-flow graph with initial node `P⁰`,
control-location variable `at_P`, input variables `X_P`, private variables `X̂_P`, and initial
condition `φ_P`. -/
structure SeqProcess (sig : Signature.{u, v, w, z}) : Type (max u v w z) where
  /-- Sort of control-flow nodes in `𝒟`. -/
  nodeTy : sig.Ty
  /-- Initial control node `P⁰`. -/
  initNode : sig.Val nodeTy
  /-- Private control-location variable `at_P`. -/
  atVar : sig.Var nodeTy
  /-- Set of labeled edges `v →^α v'`. -/
  edges : Set (SPEdge sig (sig.Val nodeTy))
  /-- Input variables `X_P`. -/
  inputVars : Set (TypedVar sig)
  /-- Private variables `X̂_P`. -/
  privVars : Set (TypedVar sig)
  /-- The control-location variable `at_P` belongs to `X̂_P`. -/
  atVar_mem_priv : ⟨nodeTy, atVar⟩ ∈ privVars
  /-- Input variables and private variables are disjoint. -/
  disjoint_input_priv : Disjoint inputVars privVars
  /-- Initial condition `φ_P ∈ ℬ`. -/
  initCond : Formula sig

namespace SeqProcess

variable {sig : Signature.{u, v, w, z}}

/-- All variables `𝒳_P = X_P ∪ X̂_P` of a sequential process `P`. -/
def allVars (P : SeqProcess sig) : Set (TypedVar sig) :=
  P.inputVars ∪ P.privVars

/-- A state `s` is initial for `P` (`s = 0_P`, Section 4.2) if every channel is empty,
`φ_P^s = true`, and `at_P^s = P⁰`. -/
def IsInitial (P : SeqProcess sig) (s : ProcessState sig) : Prop :=
  (∀ c : Channel, s.chan c = []) ∧
  P.initCond.evalBool s.val = true ∧
  s.val.get P.atVar = P.initNode

theorem isInitial_iff (P : SeqProcess sig) (s : ProcessState sig) :
    P.IsInitial s ↔
      (∀ c : Channel, s.chan c = []) ∧
      P.initCond.evalBool s.val = true ∧
      s.val.get P.atVar = P.initNode := Iff.rfl

/-- A state `s` is terminal for `P` (Section 4.2) if no edge leaves `at_P^s`. -/
def IsTerminal (P : SeqProcess sig) (s : ProcessState sig) : Prop :=
  ∀ e ∈ P.edges, e.src ≠ s.val.get P.atVar

theorem isTerminal_iff (P : SeqProcess sig) (s : ProcessState sig) :
    P.IsTerminal s ↔ ∀ e ∈ P.edges, e.src ≠ s.val.get P.atVar := Iff.rfl

/-- Transition along edge `e : v →^α v'` of `P` with mutable variables `mutVars`: implicitly checks
`⟦at_P = v⟧`, runs `e.action`, and finishes with `at_P := v'` (Section 4.2). -/
def EdgeStep (P : SeqProcess sig) (mutVars : Set (TypedVar sig))
    (e : SPEdge sig (sig.Val P.nodeTy)) (s s' : ProcessState sig) : Prop :=
  s.val.get P.atVar = e.src ∧
  ∃ sMid : ProcessState sig,
    e.action.Step mutVars s sMid ∧
    s' = sMid.updateVal P.atVar e.dst

theorem edgeStep_iff (P : SeqProcess sig) (mutVars : Set (TypedVar sig))
    (e : SPEdge sig (sig.Val P.nodeTy)) (s s' : ProcessState sig) :
    P.EdgeStep mutVars e s s' ↔
      s.val.get P.atVar = e.src ∧
      ∃ sMid : ProcessState sig,
        e.action.Step mutVars s sMid ∧
        s' = sMid.updateVal P.atVar e.dst := Iff.rfl

/-- An empty transition `s → s'` of `P` (Section 4.2): all variables in `𝒳_P` retain their
values (while channels may change due to another process). -/
def EmptyStep (P : SeqProcess sig) (s s' : ProcessState sig) : Prop :=
  ∀ {τ : sig.Ty} (x : sig.Var τ), ⟨τ, x⟩ ∈ P.allVars → s.val.get x = s'.val.get x

/-- Every edge step of `P` leaves variables outside `mutVars` (other than `at_P`, which is in
`P.privVars`) unchanged. -/
theorem EdgeStep.preserves_not_mem {P : SeqProcess sig} {mutVars : Set (TypedVar sig)}
    {e : SPEdge sig (sig.Val P.nodeTy)} {s s' : ProcessState sig}
    (h : P.EdgeStep mutVars e s s') (hat : ⟨P.nodeTy, P.atVar⟩ ∈ mutVars)
    {τ : sig.Ty} (x : sig.Var τ) (hx : ⟨τ, x⟩ ∉ mutVars) : s'.val.get x = s.val.get x := by
  rcases h with ⟨_, sMid, hstep, rfl⟩
  have hne : (⟨τ, x⟩ : TypedVar sig) ≠ ⟨P.nodeTy, P.atVar⟩ := fun heq ↦ hx (heq ▸ hat)
  rw [ProcessState.updateVal_val, Valuation.update_of_ne sMid.val e.dst hne]
  exact hstep.preserves_not_mem x hx

/-- Node reduction operation on a sequential process (Section 4.2): removes a non-initial,
self-loop-free node `v` when either all incoming edges or all outgoing edges are internal, and
replaces paths `v₁ →^{α₁} v →^{α₂} v₂` with concatenated edges `v₁ →^{α₁ α₂} v₂`. -/
def reduce (P : SeqProcess sig) (v : sig.Val P.nodeTy)
    (_hvInit : v ≠ P.initNode)
    (_hvNoLoop : ∀ e ∈ P.edges, ¬ (e.src = v ∧ e.dst = v))
    (hInt : (∀ e ∈ P.edges, e.dst = v → e.action.isInternal = true) ∨
      (∀ e ∈ P.edges, e.src = v → e.action.isInternal = true)) : SeqProcess sig where
  nodeTy := P.nodeTy
  initNode := P.initNode
  atVar := P.atVar
  edges :=
    { e ∈ P.edges | e.src ≠ v ∧ e.dst ≠ v } ∪
    { e | ∃ (e₁ : SPEdge sig (sig.Val P.nodeTy)) (e₂ : SPEdge sig (sig.Val P.nodeTy))
        (h₁ : e₁ ∈ P.edges) (h₂ : e₂ ∈ P.edges)
        (hd : e₁.dst = v) (hs : e₂.src = v),
        e.src = e₁.src ∧ e.dst = e₂.dst ∧
        e.action = e₁.action.append e₂.action (hInt.imp (fun h ↦ h e₁ h₁ hd) (fun h ↦ h e₂ h₂ hs)) }
  inputVars := P.inputVars
  privVars := P.privVars
  atVar_mem_priv := P.atVar_mem_priv
  disjoint_input_priv := P.disjoint_input_priv
  initCond := P.initCond

end SeqProcess

/-- A distributed process `𝒫 = {P_i | i ∈ I}` (Section 4.3), optionally equipped with auxiliary
(ghost) variables `ℐ` and their initial condition (Section 4.4). For an unaugmented distributed
process, `auxVars = ∅` and `auxInitCond` is identically `true`. -/
structure DistProcess (sig : Signature.{u, v, w, z}) (ι : Type*) where
  /-- Component sequential processes `P_i`. -/
  proc : ι → SeqProcess sig
  /-- Private variables of distinct processes are pairwise disjoint. -/
  pairwise_disjoint_priv : Pairwise fun i j ↦ Disjoint (proc i).privVars (proc j).privVars
  /-- Input variables of every process are disjoint from private variables of every process. -/
  disjoint_input_priv : ∀ i j, Disjoint (proc i).inputVars (proc j).privVars
  /-- Auxiliary (ghost) variables `ℐ` (empty for unaugmented DPs). -/
  auxVars : Set (TypedVar sig)
  /-- Auxiliary variables are disjoint from all input variables. -/
  disjoint_input_aux : ∀ i, Disjoint (proc i).inputVars auxVars
  /-- Auxiliary variables are disjoint from all private variables. -/
  disjoint_priv_aux : ∀ i, Disjoint (proc i).privVars auxVars
  /-- Initial condition on auxiliary variables. -/
  auxInitCond : Formula sig

/-- Construct an unaugmented distributed process with no auxiliary variables (`ℐ = ∅`). -/
def DistProcess.ofUnaugmented {sig : Signature.{u, v, w, z}} {ι : Type*}
    (proc : ι → SeqProcess sig)
    (pairwise_disjoint_priv : Pairwise fun i j ↦ Disjoint (proc i).privVars (proc j).privVars)
    (disjoint_input_priv : ∀ i j, Disjoint (proc i).inputVars (proc j).privVars) :
    DistProcess sig ι where
  proc := proc
  pairwise_disjoint_priv := pairwise_disjoint_priv
  disjoint_input_priv := disjoint_input_priv
  auxVars := ∅
  disjoint_input_aux := fun _ ↦ Set.disjoint_empty _
  disjoint_priv_aux := fun _ ↦ Set.disjoint_empty _
  auxInitCond := Term.val (sig.valBool.symm true)

/-- Transition label `P_i^{v → v'}` of a distributed process: the acting process index `i` and
its fired edge `e`. -/
structure DPLabel (sig : Signature.{u, v, w, z}) {ι : Type*} (dp : DistProcess sig ι) where
  /-- Index `i ∈ I` of the acting sequential process. -/
  idx : ι
  /-- Edge of `P_i` fired in this transition. -/
  edge : SPEdge sig (sig.Val (dp.proc idx).nodeTy)

namespace DistProcess

variable {sig : Signature.{u, v, w, z}} {ι : Type*}

/-- Mutable variable set of process `i` in `dp`: its own private variables plus any auxiliary
variables. -/
def mutVars (dp : DistProcess sig ι) (i : ι) : Set (TypedVar sig) :=
  (dp.proc i).privVars ∪ dp.auxVars

theorem mem_mutVars_iff (dp : DistProcess sig ι) (i : ι) (x : TypedVar sig) :
    x ∈ dp.mutVars i ↔ x ∈ (dp.proc i).privVars ∨ x ∈ dp.auxVars := Iff.rfl

/-- The Labelled Transition System (`Cslib.LTS`) associated with a distributed process
(Section 4.3, equation (7)). -/
def lts (dp : DistProcess sig ι) :
    Cslib.LTS (ProcessState sig) (DPLabel sig dp) where
  Tr s μ s' :=
    μ.edge ∈ (dp.proc μ.idx).edges ∧
    (dp.proc μ.idx).EdgeStep (dp.mutVars μ.idx) μ.edge s s'

theorem lts_tr_iff (dp : DistProcess sig ι) (s s' : ProcessState sig) (μ : DPLabel sig dp) :
    dp.lts.Tr s μ s' ↔
      μ.edge ∈ (dp.proc μ.idx).edges ∧
      (dp.proc μ.idx).EdgeStep (dp.mutVars μ.idx) μ.edge s s' := Iff.rfl

/-- A state `s` is initial (`0_𝒫`, Section 4.3) if it is initial for every `P_i` and satisfies
the auxiliary initial condition. -/
def IsInitial (dp : DistProcess sig ι) (s : ProcessState sig) : Prop :=
  (∀ i : ι, (dp.proc i).IsInitial s) ∧ dp.auxInitCond.evalBool s.val = true

theorem isInitial_iff (dp : DistProcess sig ι) (s : ProcessState sig) :
    dp.IsInitial s ↔ (∀ i : ι, (dp.proc i).IsInitial s) ∧ dp.auxInitCond.evalBool s.val = true :=
  Iff.rfl

/-- A state `s` is terminal for `𝒫` (Section 4.3) if `s` is terminal for every `P_i`. -/
def IsTerminal (dp : DistProcess sig ι) (s : ProcessState sig) : Prop :=
  ∀ i : ι, (dp.proc i).IsTerminal s

theorem isTerminal_iff (dp : DistProcess sig ι) (s : ProcessState sig) :
    dp.IsTerminal s ↔ ∀ i : ι, (dp.proc i).IsTerminal s := Iff.rfl

/-- A state `s` is a deadlock of `𝒫` (Section 4.3) if it is non-terminal and admits no outgoing
transition in `dp.lts`. -/
def IsDeadlock (dp : DistProcess sig ι) (s : ProcessState sig) : Prop :=
  ¬ dp.IsTerminal s ∧ dp.lts.IsTerminal s

theorem isDeadlock_iff (dp : DistProcess sig ι) (s : ProcessState sig) :
    dp.IsDeadlock s ↔ ¬ dp.IsTerminal s ∧ dp.lts.IsTerminal s := Iff.rfl

/-- A state `s` is reachable (`s ∈ Σ_𝒫`, Section 4.3) if it is reachable in `dp.lts` from some
initial state `0_𝒫`. -/
def Reachable (dp : DistProcess sig ι) (s : ProcessState sig) : Prop :=
  ∃ s₀, dp.IsInitial s₀ ∧ dp.lts.CanReach s₀ s

theorem reachable_iff (dp : DistProcess sig ι) (s : ProcessState sig) :
    dp.Reachable s ↔ ∃ s₀, dp.IsInitial s₀ ∧ dp.lts.CanReach s₀ s := Iff.rfl

/-- Every distributed transition `P_i^{v → v'} : s → s'` induces an empty transition
`s_{i'} → s'_{i'}` on every other process `i' ≠ i` (Section 4.3, equation (7)). -/
theorem tr_emptyStep_other (dp : DistProcess sig ι) {s s' : ProcessState sig}
    {μ : DPLabel sig dp} (h : dp.lts.Tr s μ s') {i' : ι} (hne : i' ≠ μ.idx) :
    (dp.proc i').EmptyStep s s' := by
  intro τ x hx
  have hxnot : ⟨τ, x⟩ ∉ dp.mutVars μ.idx := by
    rintro (hpriv | haux)
    · rcases hx with hin | hpriv'
      · exact Set.disjoint_left.mp (dp.disjoint_input_priv i' μ.idx) hin hpriv
      · exact Set.disjoint_left.mp (dp.pairwise_disjoint_priv hne) hpriv' hpriv
    · rcases hx with hin | hpriv'
      · exact Set.disjoint_left.mp (dp.disjoint_input_aux i') hin haux
      · exact Set.disjoint_left.mp (dp.disjoint_priv_aux i') hpriv' haux
  have hat : ⟨(dp.proc μ.idx).nodeTy, (dp.proc μ.idx).atVar⟩ ∈ dp.mutVars μ.idx :=
    Or.inl (dp.proc μ.idx).atVar_mem_priv
  exact (h.2.preserves_not_mem hat x hxnot).symm

/-- Every distributed transition preserves every input variable of every component process. -/
theorem tr_preserves_input (dp : DistProcess sig ι) {s s' : ProcessState sig}
    {μ : DPLabel sig dp} (h : dp.lts.Tr s μ s') {i : ι} {τ : sig.Ty} (x : sig.Var τ)
    (hx : ⟨τ, x⟩ ∈ (dp.proc i).inputVars) : s'.val.get x = s.val.get x := by
  have hxnot : ⟨τ, x⟩ ∉ dp.mutVars μ.idx := by
    rintro (hpriv | haux)
    · exact Set.disjoint_left.mp (dp.disjoint_input_priv i μ.idx) hx hpriv
    · exact Set.disjoint_left.mp (dp.disjoint_input_aux i) hx haux
  have hat : ⟨(dp.proc μ.idx).nodeTy, (dp.proc μ.idx).atVar⟩ ∈ dp.mutVars μ.idx :=
    Or.inl (dp.proc μ.idx).atVar_mem_priv
  exact h.2.preserves_not_mem hat x hxnot

/-- Inductive invariance principle on reachable states of a distributed process, delegating
multistep induction to `Cslib.LTS.mtrInv_of_trInv`. -/
theorem reachable_inv (dp : DistProcess sig ι) {P : ProcessState sig → Prop}
    (hInit : ∀ s₀, dp.IsInitial s₀ → P s₀)
    (hStep : dp.lts.TrInv P) :
    ∀ s, dp.Reachable s → P s := by
  rintro s ⟨s₀, hs₀, μs, hmtr⟩
  exact Cslib.LTS.mtrInv_of_trInv hStep s₀ μs s hmtr (hInit s₀ hs₀)

/-- Two process states agree outside a set `auxVars` of auxiliary variables when their channel
queues coincide and their valuations agree on all non-auxiliary variables. -/
def AuxAgree (auxVars : Set (TypedVar sig)) (s₁ s₂ : ProcessState sig) : Prop :=
  (∀ {τ : sig.Ty} (x : sig.Var τ), ⟨τ, x⟩ ∉ auxVars → s₁.val.get x = s₂.val.get x) ∧
  s₁.chan = s₂.chan

theorem auxAgree_iff (auxVars : Set (TypedVar sig)) (s₁ s₂ : ProcessState sig) :
    AuxAgree auxVars s₁ s₂ ↔
      (∀ {τ : sig.Ty} (x : sig.Var τ), ⟨τ, x⟩ ∉ auxVars → s₁.val.get x = s₂.val.get x) ∧
      s₁.chan = s₂.chan := Iff.rfl

/-- A lockstep bisimulation witnessing that `dpAug` is an auxiliary-variable augmentation of `dp`
(Section 4.4): initial states lift, transitions lift and project across `AuxAgree`, and
terminality depends only on non-auxiliary state. -/
structure AuxExtension (dp dpAug : DistProcess sig ι) : Prop where
  /-- Every initial state of `dp` admits a matching initial state of `dpAug`. -/
  init_lift : ∀ s₀, dp.IsInitial s₀ → ∃ t₀, dpAug.IsInitial t₀ ∧ AuxAgree dpAug.auxVars s₀ t₀
  /-- Every transition of `dp` lifts across `AuxAgree` to a transition of `dpAug`. -/
  step_lift : ∀ s s' t μ, AuxAgree dpAug.auxVars s t → dp.lts.Tr s μ s' →
    ∃ μ' t', dpAug.lts.Tr t μ' t' ∧ AuxAgree dpAug.auxVars s' t'
  /-- Every transition of `dpAug` projects across `AuxAgree` to a transition of `dp`. -/
  step_proj : ∀ s t t' μ', AuxAgree dpAug.auxVars s t → dpAug.lts.Tr t μ' t' →
    ∃ μ s', dp.lts.Tr s μ s' ∧ AuxAgree dpAug.auxVars s' t'
  /-- Terminality is invariant under `AuxAgree`. -/
  terminal_iff : ∀ s t, AuxAgree dpAug.auxVars s t → (dp.IsTerminal s ↔ dpAug.IsTerminal t)

/-- Multistep lift along an auxiliary-variable extension. -/
theorem AuxExtension.mtr_lift {dp dpAug : DistProcess sig ι} (hExt : AuxExtension dp dpAug)
    {s₁ s₂ t₁ : ProcessState sig} {μs : List (DPLabel sig dp)}
    (hag : AuxAgree dpAug.auxVars s₁ t₁) (hmtr : dp.lts.MTr s₁ μs s₂) :
    ∃ μs' t₂, dpAug.lts.MTr t₁ μs' t₂ ∧ μs'.length = μs.length ∧ AuxAgree dpAug.auxVars s₂ t₂ := by
  induction hmtr generalizing t₁ with
  | refl =>
    exact ⟨[], t₁, .refl, rfl, hag⟩
  | stepL htr _ ih =>
    obtain ⟨μ', tMid, htr', hagMid⟩ := hExt.step_lift _ _ _ _ hag htr
    obtain ⟨μs', t₂, hmtr', hlen, hag₂⟩ := ih hagMid
    exact ⟨μ' :: μs', t₂, .stepL htr' hmtr', by simp [hlen], hag₂⟩

/-- Every reachable state of `dp` is shadowed by a reachable state of its auxiliary extension
`dpAug`. -/
theorem AuxExtension.reachable_lift {dp dpAug : DistProcess sig ι} (hExt : AuxExtension dp dpAug)
    {s : ProcessState sig} (hreach : dp.Reachable s) :
    ∃ t, dpAug.Reachable t ∧ AuxAgree dpAug.auxVars s t := by
  rcases hreach with ⟨s₀, hs₀, μs, hmtr⟩
  obtain ⟨t₀, ht₀, hag₀⟩ := hExt.init_lift s₀ hs₀
  obtain ⟨μs', t, hmtr', _, hag⟩ := hExt.mtr_lift hag₀ hmtr
  exact ⟨t, ⟨t₀, ht₀, μs', hmtr'⟩, hag⟩

/-- Deadlock freedom transfers from an auxiliary extension `dpAug` back to `dp`. -/
theorem AuxExtension.no_deadlock {dp dpAug : DistProcess sig ι} (hExt : AuxExtension dp dpAug)
    (hNoDead : ∀ t, dpAug.Reachable t → ¬ dpAug.IsDeadlock t) :
    ∀ s, dp.Reachable s → ¬ dp.IsDeadlock s := by
  intro s hreach ⟨hnonterm, hnotr⟩
  obtain ⟨t, htReach, hag⟩ := hExt.reachable_lift hreach
  apply hNoDead t htReach
  refine ⟨fun htTerm ↦ hnonterm ((hExt.terminal_iff s t hag).mpr htTerm), ?_⟩
  intro μ' t' htr'
  obtain ⟨μ, s', htr, _⟩ := hExt.step_proj s t t' μ' hag htr'
  exact hnotr μ s' htr

/-- Absence of infinite executions (`Cslib.LTS.OmegaExecution`) transfers from an auxiliary
extension `dpAug` back to `dp`. -/
theorem AuxExtension.no_omegaExecution {dp dpAug : DistProcess sig ι} (hExt : AuxExtension dp dpAug)
    (hTerm : ¬ ∃ ts νs, dpAug.IsInitial (ts 0) ∧ dpAug.lts.OmegaExecution ts νs) :
    ¬ ∃ ss μs, dp.IsInitial (ss 0) ∧ dp.lts.OmegaExecution ss μs := by
  rintro ⟨ss, μs, hinit, hω⟩
  obtain ⟨t₀, ht₀, hag₀⟩ := hExt.init_lift (ss 0) hinit
  have hstep : ∀ n (t : ProcessState sig), AuxAgree dpAug.auxVars (ss n) t →
      ∃ p : DPLabel sig dpAug × ProcessState sig,
        dpAug.lts.Tr t p.1 p.2 ∧ AuxAgree dpAug.auxVars (ss (n + 1)) p.2 := by
    intro n t hag
    obtain ⟨μ', t', htr', hag'⟩ := hExt.step_lift (ss n) (ss (n + 1)) t (μs n) hag (hω n)
    exact ⟨(μ', t'), htr', hag'⟩
  classical
  let build : (n : ℕ) → { t : ProcessState sig // AuxAgree dpAug.auxVars (ss n) t } :=
    Nat.rec ⟨t₀, hag₀⟩ fun n prev ↦
      ⟨(Classical.choose (hstep n prev.1 prev.2)).2,
        (Classical.choose_spec (hstep n prev.1 prev.2)).2⟩
  let ts : Cslib.ωSequence (ProcessState sig) := fun n ↦ (build n).1
  let νs : Cslib.ωSequence (DPLabel sig dpAug) :=
    fun n ↦ (Classical.choose (hstep n (build n).1 (build n).2)).1
  apply hTerm
  refine ⟨ts, νs, ht₀, fun n ↦ ?_⟩
  exact (Classical.choose_spec (hstep n (build n).1 (build n).2)).1

/-- Execution-length bounds transfer from an auxiliary extension `dpAug` back to `dp`. -/
theorem AuxExtension.bounded_of_init {dp dpAug : DistProcess sig ι} (hExt : AuxExtension dp dpAug)
    {B : ProcessState sig → ℕ}
    (hB : ∀ s₀ t₀, AuxAgree dpAug.auxVars s₀ t₀ → B s₀ = B t₀)
    (hBound : ∀ t₀ μs' t, dpAug.IsInitial t₀ → dpAug.lts.MTr t₀ μs' t → μs'.length ≤ B t₀) :
    ∀ s₀ μs s, dp.IsInitial s₀ → dp.lts.MTr s₀ μs s → μs.length ≤ B s₀ := by
  intro s₀ μs s hs₀ hmtr
  obtain ⟨t₀, ht₀, hag₀⟩ := hExt.init_lift s₀ hs₀
  obtain ⟨μs', t, hmtr', hlen, _⟩ := hExt.mtr_lift hag₀ hmtr
  rw [← hlen, hB s₀ t₀ hag₀]
  exact hBound t₀ μs' t ht₀ hmtr'

end DistProcess

end Papers.arxiv_2110_08537
