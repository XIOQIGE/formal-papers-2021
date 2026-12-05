module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannick Chevalier, Michaël Rusinowitch,
   "Implementing Security Protocol Monitors", arXiv:2109.02802,
   https://arxiv.org/abs/2109.02802, DOI: https://doi.org/10.4204/EPTCS.342.3. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02802.DeductionSystem

import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn
import TauCeti.ModelTheory.Term.Substitution

/-!
# Traces, Active Frames, Evaluation, and Implementations

This module formalizes Section 2.2 ("Traces and active frames") of Chevalier and Rusinowitch,
*Implementing Security Protocol Monitors* (`arXiv:2109.02802`, `main.tex:470-632`).

## Main definitions

- `Polarity`, `LabeledMsg`, `Trace`: traces of `!`/`?`-labeled messages (Definition 2, `def:trace`)
  and trace operations (`IsPositive`, `IsNegative`, `input`, `output`, `flip`, `Equiv`).
- `ActiveFrame`: `D`-active frames `(T_i)_{1 ≤ i ≤ k}` (Definition 3, `def:active:frame`),
  input-variable elimination (`stepContext`, `toInputBased`), acceptance (`Accepts`), and
  evaluation (`eval`, Definition 4, `def:evaluation`).
- `ActiveFrame.IsImplementation`, `ActiveFrame.IsExecution`, `DeductionSystem.IsExecutable`:
  implementations, executions, and executable traces (Definition 5, `def:implementation`).

## Main results

- `ActiveFrame.toInputBased_accepts_iff`, `ActiveFrame.toInputBased_eval`: formalization of the
  input-variable WLOG reduction (`main.tex:535-540`).
- `ActiveFrame.evalContext_eval`: evaluating a `D`-context on `φ · Λ` reduces to evaluating the
  substituted input context on `Λ`.
- `ActiveFrame.IsImplementation.of_send_concat`, `ActiveFrame.IsImplementation.of_recv_concat`:
  prefix-restriction lemmas for implementations.
-/

public section

namespace Papers.arxiv_2109_02802

open FirstOrder FirstOrder.Language

universe u v w

/-- Non-dependent `Fin` snoc helper avoiding dependent-motive rewriting obstacles. -/
private def finSnoc {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) (i : Fin (n + 1)) : α :=
  if h : i.val < n then f ⟨i.val, h⟩ else x

@[simp] private theorem finSnoc_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) (i : Fin n) :
    finSnoc f x i.castSucc = f i := by
  simp only [finSnoc, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]

@[simp] private theorem finSnoc_last {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) :
    finSnoc f x (Fin.last n) = x := by
  simp only [finSnoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- Composition of two `Fin.cast` maps. -/
private theorem fin_cast_cast {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (i : Fin a) :
    (i.cast h₁).cast h₂ = i.cast (h₁.trans h₂) :=
  rfl

/-- Splitting `List.Forall₂` across `++` when left lengths agree. -/
private theorem forall₂_append_split {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h : List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)) (hlen : l₁.length = r₁.length) :
    List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂ := by
  induction l₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil => exact ⟨List.Forall₂.nil, h⟩
    | cons _ _ => simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one] at hlen
  | cons a t₁ ih =>
    cases r₁ with
    | nil => simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero] at hlen
    | cons b s₁ =>
      cases h with
      | cons hab hrest =>
        have hlen' : t₁.length = s₁.length := by
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          exact hlen
        obtain ⟨h₁, h₂⟩ := ih hrest hlen'
        exact ⟨List.Forall₂.cons hab h₁, h₂⟩

/-! ### Traces and trace operations (Definition 2, `def:trace`) -/

/-- Polarity (direction label) of a message in a trace: `!` (`send`) or `?` (`recv`). -/
inductive Polarity : Type
  | send
  | recv
  deriving DecidableEq, Repr

namespace Polarity

/-- Inverts a polarity (`!` ↔ `?`). -/
def flip : Polarity → Polarity
  | send => recv
  | recv => send

/-- Encodes a polarity as a Boolean (`send ↦ true`, `recv ↦ false`). -/
def toBool : Polarity → Bool
  | send => true
  | recv => false

/-- Decodes a Boolean into a polarity (`true ↦ send`, `false ↦ recv`). -/
def ofBool : Bool → Polarity
  | true => send
  | false => recv

/-- Equivalence between `Polarity` and `Bool`. -/
def equivBool : Polarity ≃ Bool where
  toFun := toBool
  invFun := ofBool
  left_inv p := by cases p <;> rfl
  right_inv b := by cases b <;> rfl

/-- Applying `equivBool` equals `toBool`. -/
@[simp] theorem equivBool_apply (p : Polarity) : equivBool p = p.toBool := by
  rfl

/-- Applying `equivBool.symm` equals `ofBool`. -/
@[simp] theorem equivBool_symm_apply (b : Bool) : equivBool.symm b = ofBool b := by
  rfl

/-- Flipping a polarity twice is the identity. -/
@[simp] theorem flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- `flip` on `send` is `recv`. -/
@[simp] theorem flip_send : Polarity.send.flip = Polarity.recv := by
  rfl

/-- `flip` on `recv` is `send`. -/
@[simp] theorem flip_recv : Polarity.recv.flip = Polarity.send := by
  rfl

end Polarity

/-- A labeled message `(!t)` or `(?t)` in a trace (Definition 2, `def:trace`). -/
@[ext] structure LabeledMsg (τ : Type w) : Type w where
  /-- Polarity (`!` for sent, `?` for received). -/
  polarity : Polarity
  /-- The message payload. -/
  msg : τ
  deriving DecidableEq

/-- A trace is a finite sequence of labeled messages (Definition 2, `def:trace`). -/
abbrev Trace (τ : Type w) : Type w :=
  List (LabeledMsg τ)

namespace Trace

variable {τ : Type w}

/-- A trace is positive if all of its labels are `!` (`send`). -/
def IsPositive (Λ : Trace τ) : Prop :=
  ∀ e ∈ Λ, e.polarity = Polarity.send

/-- Semantic characterization of `Trace.IsPositive`. -/
theorem isPositive_iff (Λ : Trace τ) :
    Trace.IsPositive Λ ↔ ∀ e ∈ Λ, e.polarity = Polarity.send := by
  rfl

/-- A trace is negative if all of its labels are `?` (`recv`). -/
def IsNegative (Λ : Trace τ) : Prop :=
  ∀ e ∈ Λ, e.polarity = Polarity.recv

/-- Semantic characterization of `Trace.IsNegative`. -/
theorem isNegative_iff (Λ : Trace τ) :
    Trace.IsNegative Λ ↔ ∀ e ∈ Λ, e.polarity = Polarity.recv := by
  rfl

/-- Forms the positive trace `!m_1, ..., !m_n` from a list of messages. -/
def ofSent (ms : List τ) : Trace τ :=
  ms.map (LabeledMsg.mk Polarity.send)

/-- `Trace.ofSent` of the empty list is empty. -/
@[simp] theorem ofSent_nil : Trace.ofSent ([] : List τ) = [] := by
  rfl

/-- `Trace.ofSent` on `m :: ms` prepends `!m`. -/
@[simp] theorem ofSent_cons (m : τ) (ms : List τ) :
    Trace.ofSent (m :: ms) = LabeledMsg.mk Polarity.send m :: Trace.ofSent ms := by
  rfl

/-- Length of `Trace.ofSent ms`. -/
@[simp] theorem ofSent_length (ms : List τ) : (Trace.ofSent ms).length = ms.length := by
  simp only [ofSent, List.length_map]

/-- Entry `i` of `Trace.ofSent ms`. -/
@[simp] theorem ofSent_getElem (ms : List τ) (i : ℕ) (hi : i < (Trace.ofSent ms).length) :
    (Trace.ofSent ms)[i] = ⟨Polarity.send, ms[i]'(by simpa only [ofSent_length] using hi)⟩ := by
  simp only [ofSent, List.getElem_map]

/-- Extracting messages from `Trace.ofSent ms` recovers `ms`. -/
@[simp] theorem map_msg_ofSent (ms : List τ) :
    (Trace.ofSent ms).map LabeledMsg.msg = ms := by
  simp only [ofSent, List.map_map]
  exact List.map_id ms

/-- Forms the negative trace `?m_1, ..., ?m_n` from a list of messages. -/
def ofRecv (ms : List τ) : Trace τ :=
  ms.map (LabeledMsg.mk Polarity.recv)

/-- `Trace.ofRecv` of the empty list is empty. -/
@[simp] theorem ofRecv_nil : Trace.ofRecv ([] : List τ) = [] := by
  rfl

/-- `Trace.ofRecv` on `m :: ms` prepends `?m`. -/
@[simp] theorem ofRecv_cons (m : τ) (ms : List τ) :
    Trace.ofRecv (m :: ms) = LabeledMsg.mk Polarity.recv m :: Trace.ofRecv ms := by
  rfl

/-- The subsequence `Λ^?` of received messages in `Λ`. -/
def recvSubseq (Λ : Trace τ) : Trace τ :=
  Λ.filter (fun e => e.polarity == Polarity.recv)

/-- The subsequence `Λ^!` of sent messages in `Λ`. -/
def sentSubseq (Λ : Trace τ) : Trace τ :=
  Λ.filter (fun e => e.polarity == Polarity.send)

/-- The trace `-Λ` obtained by inverting all labels of `Λ`. -/
def flip (Λ : Trace τ) : Trace τ :=
  Λ.map (fun e => ⟨e.polarity.flip, e.msg⟩)

/-- The positive trace `input(Λ) = -Λ^?` of messages received in `Λ`. -/
def input (Λ : Trace τ) : Trace τ :=
  Trace.flip (Trace.recvSubseq Λ)

/-- The positive trace `output(Λ) = Λ^!` of messages sent in `Λ` (matching execution logs in
Section 4 and positive frames in Appendix A). -/
def output (Λ : Trace τ) : Trace τ :=
  Trace.sentSubseq Λ

/-- The polarity-inverted output subsequence `-Λ^!` (`main.tex:503`), having the same message
sequence as `output Λ`. -/
def negOutput (Λ : Trace τ) : Trace τ :=
  Trace.flip (Trace.sentSubseq Λ)

/-- The empty trace is positive. -/
@[simp] theorem isPositive_nil : Trace.IsPositive ([] : Trace τ) :=
  fun _ h => nomatch h

/-- `ofSent ms` is always positive. -/
theorem isPositive_ofSent (ms : List τ) : Trace.IsPositive (ofSent ms) := by
  intro e he
  simp only [ofSent, List.mem_map] at he
  obtain ⟨_, _, rfl⟩ := he
  rfl

/-- `input Λ` is always positive. -/
theorem isPositive_input (Λ : Trace τ) : Trace.IsPositive (Trace.input Λ) := by
  intro e he
  simp only [input, flip, recvSubseq, List.mem_map, List.mem_filter, beq_iff_eq] at he
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := he
  simp only [hx, Polarity.flip_recv]

/-- `output Λ` is always positive. -/
theorem isPositive_output (Λ : Trace τ) : Trace.IsPositive (Trace.output Λ) := by
  intro e he
  simp only [output, sentSubseq, List.mem_filter, beq_iff_eq] at he
  exact he.2

/-- Concatenation of two positive traces is positive. -/
theorem isPositive_append {Λ₁ Λ₂ : Trace τ}
    (h₁ : Trace.IsPositive Λ₁) (h₂ : Trace.IsPositive Λ₂) :
    Trace.IsPositive (Λ₁ ++ Λ₂) := by
  intro e he
  rw [List.mem_append] at he
  exact he.elim (h₁ e) (h₂ e)

/-- A positive trace is determined by its message sequence `Λ.map LabeledMsg.msg`. -/
theorem eq_ofSent_of_isPositive {Λ : Trace τ} (h : Trace.IsPositive Λ) :
    Λ = ofSent (Λ.map LabeledMsg.msg) := by
  induction Λ with
  | nil => rfl
  | cons e rest ih =>
    have he : e.polarity = Polarity.send := h e List.mem_cons_self
    have hrest : Trace.IsPositive rest := fun x hx => h x (List.mem_cons_of_mem e hx)
    simp only [ofSent, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih hrest⟩
    ext
    · exact he
    · rfl

/-- Two positive traces of equal length have identical polarity sequences. -/
theorem map_polarity_eq_of_isPositive {Λ₁ Λ₂ : Trace τ}
    (h₁ : Trace.IsPositive Λ₁) (h₂ : Trace.IsPositive Λ₂) (hlen : Λ₁.length = Λ₂.length) :
    Λ₁.map LabeledMsg.polarity = Λ₂.map LabeledMsg.polarity := by
  apply List.ext_getElem
  · simp only [List.length_map, hlen]
  · intro i hi₁ hi₂
    simp only [List.getElem_map]
    rw [h₁ _ (List.getElem_mem _), h₂ _ (List.getElem_mem _)]

/-- `input` distributes over trace concatenation. -/
theorem input_append (Λ₁ Λ₂ : Trace τ) :
    Trace.input (Λ₁ ++ Λ₂) = Trace.input Λ₁ ++ Trace.input Λ₂ := by
  simp only [input, recvSubseq, flip, List.filter_append, List.map_append]

/-- `output` distributes over trace concatenation. -/
theorem output_append (Λ₁ Λ₂ : Trace τ) :
    Trace.output (Λ₁ ++ Λ₂) = Trace.output Λ₁ ++ Trace.output Λ₂ := by
  simp only [output, sentSubseq, List.filter_append]

/-- `input` of the empty trace is empty. -/
@[simp] theorem input_nil : Trace.input ([] : Trace τ) = [] := by
  rfl

/-- `output` of the empty trace is empty. -/
@[simp] theorem output_nil : Trace.output ([] : Trace τ) = [] := by
  rfl

/-- Appending a sent message does not change `input`. -/
@[simp] theorem input_concat_send (Λ : Trace τ) (t : τ) :
    Trace.input (Λ ++ [LabeledMsg.mk Polarity.send t]) = Trace.input Λ := by
  rw [input_append, show Trace.input [LabeledMsg.mk Polarity.send t] = [] from rfl,
    List.append_nil]

/-- Appending a received message appends `!t` to `input`. -/
@[simp] theorem input_concat_recv (Λ : Trace τ) (t : τ) :
    Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t]) =
      Trace.input Λ ++ [LabeledMsg.mk Polarity.send t] := by
  rw [input_append]
  rfl

/-- Appending a sent message appends `!t` to `output`. -/
@[simp] theorem output_concat_send (Λ : Trace τ) (t : τ) :
    Trace.output (Λ ++ [LabeledMsg.mk Polarity.send t]) =
      Trace.output Λ ++ [LabeledMsg.mk Polarity.send t] := by
  rw [output_append]
  rfl

/-- Appending a received message does not change `output`. -/
@[simp] theorem output_concat_recv (Λ : Trace τ) (t : τ) :
    Trace.output (Λ ++ [LabeledMsg.mk Polarity.recv t]) = Trace.output Λ := by
  rw [output_append, show Trace.output [LabeledMsg.mk Polarity.recv t] = [] from rfl,
    List.append_nil]

/-- Prepending a sent message does not change `input`. -/
@[simp] theorem input_cons_send (t : τ) (Λ : Trace τ) :
    Trace.input (LabeledMsg.mk Polarity.send t :: Λ) = Trace.input Λ := by
  simpa only [List.singleton_append, List.nil_append] using
    (input_append [LabeledMsg.mk Polarity.send t] Λ).trans (by
      rw [show Trace.input [LabeledMsg.mk Polarity.send t] = [] from rfl, List.nil_append])

/-- Prepending a received message prepends `!t` to `input`. -/
@[simp] theorem input_cons_recv (t : τ) (Λ : Trace τ) :
    Trace.input (LabeledMsg.mk Polarity.recv t :: Λ) =
      LabeledMsg.mk Polarity.send t :: Trace.input Λ := by
  simpa only [List.singleton_append] using
    (input_append [LabeledMsg.mk Polarity.recv t] Λ).trans (by
      rw [show Trace.input [LabeledMsg.mk Polarity.recv t] =
        [LabeledMsg.mk Polarity.send t] from rfl, List.singleton_append])

/-- Prepending a sent message prepends `!t` to `output`. -/
@[simp] theorem output_cons_send (t : τ) (Λ : Trace τ) :
    Trace.output (LabeledMsg.mk Polarity.send t :: Λ) =
      LabeledMsg.mk Polarity.send t :: Trace.output Λ := by
  simpa only [List.singleton_append] using
    (output_append [LabeledMsg.mk Polarity.send t] Λ).trans (by
      rw [show Trace.output [LabeledMsg.mk Polarity.send t] =
        [LabeledMsg.mk Polarity.send t] from rfl, List.singleton_append])

/-- Prepending a received message does not change `output`. -/
@[simp] theorem output_cons_recv (t : τ) (Λ : Trace τ) :
    Trace.output (LabeledMsg.mk Polarity.recv t :: Λ) = Trace.output Λ := by
  simpa only [List.singleton_append, List.nil_append] using
    (output_append [LabeledMsg.mk Polarity.recv t] Λ).trans (by
      rw [show Trace.output [LabeledMsg.mk Polarity.recv t] = [] from rfl, List.nil_append])

/-- `input` of `ofRecv ms` is `ofSent ms`. -/
@[simp] theorem input_ofRecv (ms : List τ) :
    Trace.input (Trace.ofRecv ms) = Trace.ofSent ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    change Trace.input (LabeledMsg.mk Polarity.recv m :: Trace.ofRecv rest) =
      LabeledMsg.mk Polarity.send m :: Trace.ofSent rest
    rw [input_cons_recv, ih]

/-- `output` of `ofRecv ms` is empty. -/
@[simp] theorem output_ofRecv (ms : List τ) :
    Trace.output (Trace.ofRecv ms) = [] := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    change Trace.output (LabeledMsg.mk Polarity.recv m :: Trace.ofRecv rest) = []
    rw [output_cons_recv, ih]

/-- `negOutput` has the exact same underlying messages as `output`. -/
theorem map_msg_negOutput (Λ : Trace τ) :
    (Trace.negOutput Λ).map LabeledMsg.msg = (Trace.output Λ).map LabeledMsg.msg := by
  simp only [negOutput, output, flip, List.map_map]
  rfl

/-- Evaluates a `D`-context `C[v_1, ..., v_n]` on a trace `Λ` of length `n` (`C · Λ`). -/
def evalContext (D : DeductionSystem.{u}) {α : Type w}
    (Λ : Trace (D.lang.Term α)) (c : D.Context Λ.length) : D.lang.Term α :=
  D.evalContext c (fun i => (Λ.get i).msg)

/-- Semantic characterization of `Trace.evalContext`. -/
theorem evalContext_eq (D : DeductionSystem.{u}) {α : Type w}
    (Λ : Trace (D.lang.Term α)) (c : D.Context Λ.length) :
    Trace.evalContext D Λ c = D.evalContext c (fun i => (Λ.get i).msg) := by
  rfl

/-- A trace `Λ` satisfies `C_1 =? C_2` (`Λ ⊨ C_1 =? C_2`) iff `C_1 · Λ =_{E} C_2 · Λ`. -/
def SatisfiesEq (D : DeductionSystem.{u}) {α : Type w}
    (Λ : Trace (D.lang.Term α)) (c₁ c₂ : D.Context Λ.length) : Prop :=
  D.EqRel (Trace.evalContext D Λ c₁) (Trace.evalContext D Λ c₂)

/-- Semantic characterization of `Trace.SatisfiesEq`. -/
theorem satisfiesEq_iff (D : DeductionSystem.{u}) {α : Type w}
    (Λ : Trace (D.lang.Term α)) (c₁ c₂ : D.Context Λ.length) :
    Trace.SatisfiesEq D Λ c₁ c₂ ↔
      D.EqRel (Trace.evalContext D Λ c₁) (Trace.evalContext D Λ c₂) := by
  rfl

/-- A trace `Λ` satisfies a test system `S` (`Λ ⊨ S`) iff `σ_Λ ⊨ S`. -/
def SatisfiesTestSystem (D : DeductionSystem.{u}) {α : Type w}
    (Λ : Trace (D.lang.Term α)) (S : D.TestSystem Λ.length) : Prop :=
  D.SatisfiesTestSystem S (fun i => (Λ.get i).msg)

/-- Semantic characterization of `Trace.SatisfiesTestSystem`. -/
theorem satisfiesTestSystem_iff (D : DeductionSystem.{u}) {α : Type w}
    (Λ : Trace (D.lang.Term α)) (S : D.TestSystem Λ.length) :
    Trace.SatisfiesTestSystem D Λ S ↔ D.SatisfiesTestSystem S (fun i => (Λ.get i).msg) := by
  rfl

/-- Equality of traces modulo the equational theory `=_{E}` (`Λ₁ =_{E} Λ₂`): identical length,
identical polarities at every position, and `=_{E}`-equivalent messages at every position. -/
def Equiv (D : DeductionSystem.{u}) {α : Type w}
    (Λ₁ Λ₂ : Trace (D.lang.Term α)) : Prop :=
  List.Forall₂ (fun e₁ e₂ => e₁.polarity = e₂.polarity ∧ D.EqRel e₁.msg e₂.msg) Λ₁ Λ₂

/-- Empty traces are `=_{E}`-equivalent. -/
theorem Equiv.nil (D : DeductionSystem.{u}) {α : Type w} :
    Trace.Equiv D ([] : Trace (D.lang.Term α)) [] :=
  List.Forall₂.nil

/-- Prepending `=_{E}`-equivalent entries preserves `Trace.Equiv`. -/
theorem Equiv.cons {D : DeductionSystem.{u}} {α : Type w}
    {e₁ e₂ : LabeledMsg (D.lang.Term α)} {Λ₁ Λ₂ : Trace (D.lang.Term α)}
    (hp : e₁.polarity = e₂.polarity) (hm : D.EqRel e₁.msg e₂.msg)
    (h : Trace.Equiv D Λ₁ Λ₂) :
    Trace.Equiv D (e₁ :: Λ₁) (e₂ :: Λ₂) :=
  List.Forall₂.cons ⟨hp, hm⟩ h

/-- Pointwise `getElem` characterization of `Trace.Equiv`. -/
theorem Equiv.of_getElem {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (hlen : Λ₁.length = Λ₂.length)
    (h : ∀ (i : ℕ) (hi₁ : i < Λ₁.length) (hi₂ : i < Λ₂.length),
      Λ₁[i].polarity = Λ₂[i].polarity ∧ D.EqRel Λ₁[i].msg Λ₂[i].msg) :
    Trace.Equiv D Λ₁ Λ₂ :=
  List.forall₂_iff_get.mpr ⟨hlen, fun i hi₁ hi₂ => h i hi₁ hi₂⟩

/-- `Trace.Equiv` is reflexive. -/
theorem Equiv.refl (D : DeductionSystem.{u}) {α : Type w} (Λ : Trace (D.lang.Term α)) :
    Trace.Equiv D Λ Λ := by
  induction Λ with
  | nil => exact List.Forall₂.nil
  | cons e rest ih => exact List.Forall₂.cons ⟨rfl, DeductionSystem.EqRel.refl e.msg⟩ ih

/-- `Trace.Equiv` is symmetric. -/
theorem Equiv.symm {D : DeductionSystem.{u}} {α : Type w} {Λ₁ Λ₂ : Trace (D.lang.Term α)}
    (h : Trace.Equiv D Λ₁ Λ₂) : Trace.Equiv D Λ₂ Λ₁ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons ⟨hab.1.symm, DeductionSystem.EqRel.symm hab.2⟩ ih

/-- `Trace.Equiv` is transitive. -/
theorem Equiv.trans {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ Λ₃ : Trace (D.lang.Term α)}
    (h₁ : Trace.Equiv D Λ₁ Λ₂) (h₂ : Trace.Equiv D Λ₂ Λ₃) : Trace.Equiv D Λ₁ Λ₃ := by
  induction h₁ generalizing Λ₃ with
  | nil =>
    cases h₂
    exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc h₂' =>
      exact List.Forall₂.cons
        ⟨hab.1.trans hbc.1, DeductionSystem.EqRel.trans hab.2 hbc.2⟩ (ih h₂')

/-- `=_{E}`-equivalent traces have the same length. -/
theorem Equiv.length_eq {D : DeductionSystem.{u}} {α : Type w} {Λ₁ Λ₂ : Trace (D.lang.Term α)}
    (h : Trace.Equiv D Λ₁ Λ₂) : Λ₁.length = Λ₂.length :=
  List.Forall₂.length_eq h

/-- `=_{E}`-equivalent traces have the same polarity sequence. -/
theorem Equiv.polarities_eq {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : Trace.Equiv D Λ₁ Λ₂) :
    Λ₁.map LabeledMsg.polarity = Λ₂.map LabeledMsg.polarity := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hab.1, ih]

/-- `=_{E}`-equivalence is preserved by concatenation. -/
theorem Equiv.append {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ Λ₃ Λ₄ : Trace (D.lang.Term α)}
    (h₁ : Trace.Equiv D Λ₁ Λ₂) (h₂ : Trace.Equiv D Λ₃ Λ₄) :
    Trace.Equiv D (Λ₁ ++ Λ₃) (Λ₂ ++ Λ₄) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-- `=_{E}`-equivalence is preserved by taking `input`. -/
theorem Equiv.input {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : Trace.Equiv D Λ₁ Λ₂) :
    Trace.Equiv D (Trace.input Λ₁) (Trace.input Λ₂) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l₁ l₂ hab _ ih =>
    rcases a with ⟨pa, ma⟩
    rcases b with ⟨pb, mb⟩
    obtain ⟨rfl, hm⟩ := hab
    cases pa with
    | send =>
      change Trace.Equiv D (Trace.input ([LabeledMsg.mk Polarity.send ma] ++ l₁))
        (Trace.input ([LabeledMsg.mk Polarity.send mb] ++ l₂))
      rw [Trace.input_append, Trace.input_append]
      exact ih
    | recv =>
      change Trace.Equiv D (Trace.input ([LabeledMsg.mk Polarity.recv ma] ++ l₁))
        (Trace.input ([LabeledMsg.mk Polarity.recv mb] ++ l₂))
      rw [Trace.input_append, Trace.input_append]
      exact List.Forall₂.cons ⟨rfl, hm⟩ ih

/-- `=_{E}`-equivalence is preserved by taking `output`. -/
theorem Equiv.output {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : Trace.Equiv D Λ₁ Λ₂) :
    Trace.Equiv D (Trace.output Λ₁) (Trace.output Λ₂) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l₁ l₂ hab _ ih =>
    rcases a with ⟨pa, ma⟩
    rcases b with ⟨pb, mb⟩
    obtain ⟨rfl, hm⟩ := hab
    cases pa with
    | send =>
      change Trace.Equiv D (Trace.output ([LabeledMsg.mk Polarity.send ma] ++ l₁))
        (Trace.output ([LabeledMsg.mk Polarity.send mb] ++ l₂))
      rw [Trace.output_append, Trace.output_append]
      exact List.Forall₂.cons ⟨rfl, hm⟩ ih
    | recv =>
      change Trace.Equiv D (Trace.output ([LabeledMsg.mk Polarity.recv ma] ++ l₁))
        (Trace.output ([LabeledMsg.mk Polarity.recv mb] ++ l₂))
      rw [Trace.output_append, Trace.output_append]
      exact ih

/-- Entrywise message equivalence from `Trace.Equiv`. -/
theorem Equiv.msg_get {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : Trace.Equiv D Λ₁ Λ₂) (i : Fin Λ₁.length) :
    D.EqRel (Λ₁.get i).msg (Λ₂.get (i.cast h.length_eq)).msg := by
  have hrel := List.forall₂_iff_get.mp h
  exact (hrel.2 i.val i.isLt (h.length_eq ▸ i.isLt)).2

/-- Evaluating a context on `=_{E}`-equivalent traces gives `=_{E}`-equivalent terms. -/
theorem Equiv.evalContext {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : Trace.Equiv D Λ₁ Λ₂) (c : D.Context Λ₁.length) :
    D.EqRel (Trace.evalContext D Λ₁ c)
      (Trace.evalContext D Λ₂ (c.relabel (Fin.cast h.length_eq))) := by
  simp only [Trace.evalContext, D.evalContext_relabel]
  exact D.eqRel_evalContext_congr c (fun i => h.msg_get i)

end Trace

/-! ### Active frames and evaluation (Definitions 3–4, `def:active:frame`, `def:evaluation`) -/

/-- A `D`-active frame of length `n` (Definition 3, `def:active:frame`), built step by step:
each step `i` is either a send (`!v_i` with `v_i =? C_i[v_1, ..., v_{i-1}]`) or a receive
(`?v_i` with test system `S_i[v_1, ..., v_i]`). -/
inductive ActiveFrame (D : DeductionSystem.{u}) : ℕ → Type u where
  /-- Empty active frame of length `0`. -/
  | nil : ActiveFrame D 0
  /-- Send step `!v_{n+1}` with context `ctx[v_1, ..., v_n]`. -/
  | send {n : ℕ} (φ : ActiveFrame D n) (ctx : D.Context n) : ActiveFrame D (n + 1)
  /-- Receive step `?v_{n+1}` with test system `tests[v_1, ..., v_{n+1}]`. -/
  | recv {n : ℕ} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1)) : ActiveFrame D (n + 1)

namespace ActiveFrame

variable {D : DeductionSystem.{u}}

/-- The number of receive (`?`) steps (input variables) in an active frame `φ`. -/
@[expose] def numInputs : ∀ {n : ℕ}, ActiveFrame D n → ℕ
  | _, .nil => 0
  | _, .send φ _ => φ.numInputs
  | _, .recv φ _ => φ.numInputs + 1

/-- `numInputs` of `nil` is `0`. -/
@[simp] theorem numInputs_nil : (ActiveFrame.nil (D := D)).numInputs = 0 := rfl

/-- `numInputs` of `send φ ctx` equals `φ.numInputs`. -/
@[simp] theorem numInputs_send {n : ℕ} (φ : ActiveFrame D n) (ctx : D.Context n) :
    (ActiveFrame.send φ ctx).numInputs = φ.numInputs := rfl

/-- `numInputs` of `recv φ tests` equals `φ.numInputs + 1`. -/
@[simp] theorem numInputs_recv {n : ℕ} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1)) :
    (ActiveFrame.recv φ tests).numInputs = φ.numInputs + 1 := rfl

/-- The polarity at step `i` of `φ`. -/
def polarityAt : ∀ {n : ℕ}, ActiveFrame D n → Fin n → Polarity
  | _, .nil => Fin.elim0
  | _, .send φ _ => finSnoc φ.polarityAt Polarity.send
  | _, .recv φ _ => finSnoc φ.polarityAt Polarity.recv

/-- The full polarity sequence of `φ`. -/
def polarities {n : ℕ} (φ : ActiveFrame D n) : List Polarity :=
  List.ofFn φ.polarityAt

/-- `polarities` of `send φ ctx` appends `Polarity.send`. -/
theorem polarities_send {n : ℕ} (φ : ActiveFrame D n) (ctx : D.Context n) :
    (ActiveFrame.send φ ctx).polarities = φ.polarities ++ [Polarity.send] := by
  dsimp only [polarities, polarityAt]
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1
    funext i
    rw [finSnoc_castSucc]
  · rw [finSnoc_last]

/-- `polarities` of `recv φ tests` appends `Polarity.recv`. -/
theorem polarities_recv {n : ℕ} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1)) :
    (ActiveFrame.recv φ tests).polarities = φ.polarities ++ [Polarity.recv] := by
  dsimp only [polarities, polarityAt]
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1
    funext i
    rw [finSnoc_castSucc]
  · rw [finSnoc_last]

/-- Expresses each step variable `v_i` (`i : Fin n`) purely as a `D`-context over the
`φ.numInputs` input variables (the recursive elimination of `main.tex:535-540`). -/
def stepContext : ∀ {n : ℕ} (φ : ActiveFrame D n), Fin n → D.Context φ.numInputs
  | _, .nil => Fin.elim0
  | _, .send φ ctx => finSnoc φ.stepContext (ctx.subst φ.stepContext)
  | _, .recv φ _ =>
      finSnoc (fun i => (φ.stepContext i).relabel Fin.castSucc) (Term.var (Fin.last φ.numInputs))

/-- `stepContext` of `send φ ctx` at an earlier position `i.castSucc` agrees with
`φ.stepContext i`. -/
theorem stepContext_send_castSucc {n : ℕ} (φ : ActiveFrame D n) (ctx : D.Context n) (i : Fin n) :
    (ActiveFrame.send φ ctx).stepContext i.castSucc = φ.stepContext i := by
  exact finSnoc_castSucc _ _ i

/-- `stepContext` of `send φ ctx` at the last position is `ctx.subst φ.stepContext`. -/
theorem stepContext_send_last {n : ℕ} (φ : ActiveFrame D n) (ctx : D.Context n) :
    (ActiveFrame.send φ ctx).stepContext (Fin.last n) = ctx.subst φ.stepContext := by
  exact finSnoc_last _ _

/-- `stepContext` of `recv φ tests` at an earlier position relabels `φ.stepContext i`. -/
theorem stepContext_recv_castSucc {n : ℕ} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1))
    (i : Fin n) :
    (ActiveFrame.recv φ tests).stepContext i.castSucc = (φ.stepContext i).relabel Fin.castSucc := by
  exact finSnoc_castSucc _ _ i

/-- `stepContext` of `recv φ tests` at the last position is `Term.var (Fin.last φ.numInputs)`. -/
theorem stepContext_recv_last {n : ℕ} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1)) :
    (ActiveFrame.recv φ tests).stepContext (Fin.last n) = Term.var (Fin.last φ.numInputs) := by
  exact finSnoc_last _ _

/-- Maps the `j`-th input variable index (`j : Fin φ.numInputs`) to its step position
`α_j : Fin n` in `φ`. -/
def inputStepIdx : ∀ {n : ℕ} (φ : ActiveFrame D n), Fin φ.numInputs → Fin n
  | _, .nil => Fin.elim0
  | _, .send φ _ => fun j => (φ.inputStepIdx j).castSucc
  | _, .recv φ _ => finSnoc (fun j => (φ.inputStepIdx j).castSucc) (Fin.last _)

/-- `stepContext` at an input position `inputStepIdx j` is literally `Term.var j`. -/
@[simp] theorem stepContext_inputStepIdx {n : ℕ} (φ : ActiveFrame D n) (j : Fin φ.numInputs) :
    φ.stepContext (φ.inputStepIdx j) = Term.var j := by
  induction φ with
  | nil => exact Fin.elim0 j
  | send φ ctx ih =>
    dsimp only [stepContext, inputStepIdx, numInputs] at j ⊢
    rw [finSnoc_castSucc]
    exact ih j
  | recv φ tests ih =>
    dsimp only [numInputs] at j
    refine Fin.lastCases ?_ ?_ j
    · simp only [stepContext, inputStepIdx, finSnoc_last]
    · intro k
      simp only [stepContext, inputStepIdx, finSnoc_castSucc, ih, Term.relabel]

/-- Every input step index `inputStepIdx j` has polarity `?` (`recv`). -/
theorem polarityAt_inputStepIdx {n : ℕ} (φ : ActiveFrame D n) (j : Fin φ.numInputs) :
    φ.polarityAt (φ.inputStepIdx j) = Polarity.recv := by
  induction φ with
  | nil => exact Fin.elim0 j
  | send φ _ ih =>
    dsimp only [polarityAt, inputStepIdx, numInputs] at j ⊢
    rw [finSnoc_castSucc]
    exact ih j
  | recv φ _ ih =>
    dsimp only [numInputs] at j
    refine Fin.lastCases ?_ ?_ j
    · simp only [polarityAt, inputStepIdx, finSnoc_last]
    · intro k
      simp only [polarityAt, inputStepIdx, finSnoc_castSucc, ih]

/-- The union of all test systems in `φ`, reduced to `D`-contexts over the `φ.numInputs` input
variables (Definition 4, `def:evaluation`). -/
def allInputTests : ∀ {n : ℕ} (φ : ActiveFrame D n), D.TestSystem φ.numInputs
  | _, .nil => []
  | _, .send φ _ => φ.allInputTests
  | _, .recv φ tests =>
      let sctx : Fin (_ + 1) → D.Context (φ.numInputs + 1) :=
        finSnoc (fun i => (φ.stepContext i).relabel Fin.castSucc) (Term.var (Fin.last φ.numInputs))
      (φ.allInputTests.map (fun p => (p.1.relabel Fin.castSucc, p.2.relabel Fin.castSucc))) ++
        (tests.map (fun p => (p.1.subst sctx, p.2.subst sctx)))

/-- `allInputTests` of `nil` is empty. -/
@[simp] theorem allInputTests_nil : (ActiveFrame.nil (D := D)).allInputTests = [] := by
  rfl

/-- `allInputTests` of `send φ ctx` equals `φ.allInputTests`. -/
@[simp] theorem allInputTests_send {n : ℕ} (φ : ActiveFrame D n) (ctx : D.Context n) :
    (ActiveFrame.send φ ctx).allInputTests = φ.allInputTests := by
  rfl

/-- `allInputTests` of `recv φ tests` combines lifted prefix tests with substituted new tests. -/
theorem allInputTests_recv {n : ℕ} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1)) :
    let sctx : Fin (n + 1) → D.Context (φ.numInputs + 1) :=
      (ActiveFrame.recv φ tests).stepContext
    (ActiveFrame.recv φ tests).allInputTests =
      (φ.allInputTests.map (fun p => (p.1.relabel Fin.castSucc, p.2.relabel Fin.castSucc))) ++
        (tests.map (fun p => (p.1.subst sctx, p.2.subst sctx))) := by
  rfl

/-- `stepContext` of `recv φ tests` does not depend on `tests`. -/
theorem stepContext_recv_indep {n : ℕ} (φ : ActiveFrame D n)
    (tests₁ tests₂ : D.TestSystem (n + 1)) :
    (ActiveFrame.recv φ tests₁).stepContext = (ActiveFrame.recv φ tests₂).stepContext := by
  rfl

/-- `inputStepIdx` of `recv φ tests` does not depend on `tests`. -/
theorem inputStepIdx_recv_indep {n : ℕ} (φ : ActiveFrame D n)
    (tests₁ tests₂ : D.TestSystem (n + 1)) :
    (ActiveFrame.recv φ tests₁).inputStepIdx = (ActiveFrame.recv φ tests₂).inputStepIdx := by
  rfl

/-- Predicate asserting that every send context and every receive test system in `φ` mentions
only input (`?`) variables at earlier/current steps (`main.tex:535-540`). -/
def IsInputBased : ∀ {n : ℕ}, ActiveFrame D n → Prop
  | _, .nil => True
  | _, .send φ ctx =>
      φ.IsInputBased ∧ ∀ i ∈ ctx.varFinset, φ.polarityAt i = Polarity.recv
  | _, .recv φ tests =>
      φ.IsInputBased ∧
        ∀ eq ∈ tests,
          (∀ i ∈ eq.1.varFinset, (ActiveFrame.recv φ tests).polarityAt i = Polarity.recv) ∧
          (∀ i ∈ eq.2.varFinset, (ActiveFrame.recv φ tests).polarityAt i = Polarity.recv)

/-- Converts any active frame `φ` into an equivalent input-based active frame
(`main.tex:535-540`). -/
def toInputBased : ∀ {n : ℕ}, ActiveFrame D n → ActiveFrame D n
  | _, .nil => .nil
  | _, .send φ ctx =>
      .send φ.toInputBased ((ctx.subst φ.stepContext).relabel φ.inputStepIdx)
  | _, .recv φ tests =>
      let φ' := ActiveFrame.recv φ tests
      .recv φ.toInputBased (tests.map (fun p =>
        ((p.1.subst φ'.stepContext).relabel φ'.inputStepIdx,
         (p.2.subst φ'.stepContext).relabel φ'.inputStepIdx)))

/-- `toInputBased` preserves `numInputs`. -/
@[simp] theorem toInputBased_numInputs {n : ℕ} (φ : ActiveFrame D n) :
    φ.toInputBased.numInputs = φ.numInputs := by
  induction φ with
  | nil => rfl
  | send φ _ ih => exact ih
  | recv φ _ ih => simp only [toInputBased, numInputs, ih]

/-- `toInputBased` preserves `polarityAt`. -/
@[simp] theorem toInputBased_polarityAt {n : ℕ} (φ : ActiveFrame D n) :
    φ.toInputBased.polarityAt = φ.polarityAt := by
  induction φ with
  | nil => rfl
  | send φ _ ih => simp only [toInputBased, polarityAt, ih]
  | recv φ _ ih => simp only [toInputBased, polarityAt, ih]

/-- Helper: variables occurring in `t.relabel g` are images under `g`. -/
private theorem mem_varFinset_relabel {L : FirstOrder.Language.{u, 0}} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (g : α → β) (t : L.Term α) (b : β) :
    b ∈ (t.relabel g).varFinset ↔ ∃ a ∈ t.varFinset, g a = b := by
  induction t with
  | var a =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_singleton, exists_eq_left]
    exact eq_comm
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨a, ha, rfl⟩ := (ih i).mp hi
      exact ⟨a, ⟨i, ha⟩, rfl⟩
    · rintro ⟨a, ⟨i, ha⟩, rfl⟩
      exact ⟨i, (ih i).mpr ⟨a, ha, rfl⟩⟩

/-- `toInputBased φ` is always input-based (`main.tex:535-540`). -/
theorem isInputBased_toInputBased {n : ℕ} (φ : ActiveFrame D n) :
    φ.toInputBased.IsInputBased := by
  induction φ with
  | nil => trivial
  | send φ ctx ih =>
    refine ⟨ih, fun i hi => ?_⟩
    rw [mem_varFinset_relabel] at hi
    obtain ⟨j, _, rfl⟩ := hi
    rw [toInputBased_polarityAt]
    exact φ.polarityAt_inputStepIdx j
  | recv φ tests ih =>
    refine ⟨ih, fun eq heq => ?_⟩
    simp only [List.mem_map] at heq
    obtain ⟨p, _, rfl⟩ := heq
    have hp : (ActiveFrame.recv φ.toInputBased
        (tests.map fun p =>
          ((p.1.subst (ActiveFrame.recv φ tests).stepContext).relabel
              (ActiveFrame.recv φ tests).inputStepIdx,
           (p.2.subst (ActiveFrame.recv φ tests).stepContext).relabel
              (ActiveFrame.recv φ tests).inputStepIdx))).polarityAt =
        (ActiveFrame.recv φ tests).polarityAt := by
      simp only [polarityAt, toInputBased_polarityAt]
    constructor
    · intro i hi
      rw [mem_varFinset_relabel] at hi
      obtain ⟨j, _, rfl⟩ := hi
      rw [hp]
      exact (ActiveFrame.recv φ tests).polarityAt_inputStepIdx j
    · intro i hi
      rw [mem_varFinset_relabel] at hi
      obtain ⟨j, _, rfl⟩ := hi
      rw [hp]
      exact (ActiveFrame.recv φ tests).polarityAt_inputStepIdx j

/-- `toInputBased` preserves `stepContext` (up to `toInputBased_numInputs`). -/
theorem toInputBased_stepContext {n : ℕ} (φ : ActiveFrame D n) (i : Fin n) :
    (φ.toInputBased.stepContext i).relabel (Fin.cast φ.toInputBased_numInputs) =
      φ.stepContext i := by
  induction φ with
  | nil => exact Fin.elim0 i
  | send φ ctx ih =>
    refine Fin.lastCases ?_ ?_ i
    · change (finSnoc φ.toInputBased.stepContext
        (((ctx.subst φ.stepContext).relabel φ.inputStepIdx).subst φ.toInputBased.stepContext)
        (Fin.last _)).relabel (Fin.cast φ.toInputBased_numInputs) =
        finSnoc φ.stepContext (ctx.subst φ.stepContext) (Fin.last _)
      rw [finSnoc_last, finSnoc_last, Term.subst_relabel, Term.relabel_subst]
      have hcomp : (fun j : Fin φ.numInputs =>
          (φ.toInputBased.stepContext (φ.inputStepIdx j)).relabel
            (Fin.cast φ.toInputBased_numInputs)) = Term.var := by
        funext j
        rw [ih, stepContext_inputStepIdx]
      change (ctx.subst φ.stepContext).subst (fun j : Fin φ.numInputs =>
          (φ.toInputBased.stepContext (φ.inputStepIdx j)).relabel
            (Fin.cast φ.toInputBased_numInputs)) = ctx.subst φ.stepContext
      rw [hcomp, Term.subst_var]
    · intro k
      change (finSnoc φ.toInputBased.stepContext
        (((ctx.subst φ.stepContext).relabel φ.inputStepIdx).subst φ.toInputBased.stepContext)
        k.castSucc).relabel (Fin.cast φ.toInputBased_numInputs) =
        finSnoc φ.stepContext (ctx.subst φ.stepContext) k.castSucc
      rw [finSnoc_castSucc, finSnoc_castSucc]
      exact ih k
  | recv φ tests ih =>
    have hEqNum : φ.toInputBased.numInputs + 1 = φ.numInputs + 1 :=
      congrArg (· + 1) φ.toInputBased_numInputs
    refine Fin.lastCases ?_ ?_ i
    · change (finSnoc (fun j => (φ.toInputBased.stepContext j).relabel Fin.castSucc)
        (Term.var (Fin.last φ.toInputBased.numInputs)) (Fin.last _)).relabel (Fin.cast hEqNum) =
        finSnoc (fun j => (φ.stepContext j).relabel Fin.castSucc)
          (Term.var (Fin.last φ.numInputs)) (Fin.last _)
      rw [finSnoc_last, finSnoc_last]
      simp only [Term.relabel]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_last, toInputBased_numInputs]
    · intro k
      change (finSnoc (fun j => (φ.toInputBased.stepContext j).relabel Fin.castSucc)
        (Term.var (Fin.last φ.toInputBased.numInputs)) k.castSucc).relabel (Fin.cast hEqNum) =
        finSnoc (fun j => (φ.stepContext j).relabel Fin.castSucc)
          (Term.var (Fin.last φ.numInputs)) k.castSucc
      rw [finSnoc_castSucc, finSnoc_castSucc, Term.relabel_relabel]
      have hcast : Fin.cast hEqNum ∘ Fin.castSucc =
          Fin.castSucc ∘ Fin.cast φ.toInputBased_numInputs := by
        funext j
        rfl
      rw [hcast, ← Term.relabel_relabel, ih k]

/-- `toInputBased` preserves `allInputTests` (modulo `toInputBased_numInputs`). -/
theorem toInputBased_allInputTests {n : ℕ} (φ : ActiveFrame D n) :
    φ.toInputBased.allInputTests.map
        (fun p => (p.1.relabel (Fin.cast φ.toInputBased_numInputs),
                   p.2.relabel (Fin.cast φ.toInputBased_numInputs))) =
      φ.allInputTests := by
  induction φ with
  | nil => rfl
  | send φ _ ih => exact ih
  | recv φ tests ih =>
    have hEqNum : φ.toInputBased.numInputs + 1 = φ.numInputs + 1 :=
      congrArg (· + 1) φ.toInputBased_numInputs
    let sctx₁ : Fin (_ + 1) → D.Context (φ.toInputBased.numInputs + 1) :=
      finSnoc (fun i => (φ.toInputBased.stepContext i).relabel Fin.castSucc)
        (Term.var (Fin.last φ.toInputBased.numInputs))
    let sctx₂ : Fin (_ + 1) → D.Context (φ.numInputs + 1) :=
      finSnoc (fun i => (φ.stepContext i).relabel Fin.castSucc)
        (Term.var (Fin.last φ.numInputs))
    change ((φ.toInputBased.allInputTests.map
        (fun p => (p.1.relabel Fin.castSucc, p.2.relabel Fin.castSucc))) ++
      ((tests.map (fun p =>
        ((p.1.subst (ActiveFrame.recv φ tests).stepContext).relabel
            (ActiveFrame.recv φ tests).inputStepIdx,
         (p.2.subst (ActiveFrame.recv φ tests).stepContext).relabel
            (ActiveFrame.recv φ tests).inputStepIdx))).map
        (fun p => (p.1.subst sctx₁, p.2.subst sctx₁)))).map
        (fun p => (p.1.relabel (Fin.cast hEqNum), p.2.relabel (Fin.cast hEqNum))) =
      (φ.allInputTests.map (fun p => (p.1.relabel Fin.castSucc, p.2.relabel Fin.castSucc))) ++
        (tests.map (fun p => (p.1.subst sctx₂, p.2.subst sctx₂)))
    rw [List.map_append]
    congr 1
    · rw [← ih, List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, Term.relabel_relabel]
      have hcast : Fin.cast hEqNum ∘ Fin.castSucc =
          Fin.castSucc ∘ Fin.cast φ.toInputBased_numInputs := by
        funext j
        rfl
      rw [hcast]
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _
      have hcomp : ∀ j : Fin (φ.numInputs + 1),
          (sctx₁ ((ActiveFrame.recv φ tests).inputStepIdx j)).relabel (Fin.cast hEqNum) =
            Term.var j := by
        intro j
        have h1 := (ActiveFrame.recv φ tests).toInputBased_stepContext
          ((ActiveFrame.recv φ tests).inputStepIdx j)
        have h2 := (ActiveFrame.recv φ tests).stepContext_inputStepIdx j
        exact h1.trans h2
      have hsub : ∀ c : D.Context _,
          (((c.subst (ActiveFrame.recv φ tests).stepContext).relabel
            (ActiveFrame.recv φ tests).inputStepIdx).subst sctx₁).relabel (Fin.cast hEqNum) =
            c.subst sctx₂ := by
        intro c
        rw [Term.subst_relabel, Term.relabel_subst]
        have hfun : (fun j : Fin (φ.numInputs + 1) =>
            (sctx₁ ((ActiveFrame.recv φ tests).inputStepIdx j)).relabel (Fin.cast hEqNum)) =
            Term.var :=
          funext hcomp
        change (c.subst sctx₂).subst
          (fun j : Fin (φ.numInputs + 1) =>
            (sctx₁ ((ActiveFrame.recv φ tests).inputStepIdx j)).relabel (Fin.cast hEqNum)) =
          c.subst sctx₂
        rw [hfun, Term.subst_var]
      exact Prod.ext (hsub p.1) (hsub p.2)

/-- Raw evaluation of an active frame `φ` on a tuple `ms` of `φ.numInputs` input messages,
producing the trace of length `n` defined in Definition 4 (`def:evaluation`). -/
def evalRaw {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (ms : Fin φ.numInputs → D.lang.Term α) : Trace (D.lang.Term α) :=
  List.ofFn (fun i : Fin n => ⟨φ.polarityAt i, D.evalContext (φ.stepContext i) ms⟩)

/-- Length of `evalRaw φ ms` is `n`. -/
@[simp] theorem evalRaw_length {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (ms : Fin φ.numInputs → D.lang.Term α) :
    (φ.evalRaw ms).length = n := by
  simp only [evalRaw, List.length_ofFn]

/-- Polarities of `evalRaw φ ms` match `φ.polarities`. -/
theorem evalRaw_polarities {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (ms : Fin φ.numInputs → D.lang.Term α) :
    (φ.evalRaw ms).map LabeledMsg.polarity = φ.polarities := by
  simp only [evalRaw, polarities, List.map_ofFn]
  rfl

/-- `evalRaw` on `nil` is `[]`. -/
@[simp] theorem evalRaw_nil {α : Type w} (ms : Fin 0 → D.lang.Term α) :
    (ActiveFrame.nil (D := D)).evalRaw ms = [] := by
  rfl

/-- `evalRaw` on `send φ ctx` appends the evaluated send message to `evalRaw φ ms`. -/
theorem evalRaw_send {n : ℕ} {α : Type w} (φ : ActiveFrame D n) (ctx : D.Context n)
    (ms : Fin φ.numInputs → D.lang.Term α) :
    (ActiveFrame.send φ ctx).evalRaw ms =
      φ.evalRaw ms ++
        [LabeledMsg.mk Polarity.send (D.evalContext (ctx.subst φ.stepContext) ms)] := by
  dsimp only [evalRaw, polarityAt, stepContext, numInputs]
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1
    funext i
    rw [finSnoc_castSucc, finSnoc_castSucc]
  · rw [finSnoc_last, finSnoc_last]

/-- `evalRaw` on `recv φ tests` appends the new received message to `evalRaw φ (ms ∘ castSucc)`. -/
theorem evalRaw_recv {n : ℕ} {α : Type w} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1))
    (ms : Fin (φ.numInputs + 1) → D.lang.Term α) :
    (ActiveFrame.recv φ tests).evalRaw ms =
      φ.evalRaw (ms ∘ Fin.castSucc) ++
        [LabeledMsg.mk Polarity.recv (ms (Fin.last φ.numInputs))] := by
  dsimp only [evalRaw, polarityAt, stepContext, numInputs]
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1
    funext i
    rw [finSnoc_castSucc, finSnoc_castSucc, D.evalContext_relabel]
  · rw [finSnoc_last, finSnoc_last, D.evalContext_var]

/-- `evalRaw` on `nil` with unreduced `Fin nil.numInputs` domain (for `simp` unfolding). -/
theorem evalRaw_nil_eq {α : Type w}
    (ms : Fin (ActiveFrame.nil (D := D)).numInputs → D.lang.Term α) :
    (ActiveFrame.nil (D := D)).evalRaw ms = [] := by
  rfl

/-- `evalRaw` on `send φ ctx` with unreduced `Fin (send φ ctx).numInputs` domain. -/
theorem evalRaw_send_eq {n : ℕ} {α : Type w} (φ : ActiveFrame D n) (ctx : D.Context n)
    (ms : Fin (ActiveFrame.send φ ctx).numInputs → D.lang.Term α) :
    (ActiveFrame.send φ ctx).evalRaw ms =
      φ.evalRaw (fun j : Fin φ.numInputs => ms (Fin.cast (numInputs_send φ ctx).symm j)) ++
        [LabeledMsg.mk Polarity.send
          (D.evalContext (ctx.subst φ.stepContext)
            (fun j : Fin φ.numInputs => ms (Fin.cast (numInputs_send φ ctx).symm j)))] :=
  evalRaw_send φ ctx ms

/-- `evalRaw` on `recv φ tests` with unreduced `Fin (recv φ tests).numInputs` domain. -/
theorem evalRaw_recv_eq {n : ℕ} {α : Type w} (φ : ActiveFrame D n) (tests : D.TestSystem (n + 1))
    (ms : Fin (ActiveFrame.recv φ tests).numInputs → D.lang.Term α) :
    (ActiveFrame.recv φ tests).evalRaw ms =
      φ.evalRaw
        (fun j : Fin φ.numInputs => ms (Fin.cast (numInputs_recv φ tests).symm j.castSucc)) ++
        [LabeledMsg.mk Polarity.recv
          (ms (Fin.cast (numInputs_recv φ tests).symm (Fin.last φ.numInputs)))] :=
  evalRaw_recv φ tests ms

/-- Extracting `input` from `evalRaw φ ms` recovers `Trace.ofSent (List.ofFn ms)`. -/
theorem evalRaw_input {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (ms : Fin φ.numInputs → D.lang.Term α) :
    Trace.input (φ.evalRaw ms) = Trace.ofSent (List.ofFn ms) := by
  induction φ with
  | nil => rfl
  | send φ ctx ih =>
    dsimp only [numInputs] at ms ⊢
    rw [evalRaw_send, Trace.input_concat_send, ih]
  | recv φ tests ih =>
    dsimp only [numInputs] at ms ⊢
    rw [evalRaw_recv, Trace.input_concat_recv, ih, List.ofFn_succ', List.concat_eq_append]
    simp only [Trace.ofSent, List.map_append, List.map_singleton]
    rfl

/-- Evaluating any `D`-context `c` on `evalRaw φ ms` equals evaluating `c.subst φ.stepContext`
directly on the input messages `ms`. -/
theorem evalContext_evalRaw {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (ms : Fin φ.numInputs → D.lang.Term α) (c : D.Context n) :
    Trace.evalContext D (φ.evalRaw ms) (c.relabel (Fin.cast (φ.evalRaw_length ms).symm)) =
      D.evalContext (c.subst φ.stepContext) ms := by
  simp only [Trace.evalContext, D.evalContext_relabel, D.evalContext_subst]
  congr 1
  funext i
  simp only [Function.comp_apply, evalRaw, List.get_eq_getElem, List.getElem_ofFn]
  rfl

/-- `evalRaw` respects `D.EqRel`-equivalence of the input tuple `ms`. -/
theorem evalRaw_equiv_congr {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    {ms₁ ms₂ : Fin φ.numInputs → D.lang.Term α}
    (h : ∀ j, D.EqRel (ms₁ j) (ms₂ j)) :
    Trace.Equiv D (φ.evalRaw ms₁) (φ.evalRaw ms₂) := by
  rw [Trace.Equiv, List.forall₂_iff_get]
  refine ⟨by simp only [evalRaw_length], fun i hi₁ hi₂ => ?_⟩
  simp only [evalRaw, List.get_eq_getElem, List.getElem_ofFn]
  exact ⟨trivial, D.eqRel_evalContext_congr
    (φ.stepContext ⟨i, by simpa only [evalRaw_length] using hi₁⟩) h⟩

/-- An active frame `φ` accepts a positive trace `Λ` (Definition 4, `def:evaluation`) iff `Λ`
is positive, has length `φ.numInputs`, and satisfies all tests in `φ`. -/
structure Accepts {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) : Prop where
  /-- The input trace `Λ` is positive. -/
  isPositive : Trace.IsPositive Λ
  /-- `Λ` has one message for each receive step of `φ`. -/
  length_eq : Λ.length = φ.numInputs
  /-- `Λ` satisfies every test equation of `φ`. -/
  satisfiesTests :
    D.SatisfiesTestSystem φ.allInputTests (fun j => (Λ.get (j.cast length_eq.symm)).msg)

/-- The evaluation `φ · Λ` of an active frame `φ` on an accepted positive trace `Λ`
(Definition 4, `def:evaluation`). -/
def eval {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) : Trace (D.lang.Term α) :=
  φ.evalRaw (fun j => (Λ.get (j.cast h.length_eq.symm)).msg)

/-- `eval` agrees with `evalRaw` on the input tuple extracted from `Λ`. -/
theorem eval_eq_evalRaw {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) :
    φ.eval Λ h = φ.evalRaw (fun j => (Λ.get (j.cast h.length_eq.symm)).msg) := by
  rfl

/-- Length of `φ.eval Λ h` is `n`. -/
@[simp] theorem eval_length {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) :
    (φ.eval Λ h).length = n :=
  φ.evalRaw_length _

/-- Polarities of `φ.eval Λ h` match `φ.polarities`. -/
theorem eval_polarities {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) :
    (φ.eval Λ h).map LabeledMsg.polarity = φ.polarities :=
  φ.evalRaw_polarities _

/-- Entry `i` of `φ.eval Λ h` equals `⟨φ.polarityAt i, D.evalContext (φ.stepContext i) _⟩`. -/
theorem eval_getElem {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) (i : ℕ) (hi : i < (φ.eval Λ h).length) :
    (φ.eval Λ h)[i] =
      ⟨φ.polarityAt ⟨i, by simpa only [eval_length] using hi⟩,
       D.evalContext (φ.stepContext ⟨i, by simpa only [eval_length] using hi⟩)
         (fun j => (Λ.get (j.cast h.length_eq.symm)).msg)⟩ := by
  simp only [eval, evalRaw, List.getElem_ofFn]

/-- The input subsequence of `φ.eval Λ h` is `Λ` itself. -/
theorem eval_input {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) :
    Trace.input (φ.eval Λ h) = Λ := by
  rw [eval, evalRaw_input]
  have hms : List.ofFn (fun j : Fin φ.numInputs => (Λ.get (j.cast h.length_eq.symm)).msg) =
      Λ.map LabeledMsg.msg := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, h.length_eq]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast, List.getElem_map]
  rw [hms]
  exact (Trace.eq_ofSent_of_isPositive h.isPositive).symm

/-- `φ.eval Λ h` does not depend on the proof `h` (proof irrelevance). -/
theorem eval_proof_irrel {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h₁ h₂ : φ.Accepts Λ) :
    φ.eval Λ h₁ = φ.eval Λ h₂ :=
  rfl

/-- Evaluating a `D`-context on `φ.eval Λ h` equals evaluating `c.subst φ.stepContext` on `Λ`. -/
theorem evalContext_eval {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) (c : D.Context n) :
    Trace.evalContext D (φ.eval Λ h) (c.relabel (Fin.cast (φ.eval_length Λ h).symm)) =
      Trace.evalContext D Λ ((c.subst φ.stepContext).relabel (Fin.cast h.length_eq.symm)) := by
  dsimp only [eval]
  rw [evalContext_evalRaw, Trace.evalContext, D.evalContext_relabel]
  rfl

/-- `toInputBased φ` accepts the exact same positive traces as `φ` (`main.tex:535-540`). -/
theorem toInputBased_accepts_iff {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) :
    φ.toInputBased.Accepts Λ ↔ φ.Accepts Λ := by
  constructor
  · rintro ⟨hpos, hlen, hS⟩
    have hlen' : Λ.length = φ.numInputs := hlen.trans φ.toInputBased_numInputs
    refine ⟨hpos, hlen', (D.satisfiesTestSystem_iff _ _).mpr fun eq heq => ?_⟩
    rw [← φ.toInputBased_allInputTests, List.mem_map] at heq
    obtain ⟨p, hp, rfl⟩ := heq
    have hpS := (D.satisfiesTestSystem_iff _ _).mp hS p hp
    rw [D.evalContext_relabel, D.evalContext_relabel]
    exact hpS
  · rintro ⟨hpos, hlen, hS⟩
    have hlen' : Λ.length = φ.toInputBased.numInputs := hlen.trans φ.toInputBased_numInputs.symm
    refine ⟨hpos, hlen', (D.satisfiesTestSystem_iff _ _).mpr fun eq heq => ?_⟩
    have hmem : (eq.1.relabel (Fin.cast φ.toInputBased_numInputs),
        eq.2.relabel (Fin.cast φ.toInputBased_numInputs)) ∈ φ.allInputTests := by
      rw [← φ.toInputBased_allInputTests]
      exact List.mem_map_of_mem heq
    have hpS := (D.satisfiesTestSystem_iff _ _).mp hS _ hmem
    rw [D.evalContext_relabel, D.evalContext_relabel] at hpS
    exact hpS

/-- `toInputBased φ` produces the exact same trace as `φ` on every accepted input
(`main.tex:535-540`). -/
theorem toInputBased_eval {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) (h : φ.Accepts Λ) :
    φ.toInputBased.eval Λ ((φ.toInputBased_accepts_iff Λ).mpr h) = φ.eval Λ h := by
  simp only [eval, evalRaw, toInputBased_polarityAt]
  congr 1
  funext i
  congr 1
  rw [← φ.toInputBased_stepContext i, D.evalContext_relabel]
  rfl

/-- Acceptance respects `Trace.Equiv`. -/
theorem Accepts.congr {n : ℕ} {α : Type w} {φ : ActiveFrame D n}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (hEq : Trace.Equiv D Λ₁ Λ₂) :
    φ.Accepts Λ₁ ↔ φ.Accepts Λ₂ := by
  have hpos_iff : Trace.IsPositive Λ₁ ↔ Trace.IsPositive Λ₂ := by
    have hp := hEq.polarities_eq
    constructor <;> intro h e he
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi₁ : i < Λ₁.length := hEq.length_eq ▸ hi
      have hget : (Λ₁.map LabeledMsg.polarity)[i]'(by simpa using hi₁) =
          (Λ₂.map LabeledMsg.polarity)[i]'(by simpa using hi) := by
        simp only [hp]
      simp only [List.getElem_map] at hget
      rw [← hget]
      exact h _ (List.getElem_mem hi₁)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi₂ : i < Λ₂.length := hEq.length_eq ▸ hi
      have hget : (Λ₁.map LabeledMsg.polarity)[i]'(by simpa using hi) =
          (Λ₂.map LabeledMsg.polarity)[i]'(by simpa using hi₂) := by
        simp only [hp]
      simp only [List.getElem_map] at hget
      rw [hget]
      exact h _ (List.getElem_mem hi₂)
  constructor
  · rintro ⟨hpos, hlen, hS⟩
    refine ⟨hpos_iff.mp hpos, hEq.length_eq.symm.trans hlen, ?_⟩
    exact (D.satisfiesTestSystem_congr φ.allInputTests (fun j => by
      have hm := hEq.msg_get (j.cast hlen.symm)
      simpa only [fin_cast_cast] using hm)).mp hS
  · rintro ⟨hpos, hlen, hS⟩
    refine ⟨hpos_iff.mpr hpos, hEq.length_eq.trans hlen, ?_⟩
    exact (D.satisfiesTestSystem_congr φ.allInputTests (fun j => by
      have hm := hEq.msg_get (j.cast (hEq.length_eq.trans hlen).symm)
      simpa only [fin_cast_cast] using hm)).mpr hS

/-! ### Implementations and executable traces (Definition 5, `def:implementation`) -/

/-- An active frame `φ` is an implementation of a trace `Λ` (Definition 5, `def:implementation`)
if `φ` accepts `input(Λ)` and `φ · input(Λ) =_{E} Λ`. -/
def IsImplementation {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) : Prop :=
  ∃ hAcc : φ.Accepts (Trace.input Λ), Trace.Equiv D (φ.eval (Trace.input Λ) hAcc) Λ

/-- Semantic characterization of `IsImplementation`. -/
theorem isImplementation_iff {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (Λ : Trace (D.lang.Term α)) :
    φ.IsImplementation Λ ↔
      ∃ hAcc : φ.Accepts (Trace.input Λ), Trace.Equiv D (φ.eval (Trace.input Λ) hAcc) Λ :=
  Iff.rfl

/-- A trace `t` is an execution of an active frame `φ` (`main.tex:630-632`) whenever `φ` is an
implementation of `t`. -/
abbrev IsExecution {n : ℕ} {α : Type w} (φ : ActiveFrame D n)
    (t : Trace (D.lang.Term α)) : Prop :=
  φ.IsImplementation t

/-- If `φ` implements `Λ`, then `n = Λ.length`. -/
theorem IsImplementation.length_eq {n : ℕ} {α : Type w} {φ : ActiveFrame D n}
    {Λ : Trace (D.lang.Term α)} (h : φ.IsImplementation Λ) : n = Λ.length := by
  obtain ⟨hAcc, hEq⟩ := h
  rw [← φ.eval_length (Trace.input Λ) hAcc]
  exact hEq.length_eq

/-- If `φ` implements `Λ`, then `φ.numInputs = (Trace.input Λ).length`. -/
theorem IsImplementation.numInputs_eq {n : ℕ} {α : Type w} {φ : ActiveFrame D n}
    {Λ : Trace (D.lang.Term α)} (h : φ.IsImplementation Λ) :
    φ.numInputs = (Trace.input Λ).length :=
  h.1.length_eq.symm

/-- If `φ` implements `Λ`, then `φ` has the exact same polarity sequence as `Λ`. -/
theorem IsImplementation.polarities_eq {n : ℕ} {α : Type w} {φ : ActiveFrame D n}
    {Λ : Trace (D.lang.Term α)} (h : φ.IsImplementation Λ) :
    φ.polarities = Λ.map LabeledMsg.polarity := by
  obtain ⟨hAcc, hEq⟩ := h
  rw [← φ.eval_polarities (Trace.input Λ) hAcc]
  exact hEq.polarities_eq

/-- Prefix restriction: if `send φ ctx` implements `Λ ++ [!t]`, then `φ` implements `Λ` and
`ctx.subst φ.stepContext` evaluates on `input(Λ)` to a term `=_{E} t`. -/
theorem IsImplementation.of_send_concat {n : ℕ} {α : Type w}
    {φ : ActiveFrame D n} {ctx : D.Context n}
    {Λ : Trace (D.lang.Term α)} {t : D.lang.Term α}
    (h : (ActiveFrame.send φ ctx).IsImplementation (Λ ++ [LabeledMsg.mk Polarity.send t])) :
    φ.IsImplementation Λ ∧
      ∃ hlen : (Trace.input Λ).length = φ.numInputs,
        D.EqRel (Trace.evalContext D (Trace.input Λ)
          ((ctx.subst φ.stepContext).relabel (Fin.cast hlen.symm))) t := by
  obtain ⟨hAcc, hEq⟩ := h
  have hlen : (Trace.input (Λ ++ [LabeledMsg.mk Polarity.send t])).length = φ.numInputs :=
    hAcc.length_eq
  have hS : D.SatisfiesTestSystem φ.allInputTests
      (fun j : Fin φ.numInputs =>
        ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.send t])).get (j.cast hlen.symm)).msg) :=
    hAcc.satisfiesTests
  have hlen' : (Trace.input Λ).length = φ.numInputs := by
    have h1 := hlen
    rwa [Trace.input_concat_send] at h1
  have hfun : (fun j : Fin φ.numInputs =>
      ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.send t])).get (j.cast hlen.symm)).msg) =
      fun j : Fin φ.numInputs => ((Trace.input Λ).get (j.cast hlen'.symm)).msg := by
    funext j
    simp only [List.get_eq_getElem, Trace.input_concat_send, Fin.val_cast]
  have hAccPre : φ.Accepts (Trace.input Λ) := by
    refine ⟨Trace.isPositive_input Λ, hlen', (D.satisfiesTestSystem_iff _ _).mpr fun eq heq => ?_⟩
    have hsat := (D.satisfiesTestSystem_iff _ _).mp hS eq heq
    rwa [hfun] at hsat
  have hEq' : Trace.Equiv D
      (φ.evalRaw (fun j => ((Trace.input Λ).get (j.cast hlen'.symm)).msg) ++
        [LabeledMsg.mk Polarity.send (D.evalContext (ctx.subst φ.stepContext)
          (fun j => ((Trace.input Λ).get (j.cast hlen'.symm)).msg))])
      (Λ ++ [LabeledMsg.mk Polarity.send t]) := by
    have hraw : (ActiveFrame.send φ ctx).eval (Trace.input (Λ ++ [LabeledMsg.mk Polarity.send t]))
        hAcc = (ActiveFrame.send φ ctx).evalRaw
          (fun j : Fin φ.numInputs =>
            ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.send t])).get (j.cast hlen.symm)).msg) :=
      rfl
    rw [hraw, evalRaw_send, hfun] at hEq
    exact hEq
  have hlenPre : (φ.evalRaw (fun j => ((Trace.input Λ).get (j.cast hlen'.symm)).msg)).length =
      Λ.length := by
    have hl := hEq'.length_eq
    simp only [List.length_append, List.length_singleton] at hl
    omega
  obtain ⟨hEqPre, hEqLast⟩ := forall₂_append_split hEq' hlenPre
  refine ⟨⟨hAccPre, hEqPre⟩, hlen', ?_⟩
  cases hEqLast with
  | cons hab _ =>
    rw [Trace.evalContext, D.evalContext_relabel]
    exact hab.2

/-- Prefix restriction: if `recv φ tests` implements `Λ ++ [?t]`, then `φ` implements `Λ`. -/
theorem IsImplementation.of_recv_concat {n : ℕ} {α : Type w}
    {φ : ActiveFrame D n} {tests : D.TestSystem (n + 1)}
    {Λ : Trace (D.lang.Term α)} {t : D.lang.Term α}
    (h : (ActiveFrame.recv φ tests).IsImplementation (Λ ++ [LabeledMsg.mk Polarity.recv t])) :
    φ.IsImplementation Λ := by
  obtain ⟨hAcc, hEq⟩ := h
  have hlen : (Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).length = φ.numInputs + 1 :=
    hAcc.length_eq
  have hS : D.SatisfiesTestSystem (ActiveFrame.recv φ tests).allInputTests
      (fun j : Fin (φ.numInputs + 1) =>
        ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).get (j.cast hlen.symm)).msg) :=
    hAcc.satisfiesTests
  have hlen' : (Trace.input Λ).length = φ.numInputs := by
    have h1 := hlen
    rw [Trace.input_concat_recv, List.length_append, List.length_singleton] at h1
    exact Nat.add_right_cancel h1
  have hget_prefix : ∀ j : Fin φ.numInputs,
      ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).get (j.castSucc.cast hlen.symm)).msg =
        ((Trace.input Λ).get (j.cast hlen'.symm)).msg := by
    intro j
    have hj : j.val < (Trace.input Λ).length := hlen'.symm ▸ j.isLt
    simp only [Trace.input_concat_recv, List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
    rw [List.getElem_append_left hj]
  have hfun : (fun j : Fin φ.numInputs =>
      ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).get
        ((j.castSucc).cast hlen.symm)).msg) =
      fun j : Fin φ.numInputs => ((Trace.input Λ).get (j.cast hlen'.symm)).msg :=
    funext hget_prefix
  have hAccPre : φ.Accepts (Trace.input Λ) := by
    refine ⟨Trace.isPositive_input Λ, hlen', (D.satisfiesTestSystem_iff _ _).mpr fun eq heq => ?_⟩
    have hmem : (eq.1.relabel Fin.castSucc, eq.2.relabel Fin.castSucc) ∈
        (ActiveFrame.recv φ tests).allInputTests :=
      List.mem_append_left _ (List.mem_map_of_mem heq)
    have hEqTest := (D.satisfiesTestSystem_iff _ _).mp hS _ hmem
    dsimp only [numInputs] at hEqTest
    rw [D.evalContext_relabel, D.evalContext_relabel] at hEqTest
    change D.EqRel
      (D.evalContext eq.1 (fun j : Fin φ.numInputs =>
        ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).get
          (j.castSucc.cast hlen.symm)).msg))
      (D.evalContext eq.2 (fun j : Fin φ.numInputs =>
        ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).get
          (j.castSucc.cast hlen.symm)).msg)) at hEqTest
    rwa [hfun] at hEqTest
  have hEq' : Trace.Equiv D
      (φ.evalRaw (fun j => ((Trace.input Λ).get (j.cast hlen'.symm)).msg) ++
        [LabeledMsg.mk Polarity.recv ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).get
          ((Fin.last φ.numInputs).cast hlen.symm)).msg])
      (Λ ++ [LabeledMsg.mk Polarity.recv t]) := by
    have hraw : (ActiveFrame.recv φ tests).eval (Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t]))
        hAcc = (ActiveFrame.recv φ tests).evalRaw
          (fun j : Fin (φ.numInputs + 1) =>
            ((Trace.input (Λ ++ [LabeledMsg.mk Polarity.recv t])).get (j.cast hlen.symm)).msg) :=
      rfl
    rw [hraw, evalRaw_recv] at hEq
    simpa only [Function.comp_def, hfun] using hEq
  have hlenPre : (φ.evalRaw (fun j => ((Trace.input Λ).get (j.cast hlen'.symm)).msg)).length =
      Λ.length := by
    have hl := hEq'.length_eq
    simp only [List.length_append, List.length_singleton] at hl
    omega
  exact ⟨hAccPre, (forall₂_append_split hEq' hlenPre).1⟩

end ActiveFrame

namespace DeductionSystem

/-- A trace `Λ` is `D`-executable (Definition 5, `main.tex:629-630`) if it admits a `D`-active
frame implementation. -/
def IsExecutable (D : DeductionSystem.{u}) {α : Type w} (Λ : Trace (D.lang.Term α)) : Prop :=
  ∃ (n : ℕ) (φ : ActiveFrame D n), φ.IsImplementation Λ

/-- Semantic characterization of `IsExecutable`. -/
theorem isExecutable_iff (D : DeductionSystem.{u}) {α : Type w} (Λ : Trace (D.lang.Term α)) :
    D.IsExecutable Λ ↔ ∃ (n : ℕ) (φ : ActiveFrame D n), φ.IsImplementation Λ :=
  Iff.rfl

end DeductionSystem

end Papers.arxiv_2109_02802
