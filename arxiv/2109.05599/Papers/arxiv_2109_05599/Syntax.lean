module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Leustean, Bogdan Macovei, "DELP:
   Dynamic Epistemic Logic for Security Protocols", arXiv:2109.05599,
   https://arxiv.org/abs/2109.05599. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

import Mathlib.Data.Set.Insert

/-!
# DELP Syntax and Message Deduction

This module formalizes the mathematical syntax of DELP (Dynamic Epistemic Logic for Security
Protocols) and its message deduction system from Section 3.1.1 (`main.tex:406-452`) of
`arXiv:2109.05599`.

## Main definitions

- `Papers.arxiv_2109_05599.DelpMessage`: grammar of protocol messages (`text`, `key`, `nonce`,
  `agent`, `pair`, `enc`, and `n`-ary function application `app`).
- `Papers.arxiv_2109_05599.MsgDerives`: message deduction system (`main.tex:429-438`).
- `Papers.arxiv_2109_05599.MsgEquiv`: mutual message derivability equivalence.
- `Papers.arxiv_2109_05599.MsgClosed` and `Papers.arxiv_2109_05599.msgClosure`: deduction
  closure of message knowledge sets.
- `Papers.arxiv_2109_05599.DelpProgram`: protocol programs built from `send_i`, `recv_i`,
  nondeterministic choice `∪`, sequential composition `;`, and Kleene iteration `*`.
- `Papers.arxiv_2109_05599.DelpFormula`: DELP formulas with atoms, negation, implication,
  epistemic knowledge `K_i`, dynamic box `[α]`, and message operator `@μ`.

## Main results

- `Papers.arxiv_2109_05599.MsgDerives.cut`: admissibility of cut for message deduction.
- `Papers.arxiv_2109_05599.msgEquiv_equivalence`: `MsgEquiv` is an equivalence relation.
- `Papers.arxiv_2109_05599.msgClosed_msgClosure`: `msgClosure` yields a deduction-closed set.
- `Papers.arxiv_2109_05599.not_msgDerives_text_of_ne`: distinct cleartexts are not derivable
  from one another, ensuring non-trivial deduction-closed knowledge sets.
-/

public section

namespace Papers.arxiv_2109_05599

universe u v w

/-- Grammar of DELP protocol messages (`main.tex:417-426`), parameterized by agents, cleartexts,
and an indexed family of function symbols `Func` with prescribed arities. -/
inductive DelpMessage (Agent : Type u) (Text : Type v)
    (Func : Type w) (arity : Func → ℕ) : Type (max u v w) where
  /-- Cleartext message `text(t)`. -/
  | text : Text → DelpMessage Agent Text Func arity
  /-- Shared communication key `key_k(i, j)`. -/
  | key : DelpMessage Agent Text Func arity → Agent → Agent →
      DelpMessage Agent Text Func arity
  /-- Freshness nonce `nonce(m)`. -/
  | nonce : DelpMessage Agent Text Func arity → DelpMessage Agent Text Func arity
  /-- Agent identity message `agent(i)`. -/
  | agent : Agent → DelpMessage Agent Text Func arity
  /-- Message concatenation / pairing `(m₁, m₂)`. -/
  | pair : DelpMessage Agent Text Func arity → DelpMessage Agent Text Func arity →
      DelpMessage Agent Text Func arity
  /-- Symmetric encryption `{m}_k`. -/
  | enc : DelpMessage Agent Text Func arity → DelpMessage Agent Text Func arity →
      DelpMessage Agent Text Func arity
  /-- Application of an `n`-ary function symbol `f(m₁, ..., m_n)`. -/
  | app : (f : Func) → (Fin (arity f) → DelpMessage Agent Text Func arity) →
      DelpMessage Agent Text Func arity

/-- Message deduction relation `Γ ⊢ m` from Section 3.1.1 (`main.tex:429-438`, with context
membership from Section 2.4, `main.tex:294`). -/
inductive MsgDerives {Agent : Type u} {Text : Type v} {Func : Type w}
    {arity : Func → ℕ} (Γ : Set (DelpMessage Agent Text Func arity)) :
    DelpMessage Agent Text Func arity → Prop where
  /-- Any message already in the knowledge set `Γ` is derivable. -/
  | mem {m} : m ∈ Γ → MsgDerives Γ m
  /-- Nonces can be generated freely (`main.tex:430`). -/
  | nonce (m) : MsgDerives Γ (.nonce m)
  /-- Symmetry of shared communication keys (`main.tex:431`). -/
  | keySymm {k i j} : MsgDerives Γ (.key k i j) → MsgDerives Γ (.key k j i)
  /-- Pairing of two derivable messages (`main.tex:432`). -/
  | pairIntro {m₁ m₂} : MsgDerives Γ m₁ → MsgDerives Γ m₂ → MsgDerives Γ (.pair m₁ m₂)
  /-- Encryption of a derivable message with a derivable key (`main.tex:435`). -/
  | encIntro {t k} : MsgDerives Γ t → MsgDerives Γ k → MsgDerives Γ (.enc t k)
  /-- Symmetric decryption with the matching key (`main.tex:436`). -/
  | encElim {t k} : MsgDerives Γ (.enc t k) → MsgDerives Γ k → MsgDerives Γ t
  /-- Function symbol application (`main.tex:437`). -/
  | appIntro (f : Func) {ts : Fin (arity f) → DelpMessage Agent Text Func arity} :
      (∀ j, MsgDerives Γ (ts j)) → MsgDerives Γ (.app f ts)

section MsgDerivesAPI

variable {Agent : Type u} {Text : Type v} {Func : Type w} {arity : Func → ℕ}

/-- Monotonicity of message deduction with respect to knowledge sets. -/
theorem MsgDerives.mono {Γ Δ : Set (DelpMessage Agent Text Func arity)}
    {m : DelpMessage Agent Text Func arity} (hsub : Γ ⊆ Δ) (h : MsgDerives Γ m) :
    MsgDerives Δ m := by
  induction h with
  | mem hm => exact .mem (hsub hm)
  | nonce m => exact .nonce m
  | keySymm _ ih => exact .keySymm ih
  | pairIntro _ _ ih₁ ih₂ => exact .pairIntro ih₁ ih₂
  | encIntro _ _ ih₁ ih₂ => exact .encIntro ih₁ ih₂
  | encElim _ _ ih₁ ih₂ => exact .encElim ih₁ ih₂
  | appIntro f _ ih => exact .appIntro f ih

/-- Admissibility of cut for message deduction. -/
theorem MsgDerives.cut {Γ Δ : Set (DelpMessage Agent Text Func arity)}
    {m : DelpMessage Agent Text Func arity}
    (hΓ : ∀ x ∈ Γ, MsgDerives Δ x) (h : MsgDerives Γ m) :
    MsgDerives Δ m := by
  induction h with
  | mem hm => exact hΓ _ hm
  | nonce m => exact .nonce m
  | keySymm _ ih => exact .keySymm ih
  | pairIntro _ _ ih₁ ih₂ => exact .pairIntro ih₁ ih₂
  | encIntro _ _ ih₁ ih₂ => exact .encIntro ih₁ ih₂
  | encElim _ _ ih₁ ih₂ => exact .encElim ih₁ ih₂
  | appIntro f _ ih => exact .appIntro f ih

/-- Mutual message derivability `m₁ ≡ m₂` used in Definition 3 (`main.tex:565`). -/
def MsgEquiv (m₁ m₂ : DelpMessage Agent Text Func arity) : Prop :=
  MsgDerives ({m₁} : Set _) m₂ ∧ MsgDerives ({m₂} : Set _) m₁

/-- Characterization of mutual message derivability. -/
theorem msgEquiv_iff {m₁ m₂ : DelpMessage Agent Text Func arity} :
    MsgEquiv m₁ m₂ ↔ MsgDerives ({m₁} : Set _) m₂ ∧ MsgDerives ({m₂} : Set _) m₁ :=
  Iff.rfl

/-- Mutual message derivability is reflexive. -/
theorem msgEquiv_refl (m : DelpMessage Agent Text Func arity) : MsgEquiv m m :=
  ⟨.mem rfl, .mem rfl⟩

/-- Mutual message derivability is symmetric. -/
theorem msgEquiv_symm {m₁ m₂ : DelpMessage Agent Text Func arity}
    (h : MsgEquiv m₁ m₂) : MsgEquiv m₂ m₁ :=
  ⟨h.2, h.1⟩

/-- Mutual message derivability is transitive. -/
theorem msgEquiv_trans {m₁ m₂ m₃ : DelpMessage Agent Text Func arity}
    (h₁₂ : MsgEquiv m₁ m₂) (h₂₃ : MsgEquiv m₂ m₃) : MsgEquiv m₁ m₃ := by
  refine ⟨?_, ?_⟩
  · exact h₂₃.1.cut (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact h₁₂.1)
  · exact h₁₂.2.cut (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact h₂₃.2)

/-- Mutual message derivability is an equivalence relation. -/
theorem msgEquiv_equivalence :
    Equivalence (MsgEquiv (Agent := Agent) (Text := Text) (Func := Func) (arity := arity)) :=
  ⟨msgEquiv_refl, fun h ↦ msgEquiv_symm h, fun h₁ h₂ ↦ msgEquiv_trans h₁ h₂⟩

/-- A message knowledge set is closed under the message deduction system. -/
def MsgClosed (S : Set (DelpMessage Agent Text Func arity)) : Prop :=
  ∀ m, MsgDerives S m → m ∈ S

/-- A message derivable from a deduction-closed set belongs to that set. -/
theorem MsgClosed.mem_of_derives {S : Set (DelpMessage Agent Text Func arity)}
    (hS : MsgClosed S) {m : DelpMessage Agent Text Func arity}
    (hm : MsgDerives S m) : m ∈ S :=
  hS m hm

/-- The deductive closure of a set of messages under `MsgDerives`. -/
def msgClosure (S : Set (DelpMessage Agent Text Func arity)) :
    Set (DelpMessage Agent Text Func arity) :=
  {m | MsgDerives S m}

/-- Membership in `msgClosure S` is equivalent to derivability from `S`. -/
theorem mem_msgClosure_iff {S : Set (DelpMessage Agent Text Func arity)}
    {m : DelpMessage Agent Text Func arity} :
    m ∈ msgClosure S ↔ MsgDerives S m :=
  Iff.rfl

/-- Every set of messages is contained in its deductive closure. -/
theorem subset_msgClosure (S : Set (DelpMessage Agent Text Func arity)) :
    S ⊆ msgClosure S :=
  fun _ hm ↦ .mem hm

/-- The deductive closure of any message set is closed under `MsgDerives`. -/
theorem msgClosed_msgClosure (S : Set (DelpMessage Agent Text Func arity)) :
    MsgClosed (msgClosure S) :=
  fun _ h ↦ h.cut (fun _ hx ↦ hx)

/-- Every deduction-closed set contains all nonces and is therefore nonempty whenever at least one
message exists. -/
theorem msgClosed_nonempty {S : Set (DelpMessage Agent Text Func arity)}
    (hS : MsgClosed S) (m : DelpMessage Agent Text Func arity) : S.Nonempty :=
  ⟨.nonce m, hS _ (.nonce m)⟩

private def avoidsText (t₁ : Text) : DelpMessage Agent Text Func arity → Prop
  | .text t => t ≠ t₁
  | .enc t _ => avoidsText t₁ t
  | .key _ _ _ | .nonce _ | .agent _ | .pair _ _ | .app _ _ => True

private theorem avoidsText_of_msgDerives {S : Set (DelpMessage Agent Text Func arity)}
    {t₁ : Text} (hS : ∀ m ∈ S, avoidsText t₁ m) {m : DelpMessage Agent Text Func arity}
    (hm : MsgDerives S m) : avoidsText t₁ m := by
  induction hm with
  | mem h => exact hS _ h
  | nonce _ => trivial
  | keySymm _ _ => trivial
  | pairIntro _ _ _ _ => trivial
  | encIntro _ _ iht _ => exact iht
  | encElim _ _ ihtk _ => exact ihtk
  | appIntro _ _ _ => trivial

/-- A cleartext `t₁` is not derivable from any set of distinct cleartexts `t₀ ≠ t₁`. -/
theorem not_msgDerives_text_of_ne {t₀ t₁ : Text} (hne : t₀ ≠ t₁) :
    ¬ MsgDerives ({.text t₀} : Set (DelpMessage Agent Text Func arity)) (.text t₁) := by
  intro h
  have hav : avoidsText t₁ (.text t₁ : DelpMessage Agent Text Func arity) := by
    refine avoidsText_of_msgDerives (fun m hm ↦ ?_) h
    rw [Set.mem_singleton_iff.mp hm]
    exact hne
  exact hav rfl

/-- A cleartext `t₁` is not derivable from the empty knowledge set. -/
theorem not_msgDerives_empty_text (t₁ : Text) :
    ¬ MsgDerives (∅ : Set (DelpMessage Agent Text Func arity)) (.text t₁) := by
  intro h
  have hav : avoidsText t₁ (.text t₁ : DelpMessage Agent Text Func arity) :=
    avoidsText_of_msgDerives (fun _ hm ↦ False.elim hm) h
  exact hav rfl

end MsgDerivesAPI

/-- Protocol programs in Section 3 (`main.tex:377-382`, `408-410`), generated from atomic
actions `send_i` and `recv_i` via union, sequential composition, and Kleene star. -/
inductive DelpProgram (Agent : Type u) : Type u where
  /-- Atomic action `send_i`: agent `i` sends a message. -/
  | send : Agent → DelpProgram Agent
  /-- Atomic action `recv_i`: agent `i` receives a message. -/
  | recv : Agent → DelpProgram Agent
  /-- Nondeterministic choice `α₁ ∪ α₂`. -/
  | union : DelpProgram Agent → DelpProgram Agent → DelpProgram Agent
  /-- Sequential composition `α₁ ; α₂`. -/
  | seq : DelpProgram Agent → DelpProgram Agent → DelpProgram Agent
  /-- Reflexive-transitive iteration `α*`. -/
  | star : DelpProgram Agent → DelpProgram Agent

/-- Predicate identifying star-free DELP programs (matching the axiom schemas of Section 3.1.3,
`main.tex:482-495`, and the Lean syntax of Section 4.1). -/
def DelpProgram.IsStarFree {Agent : Type u} : DelpProgram Agent → Prop
  | .send _ => True
  | .recv _ => True
  | .union α β => α.IsStarFree ∧ β.IsStarFree
  | .seq α β => α.IsStarFree ∧ β.IsStarFree
  | .star _ => False

/-- Atomic `send` programs are star-free. -/
@[simp]
theorem DelpProgram.isStarFree_send {Agent : Type u} (i : Agent) :
    (DelpProgram.send i).IsStarFree :=
  trivial

/-- Atomic `recv` programs are star-free. -/
@[simp]
theorem DelpProgram.isStarFree_recv {Agent : Type u} (i : Agent) :
    (DelpProgram.recv i).IsStarFree :=
  trivial

/-- A program union is star-free iff both branches are star-free. -/
theorem DelpProgram.isStarFree_union_iff {Agent : Type u} {α β : DelpProgram Agent} :
    (DelpProgram.union α β).IsStarFree ↔ α.IsStarFree ∧ β.IsStarFree :=
  Iff.rfl

/-- A sequential composition is star-free iff both factors are star-free. -/
theorem DelpProgram.isStarFree_seq_iff {Agent : Type u} {α β : DelpProgram Agent} :
    (DelpProgram.seq α β).IsStarFree ↔ α.IsStarFree ∧ β.IsStarFree :=
  Iff.rfl

/-- A Kleene star program is never star-free. -/
@[simp]
theorem DelpProgram.not_isStarFree_star {Agent : Type u} (α : DelpProgram Agent) :
    ¬ (DelpProgram.star α).IsStarFree :=
  id

/-- DELP formulas (`main.tex:442-449`): atomic formulas `p`, negation `¬φ`, implication `φ → ψ`,
epistemic modality `K_i φ`, dynamic modality `[α]φ`, and message formula `@μ`. -/
inductive DelpFormula (Atom : Type u) (Agent : Type v) (Msg : Type w) :
    Type (max u v w) where
  /-- Atomic proposition `p ∈ Φ₀`. -/
  | atom : Atom → DelpFormula Atom Agent Msg
  /-- Classical negation `¬φ`. -/
  | neg : DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg
  /-- Classical implication `φ → ψ`. -/
  | imp : DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg →
      DelpFormula Atom Agent Msg
  /-- Epistemic knowledge operator `K_i φ`. -/
  | know : Agent → DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg
  /-- Dynamic box modality `[α]φ`. -/
  | prog : DelpProgram Agent → DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg
  /-- Message assertion `@μ`. -/
  | mesg : Msg → DelpFormula Atom Agent Msg

namespace DelpFormula

variable {Atom : Type u} {Agent : Type v} {Msg : Type w}

/-- Derived conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
abbrev and (φ ψ : DelpFormula Atom Agent Msg) : DelpFormula Atom Agent Msg :=
  .neg (.imp φ (.neg ψ))

/-- Derived disjunction `φ ∨ ψ := ¬φ → ψ`. -/
abbrev or (φ ψ : DelpFormula Atom Agent Msg) : DelpFormula Atom Agent Msg :=
  .imp (.neg φ) ψ

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
abbrev iff (φ ψ : DelpFormula Atom Agent Msg) : DelpFormula Atom Agent Msg :=
  and (.imp φ ψ) (.imp ψ φ)

/-- Predicate identifying star-free DELP formulas. -/
def IsStarFree : DelpFormula Atom Agent Msg → Prop
  | .atom _ => True
  | .mesg _ => True
  | .neg φ => φ.IsStarFree
  | .imp φ ψ => φ.IsStarFree ∧ ψ.IsStarFree
  | .know _ φ => φ.IsStarFree
  | .prog α φ => α.IsStarFree ∧ φ.IsStarFree

/-- Predicate identifying the epistemic-propositional fragment (atoms, negation, implication,
and `K_i`, with no dynamic `[α]` or message `@μ` operators). -/
def IsEpistemicOnly : DelpFormula Atom Agent Msg → Prop
  | .atom _ => True
  | .neg φ => φ.IsEpistemicOnly
  | .imp φ ψ => φ.IsEpistemicOnly ∧ ψ.IsEpistemicOnly
  | .know _ φ => φ.IsEpistemicOnly
  | .prog _ _ => False
  | .mesg _ => False

/-- Finite conjunction of a list of DELP formulas, anchored at an arbitrary tautology `φ → φ`. -/
def conjList (base : DelpFormula Atom Agent Msg) :
    List (DelpFormula Atom Agent Msg) → DelpFormula Atom Agent Msg
  | [] => .imp base base
  | φ :: fs => and φ (conjList base fs)

/-- Empty `conjList` reduces to the tautology `base → base`. -/
@[simp]
theorem conjList_nil (base : DelpFormula Atom Agent Msg) :
    conjList base [] = .imp base base := by
  rfl

/-- Cons step of `conjList`. -/
@[simp]
theorem conjList_cons (base φ : DelpFormula Atom Agent Msg)
    (fs : List (DelpFormula Atom Agent Msg)) :
    conjList base (φ :: fs) = and φ (conjList base fs) := by
  rfl

/-- Atomic formulas are star-free. -/
@[simp]
theorem isStarFree_atom (p : Atom) :
    (DelpFormula.atom p : DelpFormula Atom Agent Msg).IsStarFree :=
  trivial

/-- Message formulas are star-free. -/
@[simp]
theorem isStarFree_mesg (m : Msg) :
    (DelpFormula.mesg m : DelpFormula Atom Agent Msg).IsStarFree :=
  trivial

/-- Negation preserves star-freeness. -/
@[simp]
theorem isStarFree_neg_iff (φ : DelpFormula Atom Agent Msg) :
    (DelpFormula.neg φ).IsStarFree ↔ φ.IsStarFree :=
  Iff.rfl

/-- Implication is star-free iff both components are star-free. -/
theorem isStarFree_imp_iff {φ ψ : DelpFormula Atom Agent Msg} :
    (DelpFormula.imp φ ψ).IsStarFree ↔ φ.IsStarFree ∧ ψ.IsStarFree :=
  Iff.rfl

/-- Epistemic modality preserves star-freeness. -/
@[simp]
theorem isStarFree_know_iff (i : Agent) (φ : DelpFormula Atom Agent Msg) :
    (DelpFormula.know i φ).IsStarFree ↔ φ.IsStarFree :=
  Iff.rfl

/-- Dynamic box modality is star-free iff both its program and body are star-free. -/
theorem isStarFree_prog_iff {α : DelpProgram Agent} {φ : DelpFormula Atom Agent Msg} :
    (DelpFormula.prog α φ).IsStarFree ↔ α.IsStarFree ∧ φ.IsStarFree :=
  Iff.rfl

/-- Conjunction preserves star-freeness. -/
theorem isStarFree_and {φ ψ : DelpFormula Atom Agent Msg}
    (hφ : φ.IsStarFree) (hψ : ψ.IsStarFree) : (and φ ψ).IsStarFree :=
  ⟨hφ, hψ⟩

/-- Disjunction preserves star-freeness. -/
theorem isStarFree_or {φ ψ : DelpFormula Atom Agent Msg}
    (hφ : φ.IsStarFree) (hψ : ψ.IsStarFree) : (or φ ψ).IsStarFree :=
  ⟨hφ, hψ⟩

/-- Biconditional preserves star-freeness. -/
theorem isStarFree_iff_connective {φ ψ : DelpFormula Atom Agent Msg}
    (hφ : φ.IsStarFree) (hψ : ψ.IsStarFree) : (iff φ ψ).IsStarFree :=
  isStarFree_and ⟨hφ, hψ⟩ ⟨hψ, hφ⟩

/-- Atomic formulas lie in the epistemic-propositional fragment. -/
@[simp]
theorem isEpistemicOnly_atom (p : Atom) :
    (DelpFormula.atom p : DelpFormula Atom Agent Msg).IsEpistemicOnly :=
  trivial

/-- Negation preserves the epistemic-propositional fragment. -/
@[simp]
theorem isEpistemicOnly_neg_iff (φ : DelpFormula Atom Agent Msg) :
    (DelpFormula.neg φ).IsEpistemicOnly ↔ φ.IsEpistemicOnly :=
  Iff.rfl

/-- Implication lies in the epistemic-propositional fragment iff both parts do. -/
theorem isEpistemicOnly_imp_iff {φ ψ : DelpFormula Atom Agent Msg} :
    (DelpFormula.imp φ ψ).IsEpistemicOnly ↔ φ.IsEpistemicOnly ∧ ψ.IsEpistemicOnly :=
  Iff.rfl

/-- Epistemic modality preserves the epistemic-propositional fragment. -/
@[simp]
theorem isEpistemicOnly_know_iff (i : Agent) (φ : DelpFormula Atom Agent Msg) :
    (DelpFormula.know i φ).IsEpistemicOnly ↔ φ.IsEpistemicOnly :=
  Iff.rfl

/-- Dynamic formulas do not lie in the epistemic-propositional fragment. -/
@[simp]
theorem not_isEpistemicOnly_prog (α : DelpProgram Agent) (φ : DelpFormula Atom Agent Msg) :
    ¬ (DelpFormula.prog α φ).IsEpistemicOnly :=
  id

/-- Message formulas do not lie in the epistemic-propositional fragment. -/
@[simp]
theorem not_isEpistemicOnly_mesg (m : Msg) :
    ¬ (DelpFormula.mesg m : DelpFormula Atom Agent Msg).IsEpistemicOnly :=
  id

end DelpFormula

end Papers.arxiv_2109_05599
