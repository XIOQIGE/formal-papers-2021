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

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2109_05599.Syntax

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.FinCases

/-!
# DELP Semantics, Soundness Audit (Lemma 1), and Restricted Models

This module formalizes the relational Kripke-expectation semantics of DELP from Section 3.1.2–3.1.4
of `arXiv:2109.05599`:

- **Definition 1** (`main.tex:456-465`): finite DELP models `DelpModel` with S5 epistemic
  relations `~_i`, dynamic program valuations `V(α)`, knowledge sets `Exp(s)`, and the paper's
  condition `V(send_i) ⊆ ~_i`, `V(recv_i) ⊆ ~_i`.
- **Soundness of S5 + PDL axioms** (`main.tex:482-491`) and **Lemma 1** (`main.tex:522-535`).
- **Definition 2** (`main.tex:551-555`): restricted models `M|_μ`.

## Formalization notes on Lemma 1

Under Definition 1 item 5 (`V(send_i) ⊆ ~_i` and `V(recv_i) ⊆ ~_i`), universal quantification
over `V(send_i)` is weaker than over `~_i`, so `K_i φ → [send_i]φ ∧ [recv_i]φ` is valid while
the stated axiom `[send_i]@m ∨ [recv_i]@m → K_i @m` is refuted by a concrete non-degenerate
2-world finite S5 DELP model with deduction-closed nonempty knowledge sets (`lemma1_literal_false`).
Reversing item 5 to `~_i ⊆ V(send_i)` and `~_i ⊆ V(recv_i)` (`RepairedDelpModel`) validates the
DELP axiom `[send_i]@m ∨ [recv_i]@m → K_i @m` (and its generalization to all formulas)
(`lemma1_repaired_sound`).

## Main definitions

- `Papers.arxiv_2109_05599.DelpBaseModel`: underlying Kripke-expectation model without
  inclusion or finiteness constraints.
- `Papers.arxiv_2109_05599.DelpBaseModel.evalProg`: relational interpretation of `∪`, `;`, `*`.
- `Papers.arxiv_2109_05599.DelpBaseModel.Satisfies`: DELP formula satisfaction `M, s ⊨ φ`.
- `Papers.arxiv_2109_05599.DelpModel`: literal Definition 1 (`main.tex:456-465`).
- `Papers.arxiv_2109_05599.RepairedDelpModel`: Definition 1 with reversed inclusion
  `~_i ⊆ V(send_i)` and `~_i ⊆ V(recv_i)`.
- `Papers.arxiv_2109_05599.DelpModel.restrict`: restricted model `M|_μ` (Definition 2).

## Main results

- `Papers.arxiv_2109_05599.lemma1_literal_false`: disproof of Lemma 1 under literal Definition 1.
- `Papers.arxiv_2109_05599.delpModel_know_imp_action_mesg`: valid converse under Definition 1.
- `Papers.arxiv_2109_05599.lemma1_repaired_sound`: soundness of Lemma 1 under `RepairedDelpModel`.
- `Papers.arxiv_2109_05599.delpModel_nonvacuous` and `repairedDelpModel_nonvacuous`:
  non-degenerate finite S5 inhabitation witnesses with deduction-closed knowledge sets.
-/

public section

namespace Papers.arxiv_2109_05599

universe u v w x

/-- Underlying Kripke-expectation structure `(R, ~, V, Exp)` of DELP, shared by literal
Definition 1 models (`DelpModel`), repaired models (`RepairedDelpModel`), and canonical models. -/
@[ext]
structure DelpBaseModel (World : Type u) (Atom : Type v) (Agent : Type w) (Msg : Type x) where
  /-- Epistemic accessibility relation `~_i` for each agent `i`. -/
  rel : Agent → World → World → Prop
  /-- Valuation `V(p) ⊆ R` for each atomic proposition `p`. -/
  valAtom : Atom → Set World
  /-- Atomic program relation `V(send_i) ⊆ R × R`. -/
  valSend : Agent → World → World → Prop
  /-- Atomic program relation `V(recv_i) ⊆ R × R`. -/
  valRecv : Agent → World → World → Prop
  /-- Knowledge set `Exp(s)` of messages inferred at world `s`. -/
  exp : World → Set Msg

namespace DelpBaseModel

variable {World : Type u} {Atom : Type v} {Agent : Type w} {Msg : Type x}

/-- Relational interpretation `V(α) ⊆ R × R` of compound DELP programs (`main.tex:378-382`),
interpreting `∪` as union, `;` as relational composition `Relation.Comp`, and `*` as
reflexive-transitive closure `Relation.ReflTransGen`. -/
def evalProg (M : DelpBaseModel World Atom Agent Msg) :
    DelpProgram Agent → World → World → Prop
  | .send i => M.valSend i
  | .recv i => M.valRecv i
  | .union α β => fun s t ↦ M.evalProg α s t ∨ M.evalProg β s t
  | .seq α β => Relation.Comp (M.evalProg α) (M.evalProg β)
  | .star α => Relation.ReflTransGen (M.evalProg α)

/-- Evaluation of `send_i` agrees with `valSend i`. -/
@[simp]
theorem evalProg_send (M : DelpBaseModel World Atom Agent Msg) (i : Agent) (s t : World) :
    M.evalProg (.send i) s t ↔ M.valSend i s t :=
  Iff.rfl

/-- Evaluation of `recv_i` agrees with `valRecv i`. -/
@[simp]
theorem evalProg_recv (M : DelpBaseModel World Atom Agent Msg) (i : Agent) (s t : World) :
    M.evalProg (.recv i) s t ↔ M.valRecv i s t :=
  Iff.rfl

/-- Evaluation of program union `α ∪ β`. -/
theorem evalProg_union_iff (M : DelpBaseModel World Atom Agent Msg)
    (α β : DelpProgram Agent) (s t : World) :
    M.evalProg (.union α β) s t ↔ M.evalProg α s t ∨ M.evalProg β s t :=
  Iff.rfl

/-- Evaluation of sequential composition `α ; β`. -/
theorem evalProg_seq_iff (M : DelpBaseModel World Atom Agent Msg)
    (α β : DelpProgram Agent) (s t : World) :
    M.evalProg (.seq α β) s t ↔ ∃ u, M.evalProg α s u ∧ M.evalProg β u t :=
  Iff.rfl

/-- Evaluation of Kleene iteration `α*`. -/
@[simp]
theorem evalProg_star_iff (M : DelpBaseModel World Atom Agent Msg)
    (α : DelpProgram Agent) (s t : World) :
    M.evalProg (.star α) s t ↔ Relation.ReflTransGen (M.evalProg α) s t :=
  Iff.rfl

/-- Satisfaction relation `M, s ⊨ φ` for DELP formulas (`main.tex:468-478`). -/
def Satisfies (M : DelpBaseModel World Atom Agent Msg) :
    World → DelpFormula Atom Agent Msg → Prop
  | s, .atom p => s ∈ M.valAtom p
  | s, .neg φ => ¬ M.Satisfies s φ
  | s, .imp φ ψ => M.Satisfies s φ → M.Satisfies s ψ
  | s, .know i φ => ∀ t, M.rel i s t → M.Satisfies t φ
  | s, .prog α φ => ∀ t, M.evalProg α s t → M.Satisfies t φ
  | s, .mesg m => m ∈ M.exp s

/-- Satisfaction of an atomic proposition. -/
@[simp]
theorem satisfies_atom_iff (M : DelpBaseModel World Atom Agent Msg) (s : World) (p : Atom) :
    M.Satisfies s (.atom p) ↔ s ∈ M.valAtom p :=
  Iff.rfl

/-- Satisfaction of negation. -/
@[simp]
theorem satisfies_neg_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (φ : DelpFormula Atom Agent Msg) :
    M.Satisfies s (.neg φ) ↔ ¬ M.Satisfies s φ :=
  Iff.rfl

/-- Satisfaction of implication. -/
theorem satisfies_imp_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (φ ψ : DelpFormula Atom Agent Msg) :
    M.Satisfies s (.imp φ ψ) ↔ (M.Satisfies s φ → M.Satisfies s ψ) :=
  Iff.rfl

/-- Satisfaction of epistemic knowledge `K_i φ`. -/
theorem satisfies_know_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (i : Agent) (φ : DelpFormula Atom Agent Msg) :
    M.Satisfies s (.know i φ) ↔ ∀ t, M.rel i s t → M.Satisfies t φ :=
  Iff.rfl

/-- Satisfaction of dynamic box `[α]φ`. -/
theorem satisfies_prog_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (α : DelpProgram Agent) (φ : DelpFormula Atom Agent Msg) :
    M.Satisfies s (.prog α φ) ↔ ∀ t, M.evalProg α s t → M.Satisfies t φ :=
  Iff.rfl

/-- Satisfaction of a message formula `@μ`. -/
@[simp]
theorem satisfies_mesg_iff (M : DelpBaseModel World Atom Agent Msg) (s : World) (m : Msg) :
    M.Satisfies s (.mesg m) ↔ m ∈ M.exp s :=
  Iff.rfl

/-- Satisfaction of derived conjunction `φ ∧ ψ`. -/
theorem satisfies_and_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (φ ψ : DelpFormula Atom Agent Msg) :
    M.Satisfies s (φ.and ψ) ↔ M.Satisfies s φ ∧ M.Satisfies s ψ := by
  classical
  change ¬ (M.Satisfies s φ → ¬ M.Satisfies s ψ) ↔ M.Satisfies s φ ∧ M.Satisfies s ψ
  tauto

/-- Satisfaction of derived disjunction `φ ∨ ψ`. -/
theorem satisfies_or_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (φ ψ : DelpFormula Atom Agent Msg) :
    M.Satisfies s (φ.or ψ) ↔ M.Satisfies s φ ∨ M.Satisfies s ψ := by
  classical
  change (¬ M.Satisfies s φ → M.Satisfies s ψ) ↔ M.Satisfies s φ ∨ M.Satisfies s ψ
  tauto

/-- Satisfaction of derived biconditional `φ ↔ ψ`. -/
theorem satisfies_iff_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (φ ψ : DelpFormula Atom Agent Msg) :
    M.Satisfies s (φ.iff ψ) ↔ (M.Satisfies s φ ↔ M.Satisfies s ψ) := by
  rw [satisfies_and_iff, satisfies_imp_iff, satisfies_imp_iff]
  tauto

/-- Satisfaction of a finite list conjunction `conjList base fs`. -/
theorem satisfies_conjList_iff (M : DelpBaseModel World Atom Agent Msg) (s : World)
    (base : DelpFormula Atom Agent Msg) (fs : List (DelpFormula Atom Agent Msg)) :
    M.Satisfies s (DelpFormula.conjList base fs) ↔ ∀ φ ∈ fs, M.Satisfies s φ := by
  induction fs with
  | nil =>
    simp only [DelpFormula.conjList_nil, satisfies_imp_iff, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, iff_true]
    exact id
  | cons φ fs ih =>
    simp only [DelpFormula.conjList_cons, satisfies_and_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Global validity of a DELP formula in a model: satisfied at every world `s`. -/
def Valid (M : DelpBaseModel World Atom Agent Msg) (φ : DelpFormula Atom Agent Msg) : Prop :=
  ∀ s, M.Satisfies s φ

/-- Characterization of global validity in a DELP model. -/
theorem valid_iff (M : DelpBaseModel World Atom Agent Msg) (φ : DelpFormula Atom Agent Msg) :
    M.Valid φ ↔ ∀ s, M.Satisfies s φ :=
  Iff.rfl

/-! ### Soundness of the dynamic epistemic logic axioms (`main.tex:482-491`) -/

/-- Epistemic distribution axiom `K_a (φ → ψ) → (K_a φ → K_a ψ)` (`main.tex:483`). -/
theorem valid_know_dist (M : DelpBaseModel World Atom Agent Msg)
    (a : Agent) (φ ψ : DelpFormula Atom Agent Msg) :
    M.Valid (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ))) :=
  fun _ h₁ h₂ t hst ↦ h₁ t hst (h₂ t hst)

/-- Epistemic truth axiom `K_a φ → φ` (`main.tex:484`), given reflexivity of `~_a`. -/
theorem valid_know_truth (M : DelpBaseModel World Atom Agent Msg) (a : Agent)
    (hrefl : ∀ s, M.rel a s s) (φ : DelpFormula Atom Agent Msg) :
    M.Valid (.imp (.know a φ) φ) :=
  fun s h ↦ h s (hrefl s)

/-- Positive introspection `K_a φ → K_a K_a φ` (`main.tex:485`), given transitivity of `~_a`. -/
theorem valid_know_four (M : DelpBaseModel World Atom Agent Msg) (a : Agent)
    (htrans : ∀ s t u, M.rel a s t → M.rel a t u → M.rel a s u)
    (φ : DelpFormula Atom Agent Msg) :
    M.Valid (.imp (.know a φ) (.know a (.know a φ))) :=
  fun s h t hst u htu ↦ h u (htrans s t u hst htu)

/-- Negative introspection `¬K_a φ → K_a ¬K_a φ` (`main.tex:486`), given symmetry and
transitivity of `~_a`. -/
theorem valid_know_five (M : DelpBaseModel World Atom Agent Msg) (a : Agent)
    (hsymm : ∀ s t, M.rel a s t → M.rel a t s)
    (htrans : ∀ s t u, M.rel a s t → M.rel a t u → M.rel a s u)
    (φ : DelpFormula Atom Agent Msg) :
    M.Valid (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ)))) :=
  fun s hnk t hst hkt ↦ hnk fun u hsu ↦ hkt u (htrans t s u (hsymm s t hst) hsu)

/-- Dynamic distribution axiom `[α](φ → ψ) → ([α]φ → [α]ψ)` (`main.tex:487`). -/
theorem valid_prog_dist (M : DelpBaseModel World Atom Agent Msg)
    (α : DelpProgram Agent) (φ ψ : DelpFormula Atom Agent Msg) :
    M.Valid (.imp (.prog α (.imp φ ψ)) (.imp (.prog α φ) (.prog α ψ))) :=
  fun _ h₁ h₂ t hst ↦ h₁ t hst (h₂ t hst)

/-- Dynamic conjunction axiom `[α](φ ∧ ψ) ↔ [α]φ ∧ [α]ψ` (`main.tex:488`). -/
theorem valid_prog_and (M : DelpBaseModel World Atom Agent Msg)
    (α : DelpProgram Agent) (φ ψ : DelpFormula Atom Agent Msg) :
    M.Valid ((DelpFormula.prog α (φ.and ψ)).iff ((DelpFormula.prog α φ).and (.prog α ψ))) := by
  intro s
  rw [satisfies_iff_iff, satisfies_and_iff, satisfies_prog_iff, satisfies_prog_iff,
    satisfies_prog_iff]
  constructor
  · intro h
    exact ⟨fun t hst ↦ ((satisfies_and_iff M t φ ψ).mp (h t hst)).1,
      fun t hst ↦ ((satisfies_and_iff M t φ ψ).mp (h t hst)).2⟩
  · intro ⟨h₁, h₂⟩ t hst
    exact (satisfies_and_iff M t φ ψ).mpr ⟨h₁ t hst, h₂ t hst⟩

/-- Dynamic choice axiom `[α ∪ β]φ ↔ [α]φ ∧ [β]φ` (`main.tex:489`, correcting the right-hand
typographical slip `[α]ψ` to `[β]φ`). -/
theorem valid_prog_union (M : DelpBaseModel World Atom Agent Msg)
    (α β : DelpProgram Agent) (φ : DelpFormula Atom Agent Msg) :
    M.Valid
      ((DelpFormula.prog (.union α β) φ).iff ((DelpFormula.prog α φ).and (.prog β φ))) := by
  intro s
  rw [satisfies_iff_iff, satisfies_and_iff, satisfies_prog_iff, satisfies_prog_iff,
    satisfies_prog_iff]
  constructor
  · intro h
    exact ⟨fun t hst ↦ h t (Or.inl hst), fun t hst ↦ h t (Or.inr hst)⟩
  · intro ⟨h₁, h₂⟩ t hst
    rcases hst with hst | hst
    · exact h₁ t hst
    · exact h₂ t hst

/-- Dynamic sequence axiom `[α ; β]φ ↔ [α][β]φ` (`main.tex:490`). -/
theorem valid_prog_seq (M : DelpBaseModel World Atom Agent Msg)
    (α β : DelpProgram Agent) (φ : DelpFormula Atom Agent Msg) :
    M.Valid ((DelpFormula.prog (.seq α β) φ).iff (.prog α (.prog β φ))) := by
  intro s
  rw [satisfies_iff_iff, satisfies_prog_iff, satisfies_prog_iff]
  constructor
  · intro h t hst u htu
    exact h u ⟨t, hst, htu⟩
  · intro h u ⟨t, hst, htu⟩
    exact h t hst u htu

/-- Soundness of Modus Ponens on any DELP model. -/
theorem valid_mp (M : DelpBaseModel World Atom Agent Msg)
    {φ ψ : DelpFormula Atom Agent Msg}
    (himp : M.Valid (.imp φ ψ)) (hφ : M.Valid φ) : M.Valid ψ :=
  fun s ↦ himp s (hφ s)

/-- Soundness of epistemic necessitation `(NEC)` on any DELP model. -/
theorem valid_nec (M : DelpBaseModel World Atom Agent Msg)
    (i : Agent) {φ : DelpFormula Atom Agent Msg} (hφ : M.Valid φ) :
    M.Valid (.know i φ) :=
  fun _ t _ ↦ hφ t

/-- Soundness of dynamic generalization `(GEN)` on any DELP model. -/
theorem valid_gen (M : DelpBaseModel World Atom Agent Msg)
    (α : DelpProgram Agent) {φ : DelpFormula Atom Agent Msg} (hφ : M.Valid φ) :
    M.Valid (.prog α φ) :=
  fun _ t _ ↦ hφ t

/-- Restricted base model `M|_μ` from Definition 2 (`main.tex:551-555`), keeping only worlds
`s` with `Exp(s) \ {μ}` nonempty and restricting `~_i`, `V`, and `Exp(s) \ {μ}`. -/
def restrict (M : DelpBaseModel World Atom Agent Msg) (μ : Msg) :
    DelpBaseModel {s : World // (M.exp s \ {μ}).Nonempty} Atom Agent Msg where
  rel i s t := M.rel i s.1 t.1
  valAtom p := {s | s.1 ∈ M.valAtom p}
  valSend i s t := M.valSend i s.1 t.1
  valRecv i s t := M.valRecv i s.1 t.1
  exp s := M.exp s.1 \ {μ}

/-- Epistemic relation in the restricted model `M|_μ`. -/
@[simp]
theorem restrict_rel (M : DelpBaseModel World Atom Agent Msg) (μ : Msg) (i : Agent)
    (s t : {s : World // (M.exp s \ {μ}).Nonempty}) :
    (M.restrict μ).rel i s t ↔ M.rel i s.1 t.1 :=
  Iff.rfl

/-- Atomic valuation in the restricted model `M|_μ`. -/
@[simp]
theorem restrict_valAtom (M : DelpBaseModel World Atom Agent Msg) (μ : Msg) (p : Atom)
    (s : {s : World // (M.exp s \ {μ}).Nonempty}) :
    s ∈ (M.restrict μ).valAtom p ↔ s.1 ∈ M.valAtom p :=
  Iff.rfl

/-- Knowledge set in the restricted model `M|_μ`. -/
@[simp]
theorem restrict_exp (M : DelpBaseModel World Atom Agent Msg) (μ : Msg)
    (s : {s : World // (M.exp s \ {μ}).Nonempty}) :
    (M.restrict μ).exp s = M.exp s.1 \ {μ} := by
  rfl

end DelpBaseModel

/-- **Definition 1 (`main.tex:456-465`)**: A DELP model `M = (R, ~, V, Exp)` where `R` is finite,
each epistemic accessibility relation `~_i` is an equivalence relation, and
`V(send_i) ⊆ ~_i` and `V(recv_i) ⊆ ~_i` for every agent `i`. -/
@[ext]
structure DelpModel (World : Type u) (Atom : Type v) (Agent : Type w) (Msg : Type x)
    extends DelpBaseModel World Atom Agent Msg where
  /-- Item 1: `R` is a finite set of accessible worlds. -/
  finite_world : Finite World
  /-- Item 2: epistemic accessibility relations `~_i` are equivalence relations (S5). -/
  rel_equiv : ∀ i, Equivalence (rel i)
  /-- Item 5a: `V(send_i) ⊆ ~_i` for every agent `i`. -/
  send_sub_rel : ∀ i s t, valSend i s t → rel i s t
  /-- Item 5b: `V(recv_i) ⊆ ~_i` for every agent `i`. -/
  recv_sub_rel : ∀ i s t, valRecv i s t → rel i s t

/-- **Definition 2 (`main.tex:551-555`)**: Restricting a `DelpModel` by removing message `μ`
preserves finiteness, S5 equivalence relations, and item 5 inclusions. -/
def DelpModel.restrict {World : Type u} {Atom : Type v} {Agent : Type w} {Msg : Type x}
    (M : DelpModel World Atom Agent Msg) (μ : Msg) :
    DelpModel {s : World // (M.exp s \ {μ}).Nonempty} Atom Agent Msg where
  toDelpBaseModel := M.toDelpBaseModel.restrict μ
  finite_world := @Subtype.finite World M.finite_world _
  rel_equiv i :=
    ⟨fun s ↦ (M.rel_equiv i).refl s.1,
      fun h ↦ (M.rel_equiv i).symm h,
      fun h₁ h₂ ↦ (M.rel_equiv i).trans h₁ h₂⟩
  send_sub_rel i s t h := M.send_sub_rel i s.1 t.1 h
  recv_sub_rel i s t h := M.recv_sub_rel i s.1 t.1 h

/-- **Repaired Definition 1**: A finite S5 DELP model with item 5 reversed to
`~_i ⊆ V(send_i)` and `~_i ⊆ V(recv_i)`, matching the deductive axioms
`[send_i]@m ∨ [recv_i]@m → K_i @m` (`main.tex:494`) and `knowsendf`/`knowreceivef`
(`main.tex:701-702`). -/
@[ext]
structure RepairedDelpModel (World : Type u) (Atom : Type v) (Agent : Type w) (Msg : Type x)
    extends DelpBaseModel World Atom Agent Msg where
  /-- Item 1: `R` is a finite set of accessible worlds. -/
  finite_world : Finite World
  /-- Item 2: epistemic accessibility relations `~_i` are equivalence relations (S5). -/
  rel_equiv : ∀ i, Equivalence (rel i)
  /-- Repaired item 5a: `~_i ⊆ V(send_i)` for every agent `i`. -/
  rel_sub_send : ∀ i s t, rel i s t → valSend i s t
  /-- Repaired item 5b: `~_i ⊆ V(recv_i)` for every agent `i`. -/
  rel_sub_recv : ∀ i s t, rel i s t → valRecv i s t

/-! ### Lemma 1 Audit: Converse Soundness, Literal Refutation, and Sharp Repair -/

section Lemma1

variable {World : Type u} {Atom : Type v} {Agent : Type w} {Msg : Type x}

/-- Under literal Definition 1 (`V(send_i) ⊆ ~_i` and `V(recv_i) ⊆ ~_i`), the **converse**
implication `K_i φ → [send_i]φ ∧ [recv_i]φ` is valid for every formula `φ`. -/
theorem delpModel_know_imp_action (M : DelpModel World Atom Agent Msg)
    (i : Agent) (φ : DelpFormula Atom Agent Msg) :
    M.toDelpBaseModel.Valid
      (.imp (.know i φ) ((DelpFormula.prog (.send i) φ).and (.prog (.recv i) φ))) := by
  intro s hk
  rw [DelpBaseModel.satisfies_and_iff, DelpBaseModel.satisfies_prog_iff,
    DelpBaseModel.satisfies_prog_iff]
  exact ⟨fun t hst ↦ hk t (M.send_sub_rel i s t hst),
    fun t hst ↦ hk t (M.recv_sub_rel i s t hst)⟩

/-- Specialization of `delpModel_know_imp_action` to message formulas `@m`:
`K_i @m → [send_i]@m ∧ [recv_i]@m` is sound under literal Definition 1. -/
theorem delpModel_know_imp_action_mesg (M : DelpModel World Atom Agent Msg)
    (i : Agent) (m : Msg) :
    M.toDelpBaseModel.Valid
      (.imp (.know i (.mesg m))
        ((DelpFormula.prog (.send i) (.mesg m)).and (.prog (.recv i) (.mesg m)))) :=
  delpModel_know_imp_action M i (.mesg m)

/-- **Repaired Lemma 1 (generalized to arbitrary formulas)**: under `RepairedDelpModel`
(`~_i ⊆ V(send_i)` and `~_i ⊆ V(recv_i)`), `[send_i]φ ∨ [recv_i]φ → K_i φ` is sound. -/
theorem repairedDelpModel_action_imp_know (M : RepairedDelpModel World Atom Agent Msg)
    (i : Agent) (φ : DelpFormula Atom Agent Msg) :
    M.toDelpBaseModel.Valid
      (.imp ((DelpFormula.prog (.send i) φ).or (.prog (.recv i) φ)) (.know i φ)) := by
  intro s hor t hst
  rw [DelpBaseModel.satisfies_or_iff] at hor
  rcases hor with hsend | hrecv
  · exact hsend t (M.rel_sub_send i s t hst)
  · exact hrecv t (M.rel_sub_recv i s t hst)

/-- **Repaired Lemma 1 (`main.tex:522-524`)**: under `RepairedDelpModel` (`~_i ⊆ V(send_i)` and
`~_i ⊆ V(recv_i)`), the DELP axiom `[send_i]@m ∨ [recv_i]@m → K_i @m` is sound. -/
theorem lemma1_repaired_sound (M : RepairedDelpModel World Atom Agent Msg)
    (i : Agent) (m : Msg) :
    M.toDelpBaseModel.Valid
      (.imp ((DelpFormula.prog (.send i) (.mesg m)).or (.prog (.recv i) (.mesg m)))
        (.know i (.mesg m))) :=
  repairedDelpModel_action_imp_know M i (.mesg m)

/-- Concrete 2-world finite S5 DELP model used to witness non-vacuity and refute literal Lemma 1:
`R = Fin 2`, `~_i = ⊤`, `V(send_i) = V(recv_i) = Eq ⊆ ~_i`, `Exp(0) = msgClosure {text 0, text 1}`,
and `Exp(1) = msgClosure {text 0}`. -/
def counterexampleDelpModel :
    DelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ _ _ := True
  valAtom _ := {0}
  valSend _ s t := s = t
  valRecv _ s t := s = t
  exp s :=
    if s = 0 then
      msgClosure ({.text (0 : Fin 2), .text (1 : Fin 2)} : Set _)
    else
      msgClosure ({.text (0 : Fin 2)} : Set _)
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  send_sub_rel _ _ _ _ := trivial
  recv_sub_rel _ _ _ _ := trivial

/-- Every world of `counterexampleDelpModel` has a nonempty, deduction-closed knowledge set. -/
theorem counterexampleDelpModel_msgClosed (s : Fin 2) :
    MsgClosed (counterexampleDelpModel.exp s) ∧ (counterexampleDelpModel.exp s).Nonempty := by
  fin_cases s
  · refine ⟨msgClosed_msgClosure _, ?_⟩
    exact ⟨.text 0, subset_msgClosure _ (Or.inl rfl)⟩
  · refine ⟨msgClosed_msgClosure _, ?_⟩
    exact ⟨.text 0, subset_msgClosure _ rfl⟩

/-- Non-vacuity of Definition 1 (`DelpModel`): there exists a non-degenerate 2-world finite S5
DELP model with nonempty deduction-closed knowledge sets and reflexive program relations. -/
theorem delpModel_nonvacuous :
    ∃ (M : DelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)),
      (∀ s, MsgClosed (M.exp s) ∧ (M.exp s).Nonempty) ∧
      (∀ i s, M.valSend i s s ∧ M.valRecv i s s) := by
  refine ⟨counterexampleDelpModel, counterexampleDelpModel_msgClosed, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **Disproof of literal Lemma 1 (`main.tex:522-535`)**: under literal Definition 1
(`V(send_i) ⊆ ~_i` and `V(recv_i) ⊆ ~_i`), the axiom `[send_i]@m ∨ [recv_i]@m → K_i @m` is NOT
sound, even when restricted to finite S5 DELP models with nonempty deduction-closed knowledge sets
and reflexive equivalence relations `V(send_i)` and `V(recv_i)`. -/
theorem lemma1_literal_false :
    ¬ (∀ (M : DelpModel (Fin 2) (Fin 2) (Fin 2)
            (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)),
        (∀ s, MsgClosed (M.exp s) ∧ (M.exp s).Nonempty) →
        (∀ i, Equivalence (M.valSend i) ∧ Equivalence (M.valRecv i)) →
        ∀ i m, M.toDelpBaseModel.Valid
          (.imp ((DelpFormula.prog (.send i) (.mesg m)).or (.prog (.recv i) (.mesg m)))
            (.know i (.mesg m)))) := by
  intro hall
  have hval := hall counterexampleDelpModel counterexampleDelpModel_msgClosed
    (fun _ ↦ ⟨eq_equivalence, eq_equivalence⟩) (0 : Fin 2) (.text 1) (0 : Fin 2)
  have hsend : counterexampleDelpModel.toDelpBaseModel.Satisfies (0 : Fin 2)
      (.prog (.send (0 : Fin 2)) (.mesg (.text 1))) := by
    intro t ht
    have ht0 : t = 0 := ht.symm
    subst ht0
    exact subset_msgClosure _ (Or.inr rfl)
  have hor : counterexampleDelpModel.toDelpBaseModel.Satisfies (0 : Fin 2)
      ((DelpFormula.prog (.send (0 : Fin 2)) (.mesg (.text 1))).or
        (.prog (.recv (0 : Fin 2)) (.mesg (.text 1)))) :=
    (DelpBaseModel.satisfies_or_iff _ _ _ _).mpr (Or.inl hsend)
  have hknow := hval hor (1 : Fin 2) trivial
  have h1 : MsgDerives ({.text (0 : Fin 2)} :
      Set (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)) (.text 1) := by
    simpa [counterexampleDelpModel, DelpBaseModel.Satisfies, mem_msgClosure_iff] using hknow
  exact not_msgDerives_text_of_ne (by decide : (0 : Fin 2) ≠ 1) h1

/-- Concrete 2-world finite S5 witness for `RepairedDelpModel` with nonempty deduction-closed
knowledge sets and strict inclusion `~_i ⊂ V(send_i)`. -/
def witnessRepairedDelpModel :
    RepairedDelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ s t := s = t
  valAtom _ := {0}
  valSend _ _ _ := True
  valRecv _ _ _ := True
  exp s :=
    if s = 0 then
      msgClosure ({.text (0 : Fin 2), .text (1 : Fin 2)} : Set _)
    else
      msgClosure ({.text (0 : Fin 2)} : Set _)
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := eq_equivalence
  rel_sub_send _ _ _ _ := trivial
  rel_sub_recv _ _ _ _ := trivial

/-- Non-vacuity of `RepairedDelpModel`: inhabited on a non-degenerate 2-world finite S5 space
with nonempty deduction-closed knowledge sets. -/
theorem repairedDelpModel_nonvacuous :
    ∃ (M : RepairedDelpModel (Fin 2) (Fin 2) (Fin 2)
          (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)),
      (∀ s, MsgClosed (M.exp s) ∧ (M.exp s).Nonempty) ∧
      M.toDelpBaseModel.Valid
        (.imp ((DelpFormula.prog (.send (0 : Fin 2)) (.mesg (.text 1))).or
          (.prog (.recv (0 : Fin 2)) (.mesg (.text 1))))
          (.know (0 : Fin 2) (.mesg (.text 1)))) := by
  refine ⟨witnessRepairedDelpModel, fun s ↦ ?_, lemma1_repaired_sound _ _ _⟩
  fin_cases s
  · exact ⟨msgClosed_msgClosure _, ⟨.text 0, subset_msgClosure _ (Or.inl rfl)⟩⟩
  · exact ⟨msgClosed_msgClosure _, ⟨.text 0, subset_msgClosure _ rfl⟩⟩

end Lemma1

end Papers.arxiv_2109_05599
