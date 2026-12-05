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

public import Papers.arxiv_2109_05599.Semantics

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.FinCases

/-!
# Temporal Models (Definition 3) and Refutation of Theorem 2

This module formalizes **Definition 3** (`main.tex:557-568`) and analyzes **Theorem 2**
(`main.tex:602-610`) of `arXiv:2109.05599`.

## Formalization notes on Definition 3 and Theorem 2

Definition 3 defines the temporal model `ET(M) = (H, →, ~', V')` solely from
`(R, ~, V|_atoms, Exp)`, discarding the dynamic program relations `V(send_i)` and `V(recv_i)`.
Consequently:

1. **Positive epistemic-propositional fragment** (`theorem2_epistemic_fragment`): for formulas
   without dynamic `[α]` or message `@μ` operators, provided the initial knowledge `ε` belongs
   to `Exp(s)` at every world `s`, `M, v ⊨ φ ↔ ET(M), (v, ε) ⊨ φ` holds. (Omitting `∀ s, ε ∈ Exp(s)`
   already breaks `K_i p`, proved in `theorem2_epistemic_needs_initial_knowledge`.)
2. **Universal refutation of Theorem 2** (`theorem2_no_temporal_satisfaction` and
   `theorem2_no_temporal_satisfaction_repaired`): because `ET(M)` erases `V(send_i)` and
   `V(recv_i)`, there exist two non-degenerate 2-world finite S5 DELP models `M₁, M₂` (with
   nonempty deduction-closed `Exp` containing `ε` at every world and equivalence program relations)
   satisfying `ET(M₁) = ET(M₂)` literally, yet `M₁, 0 ⊨ [send_0] p` while `M₂, 0 ⊭ [send_0] p`.
   Hence **no** satisfaction relation on `ET(M)` can satisfy Theorem 2 for all DELP models and
   formulas (and the concrete temporal satisfaction relation also fails even when
   `V(send_i) = V(recv_i) = ~_i`, proved in `theorem2_concrete_false`).

## Main definitions

- `Papers.arxiv_2109_05599.TemporalModel`: temporal model structure `(H, →, ~', V')`.
- `Papers.arxiv_2109_05599.temporalModelOfDelp`: construction `ET(M)` from Definition 3.
- `Papers.arxiv_2109_05599.TemporalModel.Satisfies`: temporal satisfaction relation
  (`main.tex:570-577`).

## Main results

- `Papers.arxiv_2109_05599.theorem2_epistemic_fragment`: equivalence on the
  epistemic-propositional fragment when initial knowledge `ε ∈ Exp(s)` everywhere.
- `Papers.arxiv_2109_05599.theorem2_epistemic_needs_initial_knowledge`: necessity of
  `∀ s, ε ∈ Exp(s)` even for `K_i p`.
- `Papers.arxiv_2109_05599.theorem2_no_temporal_satisfaction`: universal disproof of Theorem 2
  under Definition 1 for every possible satisfaction relation on `ET(M)`.
- `Papers.arxiv_2109_05599.theorem2_no_temporal_satisfaction_repaired`: universal disproof under
  `RepairedDelpModel`.
- `Papers.arxiv_2109_05599.theorem2_concrete_false`: refutation of Theorem 2 for
  `TemporalModel.Satisfies` even when `V(send_i) = V(recv_i) = ~_i`.
-/

public section

namespace Papers.arxiv_2109_05599

universe u v w x y

/-- Temporal model `ET(M) = (H, →, ~', V')` from Definition 3 (`main.tex:557-568`). -/
@[ext]
structure TemporalModel (World : Type u) (Atom : Type v) (Agent : Type w) (Msg : Type x) where
  /-- Set of history pairs `H = {(s, m) | s ∈ R, m ∈ Exp(s)}`. -/
  worlds : Set (World × Msg)
  /-- Message-deduction transition relation `(s, m) → (s', m')`. -/
  trans : World × Msg → World × Msg → Prop
  /-- Epistemic indistinguishability `(s, m) ~'_i (s', m')`. -/
  rel : Agent → World × Msg → World × Msg → Prop
  /-- Atomic valuation `V'(p) ⊆ R × Msg`. -/
  valAtom : Atom → Set (World × Msg)

/-- **Definition 3 (`main.tex:557-568`)**: Temporal model `ET(M) = (H, →, ~', V')` induced by a
DELP model `M` over `DelpMessage`. Notice that `ET(M)` depends only on `(rel, valAtom, exp)`
and does not record `valSend` or `valRecv`. -/
def temporalModelOfDelp {World : Type u} {Atom : Type v} {Agent : Type w}
    {Text : Type x} {Func : Type y} {arity : Func → ℕ}
    (M : DelpBaseModel World Atom Agent (DelpMessage Agent Text Func arity)) :
    TemporalModel World Atom Agent (DelpMessage Agent Text Func arity) where
  worlds := {p | p.2 ∈ M.exp p.1}
  trans p q := p.1 = q.1 ∧ MsgDerives ({p.2} : Set _) q.2
  rel i p q := M.rel i p.1 q.1 ∧ MsgEquiv p.2 q.2
  valAtom a := {p | p.1 ∈ M.valAtom a}

section TemporalModelAPI

variable {World : Type u} {Atom : Type v} {Agent : Type w}
  {Text : Type x} {Func : Type y} {arity : Func → ℕ}

/-- Membership characterization for `worlds` of `ET(M)`. -/
@[simp]
theorem mem_temporalModelOfDelp_worlds
    (M : DelpBaseModel World Atom Agent (DelpMessage Agent Text Func arity))
    (s : World) (m : DelpMessage Agent Text Func arity) :
    (s, m) ∈ (temporalModelOfDelp M).worlds ↔ m ∈ M.exp s := by
  rfl

/-- Transition characterization for `ET(M)`. -/
theorem temporalModelOfDelp_trans_iff
    (M : DelpBaseModel World Atom Agent (DelpMessage Agent Text Func arity))
    (p q : World × DelpMessage Agent Text Func arity) :
    (temporalModelOfDelp M).trans p q ↔ p.1 = q.1 ∧ MsgDerives ({p.2} : Set _) q.2 := by
  rfl

/-- Epistemic relation characterization for `ET(M)`. -/
theorem temporalModelOfDelp_rel_iff
    (M : DelpBaseModel World Atom Agent (DelpMessage Agent Text Func arity))
    (i : Agent) (p q : World × DelpMessage Agent Text Func arity) :
    (temporalModelOfDelp M).rel i p q ↔ M.rel i p.1 q.1 ∧ MsgEquiv p.2 q.2 := by
  rfl

/-- Atomic valuation characterization for `ET(M)`. -/
@[simp]
theorem mem_temporalModelOfDelp_valAtom
    (M : DelpBaseModel World Atom Agent (DelpMessage Agent Text Func arity))
    (a : Atom) (p : World × DelpMessage Agent Text Func arity) :
    p ∈ (temporalModelOfDelp M).valAtom a ↔ p.1 ∈ M.valAtom a := by
  rfl

/-- Concrete temporal satisfaction relation `N, w ⊨ φ` (`main.tex:570-577`), using transition
quantification `∀ v ∈ H, w → v → N, v ⊨ φ` for `[α]φ` (matching the proof at `main.tex:609`)
and `w.2 = m` for `@m`. -/
def TemporalModel.Satisfies {Msg : Type x}
    (N : TemporalModel World Atom Agent Msg) :
    World × Msg → DelpFormula Atom Agent Msg → Prop
  | w, .atom p => w ∈ N.valAtom p
  | w, .neg φ => ¬ N.Satisfies w φ
  | w, .imp φ ψ => N.Satisfies w φ → N.Satisfies w ψ
  | w, .know i φ => ∀ v, v ∈ N.worlds → N.rel i w v → N.Satisfies v φ
  | w, .prog _ φ => ∀ v, v ∈ N.worlds → N.trans w v → N.Satisfies v φ
  | w, .mesg m => w.2 = m

/-- Satisfaction of an atomic formula in a temporal model. -/
@[simp]
theorem TemporalModel.satisfies_atom_iff {Msg : Type x}
    (N : TemporalModel World Atom Agent Msg) (w : World × Msg) (p : Atom) :
    N.Satisfies w (.atom p) ↔ w ∈ N.valAtom p := by
  rfl

/-- Satisfaction of negation in a temporal model. -/
@[simp]
theorem TemporalModel.satisfies_neg_iff {Msg : Type x}
    (N : TemporalModel World Atom Agent Msg) (w : World × Msg)
    (φ : DelpFormula Atom Agent Msg) :
    N.Satisfies w (.neg φ) ↔ ¬ N.Satisfies w φ := by
  rfl

/-- Satisfaction of implication in a temporal model. -/
theorem TemporalModel.satisfies_imp_iff {Msg : Type x}
    (N : TemporalModel World Atom Agent Msg) (w : World × Msg)
    (φ ψ : DelpFormula Atom Agent Msg) :
    N.Satisfies w (.imp φ ψ) ↔ (N.Satisfies w φ → N.Satisfies w ψ) := by
  rfl

/-- Satisfaction of epistemic knowledge `K_i φ` in a temporal model. -/
theorem TemporalModel.satisfies_know_iff {Msg : Type x}
    (N : TemporalModel World Atom Agent Msg) (w : World × Msg)
    (i : Agent) (φ : DelpFormula Atom Agent Msg) :
    N.Satisfies w (.know i φ) ↔ ∀ v, v ∈ N.worlds → N.rel i w v → N.Satisfies v φ := by
  rfl

/-- Satisfaction of dynamic box `[α]φ` in a temporal model. -/
theorem TemporalModel.satisfies_prog_iff {Msg : Type x}
    (N : TemporalModel World Atom Agent Msg) (w : World × Msg)
    (α : DelpProgram Agent) (φ : DelpFormula Atom Agent Msg) :
    N.Satisfies w (.prog α φ) ↔ ∀ v, v ∈ N.worlds → N.trans w v → N.Satisfies v φ := by
  rfl

/-! ### Positive Epistemic-Propositional Fragment of Theorem 2 -/

private theorem theorem2_epistemic_fragment_aux
    (M : DelpBaseModel World Atom Agent (DelpMessage Agent Text Func arity))
    (ε : DelpMessage Agent Text Func arity) (hε : ∀ s, ε ∈ M.exp s)
    (φ : DelpFormula Atom Agent (DelpMessage Agent Text Func arity))
    (hφ : φ.IsEpistemicOnly) :
    ∀ (v : World) (m : DelpMessage Agent Text Func arity), MsgEquiv m ε →
      (M.Satisfies v φ ↔ (temporalModelOfDelp M).Satisfies (v, m) φ) := by
  induction φ with
  | atom p =>
    intro v m _
    rw [DelpBaseModel.satisfies_atom_iff, TemporalModel.satisfies_atom_iff,
      mem_temporalModelOfDelp_valAtom]
  | neg φ ih =>
    intro v m hm
    rw [DelpBaseModel.satisfies_neg_iff, TemporalModel.satisfies_neg_iff]
    exact not_congr (ih ((DelpFormula.isEpistemicOnly_neg_iff φ).mp hφ) v m hm)
  | imp φ ψ ihφ ihψ =>
    intro v m hm
    have ⟨hφ', hψ'⟩ := (DelpFormula.isEpistemicOnly_imp_iff).mp hφ
    rw [DelpBaseModel.satisfies_imp_iff, TemporalModel.satisfies_imp_iff]
    exact imp_congr (ihφ hφ' v m hm) (ihψ hψ' v m hm)
  | know i φ ih =>
    intro v m hm
    have hφ' := (DelpFormula.isEpistemicOnly_know_iff i φ).mp hφ
    rw [DelpBaseModel.satisfies_know_iff, TemporalModel.satisfies_know_iff]
    constructor
    · intro hk ⟨t, m'⟩ _ hrel
      rw [temporalModelOfDelp_rel_iff] at hrel
      have hm' : MsgEquiv m' ε := msgEquiv_trans (msgEquiv_symm hrel.2) hm
      exact (ih hφ' t m' hm').mp (hk t hrel.1)
    · intro hk t hvt
      have hmem : (t, ε) ∈ (temporalModelOfDelp M).worlds := hε t
      have hrel : (temporalModelOfDelp M).rel i (v, m) (t, ε) := ⟨hvt, hm⟩
      exact (ih hφ' t ε (msgEquiv_refl ε)).mpr (hk (t, ε) hmem hrel)
  | prog α ψ =>
    exact False.elim (DelpFormula.not_isEpistemicOnly_prog α ψ hφ)
  | mesg m =>
    exact False.elim (DelpFormula.not_isEpistemicOnly_mesg m hφ)

/-- **Positive epistemic-propositional fragment of Theorem 2 (`main.tex:602-607`)**: when initial
knowledge `ε` is present in `Exp(s)` at every world `s`, satisfaction of every
epistemic-propositional formula agrees between `M, v` and `ET(M), (v, ε)`. -/
theorem theorem2_epistemic_fragment
    (M : DelpBaseModel World Atom Agent (DelpMessage Agent Text Func arity))
    (ε : DelpMessage Agent Text Func arity) (hε : ∀ s, ε ∈ M.exp s)
    (v : World) (φ : DelpFormula Atom Agent (DelpMessage Agent Text Func arity))
    (hφ : φ.IsEpistemicOnly) :
    M.Satisfies v φ ↔ (temporalModelOfDelp M).Satisfies (v, ε) φ :=
  theorem2_epistemic_fragment_aux M ε hε φ hφ v ε (msgEquiv_refl ε)

end TemporalModelAPI

/-! ### Counterexamples and Universal Refutation of Theorem 2 -/

private def initMsg : DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim :=
  .text (0 : Fin 2)

private def constClosedExp (_ : Fin 2) :
    Set (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) :=
  msgClosure ({initMsg} : Set _)

private theorem constClosedExp_spec (s : Fin 2) :
    MsgClosed (constClosedExp s) ∧ (constClosedExp s).Nonempty ∧ initMsg ∈ constClosedExp s :=
  ⟨msgClosed_msgClosure _, ⟨initMsg, subset_msgClosure _ rfl⟩, subset_msgClosure _ rfl⟩

/-- First finite S5 DELP model for the universal refutation of Theorem 2 (`valSend = Eq`). -/
def temporalCounterexampleA :
    DelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ _ _ := True
  valAtom _ := {0}
  valSend _ s t := s = t
  valRecv _ s t := s = t
  exp := constClosedExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  send_sub_rel _ _ _ _ := trivial
  recv_sub_rel _ _ _ _ := trivial

/-- Second finite S5 DELP model with identical `(rel, valAtom, exp)` to `temporalCounterexampleA`
but `valSend = ⊤` (so `V(send_i) = ~_i`). -/
def temporalCounterexampleB :
    DelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ _ _ := True
  valAtom _ := {0}
  valSend _ _ _ := True
  valRecv _ _ _ := True
  exp := constClosedExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  send_sub_rel _ _ _ _ := trivial
  recv_sub_rel _ _ _ _ := trivial

/-- `temporalCounterexampleA` and `temporalCounterexampleB` induce the **exact same** temporal
model `ET(M)` under Definition 3. -/
theorem temporalModelOfDelp_counterexample_eq :
    temporalModelOfDelp temporalCounterexampleA.toDelpBaseModel =
      temporalModelOfDelp temporalCounterexampleB.toDelpBaseModel := by
  rfl

/-- **Universal disproof of Theorem 2 (`main.tex:602-610`) under Definition 1**: because `ET(M)`
structurally forgets `V(send_i)` and `V(recv_i)`, there exists **no** satisfaction relation
`satET` on `TemporalModel` whatsoever such that `M, v ⊨ φ ↔ satET (ET(M)) (v, ε) φ` holds for
all finite S5 DELP models (even restricted to nonempty deduction-closed `Exp` containing `ε` at
every world and equivalence program relations). -/
theorem theorem2_no_temporal_satisfaction :
    ¬ (∃ satET :
          TemporalModel (Fin 2) (Fin 2) (Fin 2)
            (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) →
          Fin 2 × DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim →
          DelpFormula (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) → Prop,
        ∀ (M : DelpModel (Fin 2) (Fin 2) (Fin 2)
            (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)),
          (∀ s, MsgClosed (M.exp s) ∧ (M.exp s).Nonempty ∧ .text (0 : Fin 2) ∈ M.exp s) →
          (∀ i, Equivalence (M.valSend i) ∧ Equivalence (M.valRecv i)) →
          ∀ v φ, M.toDelpBaseModel.Satisfies v φ ↔
            satET (temporalModelOfDelp M.toDelpBaseModel) (v, .text (0 : Fin 2)) φ) := by
  rintro ⟨satET, hsat⟩
  let φ : DelpFormula (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) :=
    .prog (.send (0 : Fin 2)) (.atom (0 : Fin 2))
  have hA : temporalCounterexampleA.toDelpBaseModel.Satisfies (0 : Fin 2) φ := by
    rw [DelpBaseModel.satisfies_prog_iff]
    intro t ht
    rw [DelpBaseModel.evalProg_send] at ht
    have ht0 : t = 0 := ht.symm
    subst ht0
    rw [DelpBaseModel.satisfies_atom_iff]
    rfl
  have hEqA := hsat temporalCounterexampleA constClosedExp_spec
    (fun _ ↦ ⟨eq_equivalence, eq_equivalence⟩) (0 : Fin 2) φ
  have hEqB := hsat temporalCounterexampleB constClosedExp_spec
    (fun _ ↦ ⟨⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
      ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩) (0 : Fin 2) φ
  have hET : satET (temporalModelOfDelp temporalCounterexampleB.toDelpBaseModel)
      (0, .text (0 : Fin 2)) φ := by
    rw [← temporalModelOfDelp_counterexample_eq]
    exact hEqA.mp hA
  have hB := hEqB.mpr hET
  have h1 := (DelpBaseModel.satisfies_prog_iff _ _ _ _).mp hB (1 : Fin 2)
    ((DelpBaseModel.evalProg_send _ _ _ _).mpr trivial)
  rw [DelpBaseModel.satisfies_atom_iff] at h1
  exact (by decide : (1 : Fin 2) ≠ 0) h1

/-- First repaired DELP model for the universal refutation of Theorem 2 (`rel = Eq`,
`valSend = Eq`). -/
def temporalRepairedA :
    RepairedDelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ s t := s = t
  valAtom _ := {0}
  valSend _ s t := s = t
  valRecv _ _ _ := True
  exp := constClosedExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := eq_equivalence
  rel_sub_send _ _ _ h := h
  rel_sub_recv _ _ _ _ := trivial

/-- Second repaired DELP model with identical `(rel, valAtom, exp)` to `temporalRepairedA`
but `valSend = ⊤`. -/
def temporalRepairedB :
    RepairedDelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ s t := s = t
  valAtom _ := {0}
  valSend _ _ _ := True
  valRecv _ _ _ := True
  exp := constClosedExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := eq_equivalence
  rel_sub_send _ _ _ _ := trivial
  rel_sub_recv _ _ _ _ := trivial

/-- **Universal disproof of Theorem 2 under `RepairedDelpModel`**: even after reversing
Definition 1 item 5 to `~_i ⊆ V(send_i), V(recv_i)`, `ET(M)` still forgets `V(send_i)` and
cannot represent `[send_i] p`. -/
theorem theorem2_no_temporal_satisfaction_repaired :
    ¬ (∃ satET :
          TemporalModel (Fin 2) (Fin 2) (Fin 2)
            (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) →
          Fin 2 × DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim →
          DelpFormula (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) → Prop,
        ∀ (M : RepairedDelpModel (Fin 2) (Fin 2) (Fin 2)
            (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)),
          (∀ s, MsgClosed (M.exp s) ∧ (M.exp s).Nonempty ∧ .text (0 : Fin 2) ∈ M.exp s) →
          ∀ v φ, M.toDelpBaseModel.Satisfies v φ ↔
            satET (temporalModelOfDelp M.toDelpBaseModel) (v, .text (0 : Fin 2)) φ) := by
  rintro ⟨satET, hsat⟩
  let φ : DelpFormula (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) :=
    .prog (.send (0 : Fin 2)) (.atom (0 : Fin 2))
  have hA : temporalRepairedA.toDelpBaseModel.Satisfies (0 : Fin 2) φ := by
    rw [DelpBaseModel.satisfies_prog_iff]
    intro t ht
    rw [DelpBaseModel.evalProg_send] at ht
    have ht0 : t = 0 := ht.symm
    subst ht0
    rw [DelpBaseModel.satisfies_atom_iff]
    rfl
  have hEqA := hsat temporalRepairedA constClosedExp_spec (0 : Fin 2) φ
  have hEqB := hsat temporalRepairedB constClosedExp_spec (0 : Fin 2) φ
  have hEqET : temporalModelOfDelp temporalRepairedA.toDelpBaseModel =
      temporalModelOfDelp temporalRepairedB.toDelpBaseModel := rfl
  have hB : temporalRepairedB.toDelpBaseModel.Satisfies (0 : Fin 2) φ := by
    apply hEqB.mpr
    rw [← hEqET]
    exact hEqA.mp hA
  have h1 := (DelpBaseModel.satisfies_prog_iff _ _ _ _).mp hB (1 : Fin 2)
    ((DelpBaseModel.evalProg_send _ _ _ _).mpr trivial)
  rw [DelpBaseModel.satisfies_atom_iff] at h1
  exact (by decide : (1 : Fin 2) ≠ 0) h1

/-- **Concrete refutation of Theorem 2 (`TemporalModel.Satisfies`)**: even on a single finite S5
DELP model where `V(send_i) = V(recv_i) = ~_i` (satisfying both Definition 1 and
`RepairedDelpModel`), `temporalCounterexampleB, 0 ⊭ [send_0] p` whereas
`ET(temporalCounterexampleB), (0, ε) ⊨ [send_0] p` because `→` never changes the world `0`. -/
theorem theorem2_concrete_false :
    ¬ (temporalCounterexampleB.toDelpBaseModel.Satisfies (0 : Fin 2)
        (.prog (.send (0 : Fin 2)) (.atom (0 : Fin 2))) ↔
      (temporalModelOfDelp temporalCounterexampleB.toDelpBaseModel).Satisfies
        ((0 : Fin 2), .text (0 : Fin 2)) (.prog (.send (0 : Fin 2)) (.atom (0 : Fin 2)))) := by
  intro hiff
  have hET : (temporalModelOfDelp temporalCounterexampleB.toDelpBaseModel).Satisfies
      ((0 : Fin 2), initMsg) (.prog (.send (0 : Fin 2)) (.atom (0 : Fin 2))) := by
    rw [TemporalModel.satisfies_prog_iff]
    intro v _ htr
    rw [temporalModelOfDelp_trans_iff] at htr
    rw [TemporalModel.satisfies_atom_iff, mem_temporalModelOfDelp_valAtom]
    exact htr.1.symm
  have hM := hiff.mpr hET
  have h1 := (DelpBaseModel.satisfies_prog_iff _ _ _ _).mp hM (1 : Fin 2)
    ((DelpBaseModel.evalProg_send _ _ _ _).mpr trivial)
  rw [DelpBaseModel.satisfies_atom_iff] at h1
  exact (by decide : (1 : Fin 2) ≠ 0) h1

/-- Concrete finite S5 DELP model showing that even on the epistemic-propositional formula
`K_0 p`, Theorem 2 fails unless the initial knowledge `ε` belongs to `Exp(s)` at every
`~_0`-accessible world `s`. -/
def temporalMissingInitModel :
    DelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ _ _ := True
  valAtom _ := {0}
  valSend _ s t := s = t
  valRecv _ s t := s = t
  exp s :=
    if s = 0 then
      msgClosure ({.text (1 : Fin 2)} : Set _)
    else
      msgClosure ({.text (0 : Fin 2)} : Set _)
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  send_sub_rel _ _ _ _ := trivial
  recv_sub_rel _ _ _ _ := trivial

/-- Without `∀ s, ε ∈ M.exp s`, Theorem 2 already fails on the pure epistemic formula `K_0 p`. -/
theorem theorem2_epistemic_needs_initial_knowledge :
    (DelpMessage.text (1 : Fin 2) : DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) ∈
      temporalMissingInitModel.exp (0 : Fin 2) ∧
    ¬ (temporalMissingInitModel.toDelpBaseModel.Satisfies (0 : Fin 2)
        (.know (0 : Fin 2) (.atom (0 : Fin 2))) ↔
      (temporalModelOfDelp temporalMissingInitModel.toDelpBaseModel).Satisfies
        ((0 : Fin 2), .text (1 : Fin 2)) (.know (0 : Fin 2) (.atom (0 : Fin 2)))) := by
  refine ⟨subset_msgClosure _ rfl, ?_⟩
  intro hiff
  have hET : (temporalModelOfDelp temporalMissingInitModel.toDelpBaseModel).Satisfies
      ((0 : Fin 2), .text (1 : Fin 2)) (.know (0 : Fin 2) (.atom (0 : Fin 2))) := by
    rw [TemporalModel.satisfies_know_iff]
    intro ⟨t, m'⟩ hmem hrel
    rw [mem_temporalModelOfDelp_worlds] at hmem
    rw [temporalModelOfDelp_rel_iff] at hrel
    rw [TemporalModel.satisfies_atom_iff, mem_temporalModelOfDelp_valAtom]
    fin_cases t
    · rfl
    · exfalso
      have hm'1 : MsgDerives ({.text (0 : Fin 2)} :
          Set (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)) m' := by
        simpa [temporalMissingInitModel, mem_msgClosure_iff] using hmem
      have h1 : MsgDerives ({.text (0 : Fin 2)} :
          Set (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)) (.text (1 : Fin 2)) :=
        (msgEquiv_iff.mp hrel.2).2.cut
          (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hm'1)
      exact not_msgDerives_text_of_ne (by decide : (0 : Fin 2) ≠ 1) h1
  have hM := hiff.mpr hET
  have h1 := (DelpBaseModel.satisfies_know_iff _ _ _ _).mp hM (1 : Fin 2) trivial
  rw [DelpBaseModel.satisfies_atom_iff] at h1
  exact (by decide : (1 : Fin 2) ≠ 0) h1

end Papers.arxiv_2109_05599
