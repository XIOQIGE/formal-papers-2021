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

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2109_05599.Semantics

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# DELP Bisimilarity and Theorem 1 (Bisimilarity Invariance)

This module formalizes **Definition 4** (`main.tex:579-591`) and **Theorem 1**
(`main.tex:593-599`) of `arXiv:2109.05599`, reusing `Cslib.LTS` and `Cslib.LTS.IsBisimulation`
for the Zig/Zag back-and-forth clauses.

## Formalization notes on Definition 4 and Theorem 1

Definition 4 (`main.tex:579-591`) requires Propositional invariance, Observation invariance, and
epistemic Zig/Zag (`~_i`), but omits Zig/Zag for the program relations `V(send_i)` and
`V(recv_i)`. Consequently:

1. Direction `(ii) → (i)` of literal Theorem 1 **holds** for all finite S5 DELP models
   (`theorem1_literal_backward`).
2. Direction `(i) → (ii)` of literal Theorem 1 is **false** under Definition 4 (both for literal
   `DelpModel` and for `RepairedDelpModel`), because two Definition-4 bisimilar states can have
   different `V(send_i)` relations and hence disagree on `[send_i] p`
   (`theorem1_literal_forward_false` and `theorem1_literal_forward_false_repaired`).
3. Extending Definition 4 with atomic program Zig/Zag for `V(send_i)` and `V(recv_i)`
   (`IsDelpProgramBisimulation`, via `Cslib.LTS.IsBisimulation` on `DelpBaseModel.fullLTS`)
   lifts to all compound programs `∪`, `;`, `*` and yields the full biconditional
   **Theorem 1** (`theorem1_repaired_bisimilarity_invariance` and
   `theorem1_repaired_delpModel_invariance`).

## Main definitions

- `Papers.arxiv_2109_05599.DelpBaseModel.epistemicLTS`: epistemic `Cslib.LTS` of a DELP model.
- `Papers.arxiv_2109_05599.DelpActionLabel` and `DelpBaseModel.fullLTS`: full epistemic +
  protocol-action `Cslib.LTS` of a DELP model.
- `Papers.arxiv_2109_05599.IsDelpBisimulation` and `DelpBisimilar`: literal Definition 4.
- `Papers.arxiv_2109_05599.IsDelpProgramBisimulation` and `DelpProgramBisimilar`: repaired
  bisimilarity including atomic program Zig/Zag.
- `Papers.arxiv_2109_05599.ModalEquiv`: DELP modal equivalence of two pointed states.

## Main results

- `Papers.arxiv_2109_05599.theorem1_literal_forward_false`: refutation of literal `(i) → (ii)`.
- `Papers.arxiv_2109_05599.theorem1_literal_backward`: proof of literal `(ii) → (i)`.
- `Papers.arxiv_2109_05599.theorem1_repaired_bisimilarity_invariance`: full `(i) ↔ (ii)`
  invariance theorem for finite DELP models under `DelpProgramBisimilar`.
-/

public section

namespace Papers.arxiv_2109_05599

universe u₁ u₂ v w x

/-- Transition labels for the full DELP labelled transition system: epistemic accessibility `~_i`,
atomic send `V(send_i)`, and atomic receive `V(recv_i)`. -/
inductive DelpActionLabel (Agent : Type w) : Type w where
  /-- Epistemic indistinguishability transition `~_i`. -/
  | know : Agent → DelpActionLabel Agent
  /-- Atomic send transition `V(send_i)`. -/
  | send : Agent → DelpActionLabel Agent
  /-- Atomic receive transition `V(recv_i)`. -/
  | recv : Agent → DelpActionLabel Agent

namespace DelpBaseModel

variable {World : Type u₁} {Atom : Type v} {Agent : Type w} {Msg : Type x}

/-- Epistemic `Cslib.LTS` induced by the accessibility relations `~_i` of a DELP model. -/
def epistemicLTS (M : DelpBaseModel World Atom Agent Msg) : Cslib.LTS World Agent where
  Tr s i t := M.rel i s t

/-- Full `Cslib.LTS` induced by `~_i`, `V(send_i)`, and `V(recv_i)` of a DELP model. -/
def fullLTS (M : DelpBaseModel World Atom Agent Msg) :
    Cslib.LTS World (DelpActionLabel Agent) where
  Tr s a t :=
    match a with
    | .know i => M.rel i s t
    | .send i => M.valSend i s t
    | .recv i => M.valRecv i s t

/-- Transition characterization for `epistemicLTS`. -/
@[simp]
theorem epistemicLTS_tr (M : DelpBaseModel World Atom Agent Msg) (s t : World) (i : Agent) :
    M.epistemicLTS.Tr s i t ↔ M.rel i s t := by
  rfl

/-- Epistemic transition characterization for `fullLTS`. -/
@[simp]
theorem fullLTS_tr_know (M : DelpBaseModel World Atom Agent Msg) (s t : World) (i : Agent) :
    M.fullLTS.Tr s (.know i) t ↔ M.rel i s t := by
  rfl

/-- Send transition characterization for `fullLTS`. -/
@[simp]
theorem fullLTS_tr_send (M : DelpBaseModel World Atom Agent Msg) (s t : World) (i : Agent) :
    M.fullLTS.Tr s (.send i) t ↔ M.valSend i s t := by
  rfl

/-- Receive transition characterization for `fullLTS`. -/
@[simp]
theorem fullLTS_tr_recv (M : DelpBaseModel World Atom Agent Msg) (s t : World) (i : Agent) :
    M.fullLTS.Tr s (.recv i) t ↔ M.valRecv i s t := by
  rfl

end DelpBaseModel

section BisimulationDefs

variable {W₁ : Type u₁} {W₂ : Type u₂} {Atom : Type v} {Agent : Type w} {Msg : Type x}

/-- **Definition 4 (`main.tex:579-591`)**: Literal DELP bisimulation between `M` and `N`:
propositional invariance, observation invariance (`Exp`), and epistemic Zig/Zag via
`Cslib.LTS.IsBisimulation`. -/
structure IsDelpBisimulation (M : DelpBaseModel W₁ Atom Agent Msg)
    (N : DelpBaseModel W₂ Atom Agent Msg) (ρ : W₁ → W₂ → Prop) : Prop where
  /-- Propositional invariance: `V(v) = V'(v')`. -/
  prop_inv : ∀ ⦃v v'⦄, ρ v v' → ∀ p, v ∈ M.valAtom p ↔ v' ∈ N.valAtom p
  /-- Observation invariance: `Exp(v) = Exp'(v')`. -/
  obs_inv : ∀ ⦃v v'⦄, ρ v v' → M.exp v = N.exp v'
  /-- Epistemic Zig and Zag conditions (`Cslib.LTS.IsBisimulation`). -/
  epistemic_bisim : Cslib.LTS.IsBisimulation M.epistemicLTS N.epistemicLTS ρ

/-- Two pointed DELP states are bisimilar per literal Definition 4 (`M, v ↔ N, v'`). -/
def DelpBisimilar (M : DelpBaseModel W₁ Atom Agent Msg)
    (N : DelpBaseModel W₂ Atom Agent Msg) (v : W₁) (v' : W₂) : Prop :=
  ∃ ρ, ρ v v' ∧ IsDelpBisimulation M N ρ

/-- **Repaired Definition 4**: DELP program bisimulation between `M` and `N`, extending literal
Definition 4 with Zig and Zag for the atomic program relations `V(send_i)` and `V(recv_i)`
via `Cslib.LTS.IsBisimulation` on `fullLTS`. -/
structure IsDelpProgramBisimulation (M : DelpBaseModel W₁ Atom Agent Msg)
    (N : DelpBaseModel W₂ Atom Agent Msg) (ρ : W₁ → W₂ → Prop) : Prop where
  /-- Propositional invariance: `V(v) = V'(v')`. -/
  prop_inv : ∀ ⦃v v'⦄, ρ v v' → ∀ p, v ∈ M.valAtom p ↔ v' ∈ N.valAtom p
  /-- Observation invariance: `Exp(v) = Exp'(v')`. -/
  obs_inv : ∀ ⦃v v'⦄, ρ v v' → M.exp v = N.exp v'
  /-- Full Zig and Zag for `~_i`, `V(send_i)`, and `V(recv_i)`. -/
  full_bisim : Cslib.LTS.IsBisimulation M.fullLTS N.fullLTS ρ

/-- Two pointed DELP states are program-bisimilar (`M, v ↔_prog N, v'`). -/
def DelpProgramBisimilar (M : DelpBaseModel W₁ Atom Agent Msg)
    (N : DelpBaseModel W₂ Atom Agent Msg) (v : W₁) (v' : W₂) : Prop :=
  ∃ ρ, ρ v v' ∧ IsDelpProgramBisimulation M N ρ

/-- Every program bisimulation is in particular a literal Definition 4 bisimulation. -/
theorem IsDelpProgramBisimulation.toDelpBisimulation
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    {ρ : W₁ → W₂ → Prop} (h : IsDelpProgramBisimulation M N ρ) :
    IsDelpBisimulation M N ρ where
  prop_inv := h.prop_inv
  obs_inv := h.obs_inv
  epistemic_bisim _ _ hρ i := h.full_bisim hρ (.know i)

/-- Modal equivalence of two pointed DELP states over all DELP formulas. -/
def ModalEquiv (M : DelpBaseModel W₁ Atom Agent Msg)
    (N : DelpBaseModel W₂ Atom Agent Msg) (v : W₁) (v' : W₂) : Prop :=
  ∀ φ : DelpFormula Atom Agent Msg, M.Satisfies v φ ↔ N.Satisfies v' φ

/-! ### Lifting program bisimulations to compound programs (`∪`, `;`, `*`) -/

/-- Forward Zig property for all compound programs `α` under `IsDelpProgramBisimulation`. -/
theorem IsDelpProgramBisimulation.evalProg_zig
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    {ρ : W₁ → W₂ → Prop} (h : IsDelpProgramBisimulation M N ρ)
    (α : DelpProgram Agent) :
    ∀ ⦃v v' w⦄, ρ v v' → M.evalProg α v w → ∃ w', N.evalProg α v' w' ∧ ρ w w' := by
  induction α with
  | send i =>
    intro v v' w hρ htr
    rw [DelpBaseModel.evalProg_send] at htr
    obtain ⟨w', hw', hρ'⟩ := h.full_bisim.follow_fst hρ ((M.fullLTS_tr_send v w i).mpr htr)
    exact ⟨w', (DelpBaseModel.evalProg_send N i v' w').mpr ((N.fullLTS_tr_send v' w' i).mp hw'),
      hρ'⟩
  | recv i =>
    intro v v' w hρ htr
    rw [DelpBaseModel.evalProg_recv] at htr
    obtain ⟨w', hw', hρ'⟩ := h.full_bisim.follow_fst hρ ((M.fullLTS_tr_recv v w i).mpr htr)
    exact ⟨w', (DelpBaseModel.evalProg_recv N i v' w').mpr ((N.fullLTS_tr_recv v' w' i).mp hw'),
      hρ'⟩
  | union α β ihα ihβ =>
    intro v v' w hρ htr
    rw [DelpBaseModel.evalProg_union_iff] at htr
    rcases htr with hα | hβ
    · obtain ⟨w', hw', hρ'⟩ := ihα hρ hα
      exact ⟨w', (DelpBaseModel.evalProg_union_iff N α β v' w').mpr (Or.inl hw'), hρ'⟩
    · obtain ⟨w', hw', hρ'⟩ := ihβ hρ hβ
      exact ⟨w', (DelpBaseModel.evalProg_union_iff N α β v' w').mpr (Or.inr hw'), hρ'⟩
  | seq α β ihα ihβ =>
    intro v v' w hρ htr
    rw [DelpBaseModel.evalProg_seq_iff] at htr
    obtain ⟨u, hu₁, hu₂⟩ := htr
    obtain ⟨u', hu₁', hρu⟩ := ihα hρ hu₁
    obtain ⟨w', hw', hρw⟩ := ihβ hρu hu₂
    exact ⟨w', (DelpBaseModel.evalProg_seq_iff N α β v' w').mpr ⟨u', hu₁', hw'⟩, hρw⟩
  | star α ihα =>
    intro v v' w hρ htr
    rw [DelpBaseModel.evalProg_star_iff] at htr
    induction htr generalizing v' with
    | refl =>
      exact ⟨v', (DelpBaseModel.evalProg_star_iff N α v' v').mpr Relation.ReflTransGen.refl, hρ⟩
    | tail _ hstep ih =>
      obtain ⟨u', hu', hρu⟩ := ih hρ
      rw [DelpBaseModel.evalProg_star_iff] at hu'
      obtain ⟨w', hw', hρw⟩ := ihα hρu hstep
      exact ⟨w',
        (DelpBaseModel.evalProg_star_iff N α v' w').mpr (Relation.ReflTransGen.tail hu' hw'), hρw⟩

/-- Backward Zag property for all compound programs `α` under `IsDelpProgramBisimulation`. -/
theorem IsDelpProgramBisimulation.evalProg_zag
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    {ρ : W₁ → W₂ → Prop} (h : IsDelpProgramBisimulation M N ρ)
    (α : DelpProgram Agent) :
    ∀ ⦃v v' w'⦄, ρ v v' → N.evalProg α v' w' → ∃ w, M.evalProg α v w ∧ ρ w w' := by
  induction α with
  | send i =>
    intro v v' w' hρ htr
    rw [DelpBaseModel.evalProg_send] at htr
    obtain ⟨w, hw, hρ'⟩ := h.full_bisim.follow_snd hρ ((N.fullLTS_tr_send v' w' i).mpr htr)
    exact ⟨w, (DelpBaseModel.evalProg_send M i v w).mpr ((M.fullLTS_tr_send v w i).mp hw), hρ'⟩
  | recv i =>
    intro v v' w' hρ htr
    rw [DelpBaseModel.evalProg_recv] at htr
    obtain ⟨w, hw, hρ'⟩ := h.full_bisim.follow_snd hρ ((N.fullLTS_tr_recv v' w' i).mpr htr)
    exact ⟨w, (DelpBaseModel.evalProg_recv M i v w).mpr ((M.fullLTS_tr_recv v w i).mp hw), hρ'⟩
  | union α β ihα ihβ =>
    intro v v' w' hρ htr
    rw [DelpBaseModel.evalProg_union_iff] at htr
    rcases htr with hα | hβ
    · obtain ⟨w, hw, hρ'⟩ := ihα hρ hα
      exact ⟨w, (DelpBaseModel.evalProg_union_iff M α β v w).mpr (Or.inl hw), hρ'⟩
    · obtain ⟨w, hw, hρ'⟩ := ihβ hρ hβ
      exact ⟨w, (DelpBaseModel.evalProg_union_iff M α β v w).mpr (Or.inr hw), hρ'⟩
  | seq α β ihα ihβ =>
    intro v v' w' hρ htr
    rw [DelpBaseModel.evalProg_seq_iff] at htr
    obtain ⟨u', hu₁', hu₂'⟩ := htr
    obtain ⟨u, hu₁, hρu⟩ := ihα hρ hu₁'
    obtain ⟨w, hw, hρw⟩ := ihβ hρu hu₂'
    exact ⟨w, (DelpBaseModel.evalProg_seq_iff M α β v w).mpr ⟨u, hu₁, hw⟩, hρw⟩
  | star α ihα =>
    intro v v' w' hρ htr
    rw [DelpBaseModel.evalProg_star_iff] at htr
    induction htr generalizing v with
    | refl =>
      exact ⟨v, (DelpBaseModel.evalProg_star_iff M α v v).mpr Relation.ReflTransGen.refl, hρ⟩
    | tail _ hstep ih =>
      obtain ⟨u, hu, hρu⟩ := ih hρ
      rw [DelpBaseModel.evalProg_star_iff] at hu
      obtain ⟨w, hw, hρw⟩ := ihα hρu hstep
      exact ⟨w,
        (DelpBaseModel.evalProg_star_iff M α v w).mpr (Relation.ReflTransGen.tail hu hw), hρw⟩

/-- **Repaired Theorem 1, forward direction `(i) → (ii)`**: any DELP program bisimulation
preserves satisfaction of all DELP formulas (including `K_i`, `@μ`, and compound programs
`∪`, `;`, `*`). -/
theorem IsDelpProgramBisimulation.satisfies_iff
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    {ρ : W₁ → W₂ → Prop} (h : IsDelpProgramBisimulation M N ρ)
    (φ : DelpFormula Atom Agent Msg) :
    ∀ ⦃v v'⦄, ρ v v' → (M.Satisfies v φ ↔ N.Satisfies v' φ) := by
  induction φ with
  | atom p =>
    intro v v' hρ
    rw [DelpBaseModel.satisfies_atom_iff, DelpBaseModel.satisfies_atom_iff]
    exact h.prop_inv hρ p
  | neg φ ih =>
    intro v v' hρ
    rw [DelpBaseModel.satisfies_neg_iff, DelpBaseModel.satisfies_neg_iff]
    exact not_congr (ih hρ)
  | imp φ ψ ihφ ihψ =>
    intro v v' hρ
    rw [DelpBaseModel.satisfies_imp_iff, DelpBaseModel.satisfies_imp_iff]
    exact imp_congr (ihφ hρ) (ihψ hρ)
  | know i φ ih =>
    intro v v' hρ
    rw [DelpBaseModel.satisfies_know_iff, DelpBaseModel.satisfies_know_iff]
    constructor
    · intro hk w' htr'
      obtain ⟨w, htr, hρw⟩ := h.full_bisim.follow_snd hρ ((N.fullLTS_tr_know v' w' i).mpr htr')
      exact (ih hρw).mp (hk w ((M.fullLTS_tr_know v w i).mp htr))
    · intro hk w htr
      obtain ⟨w', htr', hρw⟩ := h.full_bisim.follow_fst hρ ((M.fullLTS_tr_know v w i).mpr htr)
      exact (ih hρw).mpr (hk w' ((N.fullLTS_tr_know v' w' i).mp htr'))
  | prog α φ ih =>
    intro v v' hρ
    rw [DelpBaseModel.satisfies_prog_iff, DelpBaseModel.satisfies_prog_iff]
    constructor
    · intro hp w' htr'
      obtain ⟨w, htr, hρw⟩ := h.evalProg_zag α hρ htr'
      exact (ih hρw).mp (hp w htr)
    · intro hp w htr
      obtain ⟨w', htr', hρw⟩ := h.evalProg_zig α hρ htr
      exact (ih hρw).mpr (hp w' htr')
  | mesg m =>
    intro v v' hρ
    simp only [DelpBaseModel.satisfies_mesg_iff, h.obs_inv hρ]

/-- Program-bisimilar states are modally equivalent over all DELP formulas. -/
theorem delpProgramBisimilar_imp_modalEquiv
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    {v : W₁} {v' : W₂} (h : DelpProgramBisimilar M N v v') :
    ModalEquiv M N v v' := by
  obtain ⟨ρ, hρ, hbisim⟩ := h
  exact fun φ ↦ hbisim.satisfies_iff φ hρ

/-! ### Hennessy–Milner backward direction `(ii) → (i)` on finite models -/

private theorem separating_formula_of_not_modalEquiv
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    {w : W₁} {w' : W₂} (hne : ¬ ModalEquiv M N w w') :
    ∃ φ : DelpFormula Atom Agent Msg, M.Satisfies w φ ∧ ¬ N.Satisfies w' φ := by
  classical
  have h : ∃ φ, ¬ (M.Satisfies w φ ↔ N.Satisfies w' φ) := by
    by_contra hall
    push Not at hall
    exact hne hall
  obtain ⟨φ, hφ⟩ := h
  by_cases hw : M.Satisfies w φ
  · exact ⟨φ, hw, fun hw' ↦ hφ ⟨fun _ ↦ hw', fun _ ↦ hw⟩⟩
  · have hw' : N.Satisfies w' φ := by
      by_contra hnw'
      exact hφ ⟨fun h ↦ (hw h).elim, fun h ↦ (hnw' h).elim⟩
    exact ⟨.neg φ, (DelpBaseModel.satisfies_neg_iff M w φ).mpr hw,
      fun h ↦ (DelpBaseModel.satisfies_neg_iff N w' φ).mp h hw'⟩

private theorem modalEquiv_box_zig
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    [Finite W₂]
    (box : DelpFormula Atom Agent Msg → DelpFormula Atom Agent Msg)
    (R₁ : W₁ → W₁ → Prop) (R₂ : W₂ → W₂ → Prop)
    (hbox₁ : ∀ s φ, M.Satisfies s (box φ) ↔ ∀ t, R₁ s t → M.Satisfies t φ)
    (hbox₂ : ∀ s' φ, N.Satisfies s' (box φ) ↔ ∀ t', R₂ s' t' → N.Satisfies t' φ)
    {v : W₁} {v' : W₂} (heq : ModalEquiv M N v v')
    (hbase : (∃ w', R₂ v' w') ∨ Nonempty (DelpFormula Atom Agent Msg))
    {w : W₁} (hvw : R₁ v w) :
    ∃ w', R₂ v' w' ∧ ModalEquiv M N w w' := by
  classical
  by_contra hnone
  push Not at hnone
  have : Fintype W₂ := Fintype.ofFinite W₂
  let succs : Finset W₂ := Finset.univ.filter (fun w' ↦ R₂ v' w')
  have hsep : ∀ w' ∈ succs, ∃ φ, M.Satisfies w φ ∧ ¬ N.Satisfies w' φ := by
    intro w' hw'
    exact separating_formula_of_not_modalEquiv (hnone w' (Finset.mem_filter.mp hw').2)
  have hexBase : Nonempty (DelpFormula Atom Agent Msg) := by
    rcases hbase with ⟨w', hw'⟩ | hb
    · obtain ⟨φ, _, _⟩ := hsep w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩)
      exact ⟨φ⟩
    · exact hb
  obtain ⟨base⟩ := hexBase
  let chooseSep : W₂ → DelpFormula Atom Agent Msg :=
    fun w' ↦ if hw' : w' ∈ succs then (hsep w' hw').choose else base
  let fs : List (DelpFormula Atom Agent Msg) := succs.toList.map chooseSep
  let ψ : DelpFormula Atom Agent Msg := DelpFormula.conjList base fs
  have hwψ : M.Satisfies w ψ := by
    rw [DelpBaseModel.satisfies_conjList_iff]
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨w', hw'mem, rfl⟩ := hφ
    have hw's : w' ∈ succs := Finset.mem_toList.mp hw'mem
    simp only [chooseSep, dite_eq_left_of_eq_true (eq_true hw's)]
    exact (hsep w' hw's).choose_spec.1
  have hv'box : N.Satisfies v' (box (.neg ψ)) := by
    rw [hbox₂]
    intro w' htr'
    rw [DelpBaseModel.satisfies_neg_iff]
    intro hw'ψ
    have hw's : w' ∈ succs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr'⟩
    have hmem : chooseSep w' ∈ fs :=
      List.mem_map.mpr ⟨w', Finset.mem_toList.mpr hw's, rfl⟩
    have hsat := (DelpBaseModel.satisfies_conjList_iff N w' base fs).mp hw'ψ _ hmem
    simp only [chooseSep, dite_eq_left_of_eq_true (eq_true hw's)] at hsat
    exact (hsep w' hw's).choose_spec.2 hsat
  have hvbox : M.Satisfies v (box (.neg ψ)) := (heq (box (.neg ψ))).mpr hv'box
  exact (DelpBaseModel.satisfies_neg_iff M w ψ).mp ((hbox₁ v (.neg ψ)).mp hvbox w hvw) hwψ

private theorem modalEquiv_symm
    {M : DelpBaseModel W₁ Atom Agent Msg} {N : DelpBaseModel W₂ Atom Agent Msg}
    {v : W₁} {v' : W₂} (h : ModalEquiv M N v v') : ModalEquiv N M v' v :=
  fun φ ↦ (h φ).symm

/-- **Literal Theorem 1, backward direction `(ii) → (i)` (`main.tex:593-599`)**: for any two
finite S5 DELP models (Definition 1), modal equivalence over all DELP formulas implies
literal Definition 4 bisimilarity. -/
theorem theorem1_literal_backward
    (M : DelpModel W₁ Atom Agent Msg) (N : DelpModel W₂ Atom Agent Msg)
    {v : W₁} {v' : W₂} (heq : ModalEquiv M.toDelpBaseModel N.toDelpBaseModel v v') :
    DelpBisimilar M.toDelpBaseModel N.toDelpBaseModel v v' := by
  have : Finite W₁ := M.finite_world
  have : Finite W₂ := N.finite_world
  refine ⟨ModalEquiv M.toDelpBaseModel N.toDelpBaseModel, heq, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s s' hs p
    simpa only [DelpBaseModel.satisfies_atom_iff] using hs (.atom p)
  · intro s s' hs
    ext m
    simpa only [DelpBaseModel.satisfies_mesg_iff] using hs (.mesg m)
  · intro s s' hs i
    refine ⟨?_, ?_⟩
    · intro w htr
      exact modalEquiv_box_zig (.know i) (M.rel i) (N.rel i)
        (fun u φ ↦ M.toDelpBaseModel.satisfies_know_iff u i φ)
        (fun u' φ ↦ N.toDelpBaseModel.satisfies_know_iff u' i φ)
        hs (Or.inl ⟨s', (N.rel_equiv i).refl s'⟩) htr
    · intro w' htr'
      obtain ⟨w, htr, hmw⟩ := modalEquiv_box_zig (.know i) (N.rel i) (M.rel i)
        (fun u' φ ↦ N.toDelpBaseModel.satisfies_know_iff u' i φ)
        (fun u φ ↦ M.toDelpBaseModel.satisfies_know_iff u i φ)
        (modalEquiv_symm hs) (Or.inl ⟨s, (M.rel_equiv i).refl s⟩) htr'
      exact ⟨w, htr, modalEquiv_symm hmw⟩

/-- On finite DELP base models with a nonempty formula language, modal equivalence is a
program bisimulation (Hennessy–Milner property for DELP). -/
theorem modalEquiv_isDelpProgramBisimulation
    (M : DelpBaseModel W₁ Atom Agent Msg) (N : DelpBaseModel W₂ Atom Agent Msg)
    [Finite W₁] [Finite W₂] [Nonempty (DelpFormula Atom Agent Msg)] :
    IsDelpProgramBisimulation M N (ModalEquiv M N) := by
  refine ⟨fun _ _ hs p ↦ by simpa only [DelpBaseModel.satisfies_atom_iff] using hs (.atom p),
    fun _ _ hs ↦ Set.ext (fun m ↦ by
      simpa only [DelpBaseModel.satisfies_mesg_iff] using hs (.mesg m)),
    ?_⟩
  intro s s' hs a
  cases a with
  | know i =>
    refine ⟨?_, ?_⟩
    · intro w htr
      exact modalEquiv_box_zig (.know i) (M.rel i) (N.rel i)
        (fun u φ ↦ M.satisfies_know_iff u i φ) (fun u' φ ↦ N.satisfies_know_iff u' i φ)
        hs (Or.inr inferInstance) htr
    · intro w' htr'
      obtain ⟨w, htr, hmw⟩ := modalEquiv_box_zig (.know i) (N.rel i) (M.rel i)
        (fun u' φ ↦ N.satisfies_know_iff u' i φ) (fun u φ ↦ M.satisfies_know_iff u i φ)
        (modalEquiv_symm hs) (Or.inr inferInstance) htr'
      exact ⟨w, htr, modalEquiv_symm hmw⟩
  | send i =>
    refine ⟨?_, ?_⟩
    · intro w htr
      exact modalEquiv_box_zig (.prog (.send i)) (M.valSend i) (N.valSend i)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using M.satisfies_prog_iff u (.send i) φ)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using N.satisfies_prog_iff u' (.send i) φ)
        hs (Or.inr inferInstance) htr
    · intro w' htr'
      obtain ⟨w, htr, hmw⟩ := modalEquiv_box_zig (.prog (.send i)) (N.valSend i) (M.valSend i)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using N.satisfies_prog_iff u' (.send i) φ)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using M.satisfies_prog_iff u (.send i) φ)
        (modalEquiv_symm hs) (Or.inr inferInstance) htr'
      exact ⟨w, htr, modalEquiv_symm hmw⟩
  | recv i =>
    refine ⟨?_, ?_⟩
    · intro w htr
      exact modalEquiv_box_zig (.prog (.recv i)) (M.valRecv i) (N.valRecv i)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using M.satisfies_prog_iff u (.recv i) φ)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using N.satisfies_prog_iff u' (.recv i) φ)
        hs (Or.inr inferInstance) htr
    · intro w' htr'
      obtain ⟨w, htr, hmw⟩ := modalEquiv_box_zig (.prog (.recv i)) (N.valRecv i) (M.valRecv i)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using N.satisfies_prog_iff u' (.recv i) φ)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using M.satisfies_prog_iff u (.recv i) φ)
        (modalEquiv_symm hs) (Or.inr inferInstance) htr'
      exact ⟨w, htr, modalEquiv_symm hmw⟩

/-- **Repaired Theorem 1 (Bisimilarity invariance, `main.tex:593-599`)**: for finite DELP models
over a nonempty formula language, program bisimilarity is equivalent to modal equivalence over
all DELP formulas. -/
theorem theorem1_repaired_bisimilarity_invariance
    (M : DelpBaseModel W₁ Atom Agent Msg) (N : DelpBaseModel W₂ Atom Agent Msg)
    [Finite W₁] [Finite W₂] [Nonempty (DelpFormula Atom Agent Msg)]
    (v : W₁) (v' : W₂) :
    DelpProgramBisimilar M N v v' ↔ ModalEquiv M N v v' :=
  ⟨delpProgramBisimilar_imp_modalEquiv,
    fun heq ↦ ⟨ModalEquiv M N, heq, modalEquiv_isDelpProgramBisimulation M N⟩⟩

/-- **Repaired Theorem 1 on `RepairedDelpModel`**: because `~_i ⊆ V(send_i), V(recv_i)` and
`~_i` is reflexive, every modality is serial and no nonemptiness assumption on `Atom`/`Msg` is
needed for the full biconditional. -/
theorem theorem1_repaired_delpModel_invariance
    (M : RepairedDelpModel W₁ Atom Agent Msg) (N : RepairedDelpModel W₂ Atom Agent Msg)
    (v : W₁) (v' : W₂) :
    DelpProgramBisimilar M.toDelpBaseModel N.toDelpBaseModel v v' ↔
      ModalEquiv M.toDelpBaseModel N.toDelpBaseModel v v' := by
  have : Finite W₁ := M.finite_world
  have : Finite W₂ := N.finite_world
  refine ⟨delpProgramBisimilar_imp_modalEquiv, fun heq ↦ ?_⟩
  refine ⟨ModalEquiv M.toDelpBaseModel N.toDelpBaseModel, heq, ?_⟩
  refine ⟨fun _ _ hs p ↦ by simpa only [DelpBaseModel.satisfies_atom_iff] using hs (.atom p),
    fun _ _ hs ↦ Set.ext (fun m ↦ by
      simpa only [DelpBaseModel.satisfies_mesg_iff] using hs (.mesg m)),
    ?_⟩
  intro s s' hs a
  cases a with
  | know i =>
    refine ⟨?_, ?_⟩
    · intro w htr
      exact modalEquiv_box_zig (.know i) (M.rel i) (N.rel i)
        (fun u φ ↦ M.toDelpBaseModel.satisfies_know_iff u i φ)
        (fun u' φ ↦ N.toDelpBaseModel.satisfies_know_iff u' i φ)
        hs (Or.inl ⟨s', (N.rel_equiv i).refl s'⟩) htr
    · intro w' htr'
      obtain ⟨w, htr, hmw⟩ := modalEquiv_box_zig (.know i) (N.rel i) (M.rel i)
        (fun u' φ ↦ N.toDelpBaseModel.satisfies_know_iff u' i φ)
        (fun u φ ↦ M.toDelpBaseModel.satisfies_know_iff u i φ)
        (modalEquiv_symm hs) (Or.inl ⟨s, (M.rel_equiv i).refl s⟩) htr'
      exact ⟨w, htr, modalEquiv_symm hmw⟩
  | send i =>
    refine ⟨?_, ?_⟩
    · intro w htr
      exact modalEquiv_box_zig (.prog (.send i)) (M.valSend i) (N.valSend i)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using
            M.toDelpBaseModel.satisfies_prog_iff u (.send i) φ)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using
            N.toDelpBaseModel.satisfies_prog_iff u' (.send i) φ)
        hs (Or.inl ⟨s', N.rel_sub_send i s' s' ((N.rel_equiv i).refl s')⟩) htr
    · intro w' htr'
      obtain ⟨w, htr, hmw⟩ := modalEquiv_box_zig (.prog (.send i)) (N.valSend i) (M.valSend i)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using
            N.toDelpBaseModel.satisfies_prog_iff u' (.send i) φ)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_send] using
            M.toDelpBaseModel.satisfies_prog_iff u (.send i) φ)
        (modalEquiv_symm hs)
        (Or.inl ⟨s, M.rel_sub_send i s s ((M.rel_equiv i).refl s)⟩) htr'
      exact ⟨w, htr, modalEquiv_symm hmw⟩
  | recv i =>
    refine ⟨?_, ?_⟩
    · intro w htr
      exact modalEquiv_box_zig (.prog (.recv i)) (M.valRecv i) (N.valRecv i)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using
            M.toDelpBaseModel.satisfies_prog_iff u (.recv i) φ)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using
            N.toDelpBaseModel.satisfies_prog_iff u' (.recv i) φ)
        hs (Or.inl ⟨s', N.rel_sub_recv i s' s' ((N.rel_equiv i).refl s')⟩) htr
    · intro w' htr'
      obtain ⟨w, htr, hmw⟩ := modalEquiv_box_zig (.prog (.recv i)) (N.valRecv i) (M.valRecv i)
        (fun u' φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using
            N.toDelpBaseModel.satisfies_prog_iff u' (.recv i) φ)
        (fun u φ ↦ by
          simpa only [DelpBaseModel.evalProg_recv] using
            M.toDelpBaseModel.satisfies_prog_iff u (.recv i) φ)
        (modalEquiv_symm hs)
        (Or.inl ⟨s, M.rel_sub_recv i s s ((M.rel_equiv i).refl s)⟩) htr'
      exact ⟨w, htr, modalEquiv_symm hmw⟩

/-! ### Refutation of literal Theorem 1 `(i) → (ii)` under Definition 4 -/

private def bisimModelExp (s : Fin 2) :
    Set (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) :=
  if s = 0 then
    msgClosure ({.text (0 : Fin 2), .text (1 : Fin 2)} : Set _)
  else
    msgClosure ({.text (0 : Fin 2)} : Set _)

private theorem bisimModelExp_closed (s : Fin 2) :
    MsgClosed (bisimModelExp s) ∧ (bisimModelExp s).Nonempty := by
  fin_cases s
  · exact ⟨msgClosed_msgClosure _, ⟨.text 0, subset_msgClosure _ (Or.inl rfl)⟩⟩
  · exact ⟨msgClosed_msgClosure _, ⟨.text 0, subset_msgClosure _ rfl⟩⟩

/-- First finite S5 DELP model for the literal Theorem 1 counterexample (`valSend = Eq`). -/
def bisimCounterexampleModelA :
    DelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ _ _ := True
  valAtom _ := {0}
  valSend _ s t := s = t
  valRecv _ s t := s = t
  exp := bisimModelExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  send_sub_rel _ _ _ _ := trivial
  recv_sub_rel _ _ _ _ := trivial

/-- Second finite S5 DELP model sharing the exact worlds, epistemic relations, atomic valuations,
and deduction-closed knowledge sets of `bisimCounterexampleModelA`, but with `V(send_i) = ⊤`
instead of `Eq`. -/
def bisimCounterexampleModelB :
    DelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ _ _ := True
  valAtom _ := {0}
  valSend _ _ _ := True
  valRecv _ s t := s = t
  exp := bisimModelExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  send_sub_rel _ _ _ _ := trivial
  recv_sub_rel _ _ _ _ := trivial

/-- **Disproof of literal Theorem 1, direction `(i) → (ii)` (`main.tex:593-599`)**: under
Definition 1 and Definition 4 (which omits Zig/Zag for `V(send_i)` and `V(recv_i)`), two
Definition-4 bisimilar states in non-degenerate finite S5 DELP models (with nonempty
deduction-closed knowledge sets and equivalence program relations) can disagree on `[send_0] p`. -/
theorem theorem1_literal_forward_false :
    ¬ (∀ (M N : DelpModel (Fin 2) (Fin 2) (Fin 2)
            (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)),
        (∀ s, MsgClosed (M.exp s) ∧ (M.exp s).Nonempty) →
        (∀ s, MsgClosed (N.exp s) ∧ (N.exp s).Nonempty) →
        (∀ i, Equivalence (M.valSend i) ∧ Equivalence (N.valSend i)) →
        ∀ v v', DelpBisimilar M.toDelpBaseModel N.toDelpBaseModel v v' →
          ModalEquiv M.toDelpBaseModel N.toDelpBaseModel v v') := by
  intro hall
  have hbisim : DelpBisimilar bisimCounterexampleModelA.toDelpBaseModel
      bisimCounterexampleModelB.toDelpBaseModel (0 : Fin 2) (0 : Fin 2) := by
    refine ⟨Eq, rfl, ?_⟩
    refine ⟨fun v v' h _ ↦ by subst h; rfl, fun v v' h ↦ by subst h; rfl, ?_⟩
    intro v v' h _
    subst h
    exact ⟨fun w _ ↦ ⟨w, trivial, rfl⟩, fun w _ ↦ ⟨w, trivial, rfl⟩⟩
  have hmeq := hall bisimCounterexampleModelA bisimCounterexampleModelB
    bisimModelExp_closed bisimModelExp_closed
    (fun _ ↦ ⟨eq_equivalence, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩)
    (0 : Fin 2) (0 : Fin 2) hbisim
  have hM : bisimCounterexampleModelA.toDelpBaseModel.Satisfies (0 : Fin 2)
      (.prog (.send (0 : Fin 2)) (.atom (0 : Fin 2))) := by
    rw [DelpBaseModel.satisfies_prog_iff]
    intro t ht
    rw [DelpBaseModel.evalProg_send] at ht
    have ht0 : t = 0 := ht.symm
    subst ht0
    rw [DelpBaseModel.satisfies_atom_iff]
    rfl
  have hN := (DelpBaseModel.satisfies_prog_iff _ _ _ _).mp
    ((hmeq (.prog (.send (0 : Fin 2)) (.atom (0 : Fin 2)))).mp hM) (1 : Fin 2)
    ((DelpBaseModel.evalProg_send _ _ _ _).mpr trivial)
  rw [DelpBaseModel.satisfies_atom_iff] at hN
  exact (by decide : (1 : Fin 2) ≠ 0) hN

/-- First repaired DELP model for the literal Definition 4 counterexample (`valSend = ⊤`). -/
def bisimCounterexampleRepairedA :
    RepairedDelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ s t := s = t
  valAtom _ := {0}
  valSend _ _ _ := True
  valRecv _ _ _ := True
  exp := bisimModelExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := eq_equivalence
  rel_sub_send _ _ _ _ := trivial
  rel_sub_recv _ _ _ _ := trivial

/-- Second repaired DELP model matching `bisimCounterexampleRepairedA` on `(rel, valAtom, exp)`
but with `valSend = Eq` instead of `⊤`. -/
def bisimCounterexampleRepairedB :
    RepairedDelpModel (Fin 2) (Fin 2) (Fin 2) (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim) where
  rel _ s t := s = t
  valAtom _ := {0}
  valSend _ s t := s = t
  valRecv _ _ _ := True
  exp := bisimModelExp
  finite_world := Finite.intro (Equiv.refl (Fin 2))
  rel_equiv _ := eq_equivalence
  rel_sub_send _ _ _ h := h
  rel_sub_recv _ _ _ _ := trivial

/-- Literal Definition 4 bisimilarity also fails `(i) → (ii)` on `RepairedDelpModel`, showing
that adding program Zig/Zag to Definition 4 is independently necessary. -/
theorem theorem1_literal_forward_false_repaired :
    ¬ (∀ (M N : RepairedDelpModel (Fin 2) (Fin 2) (Fin 2)
            (DelpMessage (Fin 2) (Fin 2) PEmpty PEmpty.elim)),
        ∀ v v', DelpBisimilar M.toDelpBaseModel N.toDelpBaseModel v v' →
          ModalEquiv M.toDelpBaseModel N.toDelpBaseModel v v') := by
  intro hall
  have hbisim : DelpBisimilar bisimCounterexampleRepairedA.toDelpBaseModel
      bisimCounterexampleRepairedB.toDelpBaseModel (0 : Fin 2) (0 : Fin 2) := by
    refine ⟨Eq, rfl, ?_⟩
    refine ⟨fun v v' h _ ↦ by subst h; rfl, fun v v' h ↦ by subst h; rfl, ?_⟩
    intro v v' h _
    subst h
    exact ⟨fun w hw ↦ ⟨w, hw, rfl⟩, fun w hw ↦ ⟨w, hw, rfl⟩⟩
  have hmeq := hall bisimCounterexampleRepairedA bisimCounterexampleRepairedB
    (0 : Fin 2) (0 : Fin 2) hbisim
  have hN : bisimCounterexampleRepairedB.toDelpBaseModel.Satisfies (0 : Fin 2)
      (.prog (.send (0 : Fin 2)) (.atom (0 : Fin 2))) := by
    rw [DelpBaseModel.satisfies_prog_iff]
    intro t ht
    rw [DelpBaseModel.evalProg_send] at ht
    have ht0 : t = 0 := ht.symm
    subst ht0
    rw [DelpBaseModel.satisfies_atom_iff]
    rfl
  have hM := (DelpBaseModel.satisfies_prog_iff _ _ _ _).mp
    ((hmeq (.prog (.send (0 : Fin 2)) (.atom (0 : Fin 2)))).mpr hN) (1 : Fin 2)
    ((DelpBaseModel.evalProg_send _ _ _ _).mpr trivial)
  rw [DelpBaseModel.satisfies_atom_iff] at hM
  exact (by decide : (1 : Fin 2) ≠ 0) hM

end BisimulationDefs

end Papers.arxiv_2109_05599
