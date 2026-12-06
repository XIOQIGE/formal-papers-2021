module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2112_03605.SynthesisPoly
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card

/-!
# Removal Decision Problems, Exact Subset Verifiers, and NP Membership

This module defines all nine Petri-net synthesis modification decision problems studied in
Sections 3–5 of Devillers and Tredup (`arXiv:2112.03605`), proves exact equivalence between
semantic `SubLTS` removals and polynomial-time computable subset verifiers via state/event
compaction, and proves that all nine decision problems lie in `NP`.

## Main definitions

* `encRemovalInstance`: binary-budget encoding `encPair encFinLTS encNat` for instances `(A, κ)`.
* `RemovalProblem`: unified decision problem parameterized by `ModKind` and `ImplKind`, with named
  abbreviations `EdgeRemovalEmbedding`, `EdgeRemovalLangSim`, `EdgeRemovalRealization`,
  `EventRemovalEmbedding`, `EventRemovalLangSim`, `EventRemovalRealization`,
  `StateRemovalEmbedding`, `StateRemovalLangSim`, and `StateRemovalRealization`.
* `checkEdgeRemovalBool`, `checkEventRemovalBool`, `checkStateRemovalBool`: exact polynomial-time
  subset verifiers for edge, event, and state removals (reused for `NP`, `W[P]`, and `Min-NPO`).

## Main results

* `subLTS_hasSepProp_iff_univ_events`: dropping or retaining unused events never affects SSP/ESSP.
* `checkEdgeRemovalBool_eq_true_iff`, `checkEventRemovalBool_eq_true_iff`,
  `checkStateRemovalBool_eq_true_iff`: exact soundness and completeness of the subset verifiers.
* `computableInPolyTime_checkEdgeRemovalBool`, `computableInPolyTime_checkEventRemovalBool`,
  `computableInPolyTime_checkStateRemovalBool`.
* `RemovalProblem_mem_NP`: all nine decision problems belong to `NP encRemovalInstance`.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
open Turing.MultiTapeTM ComputableInPolyTime
open FinLTS

/-! ### The nine removal decision problems -/

/-- Multi-tape encoding for removal decision instances `(A, κ)`. -/
abbrev encRemovalInstance : FinLTS × ℕ ↪ List Bool :=
  encPair encFinLTS encNat

/-- Unified removal decision problem for modification kind `mod` and implementation kind `impl`. -/
@[expose] def RemovalProblem (mod : ModKind) (impl : ImplKind) : Set (FinLTS × ℕ) :=
  match mod with
  | .edge =>
    {p | ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
      ∃ B : SubLTS (p.1.toDetLTS h.1),
        B.IsEdgeRemoval ∧ B.removedEdges.ncard ≤ p.2 ∧ B.toDetLTS.HasSepProp impl}
  | .event =>
    {p | ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
      ∃ B : SubLTS (p.1.toDetLTS h.1),
        B.IsEventRemoval ∧ B.removedEvents.ncard ≤ p.2 ∧ B.toDetLTS.HasSepProp impl}
  | .state =>
    {p | ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
      ∃ B : SubLTS (p.1.toDetLTS h.1),
        B.IsStateRemoval ∧ B.removedStates.ncard ≤ p.2 ∧ B.toDetLTS.HasSepProp impl}

/-- **Edge Removal for Embedding** (Section 3). -/
abbrev EdgeRemovalEmbedding : Set (FinLTS × ℕ) := RemovalProblem .edge .embedding

/-- **Edge Removal for Language-Simulation** (Section 3). -/
abbrev EdgeRemovalLangSim : Set (FinLTS × ℕ) := RemovalProblem .edge .langSim

/-- **Edge Removal for Realization** (Section 3). -/
abbrev EdgeRemovalRealization : Set (FinLTS × ℕ) := RemovalProblem .edge .realization

/-- **Event Removal for Embedding** (Section 4). -/
abbrev EventRemovalEmbedding : Set (FinLTS × ℕ) := RemovalProblem .event .embedding

/-- **Event Removal for Language-Simulation** (Section 4). -/
abbrev EventRemovalLangSim : Set (FinLTS × ℕ) := RemovalProblem .event .langSim

/-- **Event Removal for Realization** (Section 4). -/
abbrev EventRemovalRealization : Set (FinLTS × ℕ) := RemovalProblem .event .realization

/-- **State Removal for Embedding** (Section 5). -/
abbrev StateRemovalEmbedding : Set (FinLTS × ℕ) := RemovalProblem .state .embedding

/-- **State Removal for Language-Simulation** (Section 5). -/
abbrev StateRemovalLangSim : Set (FinLTS × ℕ) := RemovalProblem .state .langSim

/-- **State Removal for Realization** (Section 5). -/
abbrev StateRemovalRealization : Set (FinLTS × ℕ) := RemovalProblem .state .realization

theorem mem_RemovalProblem_edge_iff (impl : ImplKind) (p : FinLTS × ℕ) :
    p ∈ RemovalProblem .edge impl ↔
      ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (p.1.toDetLTS h.1),
          B.IsEdgeRemoval ∧ B.removedEdges.ncard ≤ p.2 ∧ B.toDetLTS.HasSepProp impl :=
  Iff.rfl

theorem mem_RemovalProblem_event_iff (impl : ImplKind) (p : FinLTS × ℕ) :
    p ∈ RemovalProblem .event impl ↔
      ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (p.1.toDetLTS h.1),
          B.IsEventRemoval ∧ B.removedEvents.ncard ≤ p.2 ∧ B.toDetLTS.HasSepProp impl :=
  Iff.rfl

theorem mem_RemovalProblem_state_iff (impl : ImplKind) (p : FinLTS × ℕ) :
    p ∈ RemovalProblem .state impl ↔
      ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (p.1.toDetLTS h.1),
          B.IsStateRemoval ∧ B.removedStates.ncard ≤ p.2 ∧ B.toDetLTS.HasSepProp impl :=
  Iff.rfl

theorem mem_EdgeRemovalEmbedding_iff (p : FinLTS × ℕ) :
    p ∈ EdgeRemovalEmbedding ↔
      ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (p.1.toDetLTS h.1),
          B.IsEdgeRemoval ∧ B.removedEdges.ncard ≤ p.2 ∧ B.toDetLTS.HasSSP :=
  Iff.rfl

theorem mem_StateRemovalEmbedding_iff (p : FinLTS × ℕ) :
    p ∈ StateRemovalEmbedding ↔
      ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (p.1.toDetLTS h.1),
          B.IsStateRemoval ∧ B.removedStates.ncard ≤ p.2 ∧ B.toDetLTS.HasSSP :=
  Iff.rfl

/-- Semantic bridge via Lemma 2: membership in `RemovalProblem mod impl` is equivalent to
existence of a reachable `mod`-removal `B` removing at most `κ` components that is
`impl`-implementable by some finite Petri net `N`. -/
theorem mem_RemovalProblem_iff_exists_petriNet (mod : ModKind) (impl : ImplKind)
    (p : FinLTS × ℕ) :
    p ∈ RemovalProblem mod impl ↔
      match mod with
      | .edge =>
        ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
          ∃ B : SubLTS (p.1.toDetLTS h.1),
            B.IsEdgeRemoval ∧ B.removedEdges.ncard ≤ p.2 ∧
            ∃ (P : Type) (_ : Fintype P) (N : PetriNet P B.events),
              Implements impl B.toDetLTS N
      | .event =>
        ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
          ∃ B : SubLTS (p.1.toDetLTS h.1),
            B.IsEventRemoval ∧ B.removedEvents.ncard ≤ p.2 ∧
            ∃ (P : Type) (_ : Fintype P) (N : PetriNet P B.events),
              Implements impl B.toDetLTS N
      | .state =>
        ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
          ∃ B : SubLTS (p.1.toDetLTS h.1),
            B.IsStateRemoval ∧ B.removedStates.ncard ≤ p.2 ∧
            ∃ (P : Type) (_ : Fintype P) (N : PetriNet P B.events),
              Implements impl B.toDetLTS N := by
  classical
  have hbridge : ∀ {S E : Type} [Finite S] [Finite E] (A : DetLTS S E), A.IsReachable →
      (A.HasSepProp impl ↔ ∃ (P : Type) (_ : Fintype P) (N : PetriNet P E),
        Implements impl A N) := by
    intro S E _ _ A hAr
    cases impl with
    | embedding => exact (DetLTS.exists_embedding_petriNet_iff hAr).symm
    | langSim => exact (DetLTS.exists_langSim_petriNet_iff hAr).symm
    | realization => exact (DetLTS.exists_realization_petriNet_iff hAr).symm
  cases mod <;>
    simp only [RemovalProblem, Set.mem_ofPred_eq] <;>
    refine exists_congr fun h => and_congr_right fun _ =>
      exists_congr fun B => and_congr_right fun hrem => and_congr_right fun _ => ?_ <;>
    exact hbridge B.toDetLTS hrem.1

/-! ### Invariance of SSP and ESSP under LTS relabeling and unused events -/

private def transportRegion {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    (R : Region A₂) : Region A₁ where
  sup s := R.sup (eS s)
  con e := R.con (eE e)
  pro e := R.pro (eE e)
  edge_le s e s' h := R.edge_le (eS s) (eE e) (eS s') ((hedge s e s').mp h)
  edge_eq s e s' h := R.edge_eq (eS s) (eE e) (eS s') ((hedge s e s').mp h)

theorem hasSSP_iff_of_equiv {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s')) :
    A₁.HasSSP ↔ A₂.HasSSP := by
  have hedge' : ∀ s e s',
      A₂.HasEdge s e s' ↔ A₁.HasEdge (eS.symm s) (eE.symm e) (eS.symm s') := by
    intro s e s'
    simpa only [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
  constructor
  · intro h s₁ s₂ hne
    obtain ⟨R, hR⟩ := h (eS.symm s₁) (eS.symm s₂) (fun heq => hne (eS.symm.injective heq))
    exact ⟨transportRegion eS.symm eE.symm hedge' R, hR⟩
  · intro h s₁ s₂ hne
    obtain ⟨R, hR⟩ := h (eS s₁) (eS s₂) (fun heq => hne (eS.injective heq))
    exact ⟨transportRegion eS eE hedge R, hR⟩

theorem hasESSP_iff_of_equiv {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s')) :
    A₁.HasESSP ↔ A₂.HasESSP := by
  have hedge' : ∀ s e s',
      A₂.HasEdge s e s' ↔ A₁.HasEdge (eS.symm s) (eE.symm e) (eS.symm s') := by
    intro s e s'
    simpa only [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
  have hnot : ∀ s e, A₁.NotOccurs s e ↔ A₂.NotOccurs (eS s) (eE e) := by
    intro s e
    rw [DetLTS.notOccurs_iff_forall_not_hasEdge, DetLTS.notOccurs_iff_forall_not_hasEdge]
    constructor
    · intro h s' hs'
      exact h (eS.symm s') ((hedge s e (eS.symm s')).mpr (by simpa using hs'))
    · intro h s' hs'
      exact h (eS s') ((hedge s e s').mp hs')
  constructor
  · intro h e s hno
    have hno' : A₁.NotOccurs (eS.symm s) (eE.symm e) := by
      rw [hnot]; simpa using hno
    obtain ⟨R, hR⟩ := h (eE.symm e) (eS.symm s) hno'
    exact ⟨transportRegion eS.symm eE.symm hedge' R, hR⟩
  · intro h e s hno
    obtain ⟨R, hR⟩ := h (eE e) (eS s) ((hnot s e).mp hno)
    exact ⟨transportRegion eS eE hedge R, hR⟩

theorem hasSepProp_iff_of_equiv {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (impl : ImplKind) (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s')) :
    A₁.HasSepProp impl ↔ A₂.HasSepProp impl := by
  cases impl with
  | embedding => exact hasSSP_iff_of_equiv eS eE hedge
  | langSim => exact hasESSP_iff_of_equiv eS eE hedge
  | realization =>
    exact and_congr (hasSSP_iff_of_equiv eS eE hedge) (hasESSP_iff_of_equiv eS eE hedge)

/-- Extending a `SubLTS` to retain all events `Set.univ` without changing `states` or `delta`. -/
@[expose] def SubLTS.withUnivEvents {S E : Type*} {A : DetLTS S E} (B : SubLTS A) : SubLTS A where
  states := B.states
  events := Set.univ
  init_mem := B.init_mem
  delta := B.delta
  delta_mem s e s' h := ⟨(B.delta_mem s e s' h).1, trivial, (B.delta_mem s e s' h).2.2⟩

/-- Replacing `B.events` by `Set.univ` preserves `HasSSP`, `HasESSP`, and `HasSepProp`. -/
theorem subLTS_hasSepProp_iff_univ_events {S E : Type*} {A : DetLTS S E} (B : SubLTS A)
    (impl : ImplKind) :
    B.toDetLTS.HasSepProp impl ↔ B.withUnivEvents.toDetLTS.HasSepProp impl := by
  classical
  have hssp : B.toDetLTS.HasSSP ↔ B.withUnivEvents.toDetLTS.HasSSP := by
    constructor
    · intro h s₁ s₂ hne
      obtain ⟨R, hR⟩ := h s₁ s₂ hne
      refine ⟨{
        sup := R.sup
        con := fun e => if he : e.1 ∈ B.events then R.con ⟨e.1, he⟩ else 0
        pro := fun e => if he : e.1 ∈ B.events then R.pro ⟨e.1, he⟩ else 0
        edge_le := fun s e s' htr => by
          rw [SubLTS.toDetLTS_hasEdge_iff] at htr
          have he : e.1 ∈ B.events := (B.delta_mem s.1 e.1 s'.1 htr).2.1
          simp only [he, ↓reduceDIte]
          exact R.edge_le s ⟨e.1, he⟩ s'
            ((SubLTS.toDetLTS_hasEdge_iff B s ⟨e.1, he⟩ s').mpr htr)
        edge_eq := fun s e s' htr => by
          rw [SubLTS.toDetLTS_hasEdge_iff] at htr
          have he : e.1 ∈ B.events := (B.delta_mem s.1 e.1 s'.1 htr).2.1
          simp only [he, ↓reduceDIte]
          exact R.edge_eq s ⟨e.1, he⟩ s'
            ((SubLTS.toDetLTS_hasEdge_iff B s ⟨e.1, he⟩ s').mpr htr)
      }, hR⟩
    · intro h s₁ s₂ hne
      obtain ⟨R, hR⟩ := h s₁ s₂ hne
      refine ⟨{
        sup := R.sup
        con := fun e => R.con ⟨e.1, trivial⟩
        pro := fun e => R.pro ⟨e.1, trivial⟩
        edge_le := fun s e s' htr => by
          rw [SubLTS.toDetLTS_hasEdge_iff] at htr
          exact R.edge_le s ⟨e.1, trivial⟩ s'
            ((SubLTS.toDetLTS_hasEdge_iff B.withUnivEvents s ⟨e.1, trivial⟩ s').mpr htr)
        edge_eq := fun s e s' htr => by
          rw [SubLTS.toDetLTS_hasEdge_iff] at htr
          exact R.edge_eq s ⟨e.1, trivial⟩ s'
            ((SubLTS.toDetLTS_hasEdge_iff B.withUnivEvents s ⟨e.1, trivial⟩ s').mpr htr)
      }, hR⟩
  have hess : B.toDetLTS.HasESSP ↔ B.withUnivEvents.toDetLTS.HasESSP := by
    constructor
    · intro h e s hno
      by_cases he : e.1 ∈ B.events
      · rw [SubLTS.toDetLTS_notOccurs_iff] at hno
        obtain ⟨R, hR⟩ := h ⟨e.1, he⟩ s
          ((SubLTS.toDetLTS_notOccurs_iff B s ⟨e.1, he⟩).mpr hno)
        refine ⟨{
          sup := R.sup
          con := fun e' => if he' : e'.1 ∈ B.events then R.con ⟨e'.1, he'⟩ else 0
          pro := fun e' => if he' : e'.1 ∈ B.events then R.pro ⟨e'.1, he'⟩ else 0
          edge_le := fun u e' v htr => by
            rw [SubLTS.toDetLTS_hasEdge_iff] at htr
            have he' : e'.1 ∈ B.events := (B.delta_mem u.1 e'.1 v.1 htr).2.1
            simp only [he', ↓reduceDIte]
            exact R.edge_le u ⟨e'.1, he'⟩ v
              ((SubLTS.toDetLTS_hasEdge_iff B u ⟨e'.1, he'⟩ v).mpr htr)
          edge_eq := fun u e' v htr => by
            rw [SubLTS.toDetLTS_hasEdge_iff] at htr
            have he' : e'.1 ∈ B.events := (B.delta_mem u.1 e'.1 v.1 htr).2.1
            simp only [he', ↓reduceDIte]
            exact R.edge_eq u ⟨e'.1, he'⟩ v
              ((SubLTS.toDetLTS_hasEdge_iff B u ⟨e'.1, he'⟩ v).mpr htr)
        }, by simpa [he] using hR⟩
      · refine ⟨{
          sup := fun _ => 0
          con := fun e' => if e' = e then 1 else 0
          pro := fun _ => 0
          edge_le := fun u e' v htr => by
            rw [SubLTS.toDetLTS_hasEdge_iff] at htr
            have hne : e' ≠ e := fun hEq => he (hEq ▸ (B.delta_mem u.1 e'.1 v.1 htr).2.1)
            simp [hne]
          edge_eq := fun u e' v htr => by
            rw [SubLTS.toDetLTS_hasEdge_iff] at htr
            have hne : e' ≠ e := fun hEq => he (hEq ▸ (B.delta_mem u.1 e'.1 v.1 htr).2.1)
            simp [hne]
        }, by simp⟩
    · intro h e s hno
      rw [SubLTS.toDetLTS_notOccurs_iff] at hno
      obtain ⟨R, hR⟩ := h ⟨e.1, trivial⟩ s
        ((SubLTS.toDetLTS_notOccurs_iff B.withUnivEvents s ⟨e.1, trivial⟩).mpr hno)
      refine ⟨{
        sup := R.sup
        con := fun e' => R.con ⟨e'.1, trivial⟩
        pro := fun e' => R.pro ⟨e'.1, trivial⟩
        edge_le := fun u e' v htr => by
          rw [SubLTS.toDetLTS_hasEdge_iff] at htr
          exact R.edge_le u ⟨e'.1, trivial⟩ v
            ((SubLTS.toDetLTS_hasEdge_iff B.withUnivEvents u ⟨e'.1, trivial⟩ v).mpr htr)
        edge_eq := fun u e' v htr => by
          rw [SubLTS.toDetLTS_hasEdge_iff] at htr
          exact R.edge_eq u ⟨e'.1, trivial⟩ v
            ((SubLTS.toDetLTS_hasEdge_iff B.withUnivEvents u ⟨e'.1, trivial⟩ v).mpr htr)
      }, hR⟩
  cases impl with
  | embedding => exact hssp
  | langSim => exact hess
  | realization => exact and_congr hssp hess

/-! ### Compaction of surviving states/events into a `FinLTS` -/

/-- Index of `x` inside `l` (or `0` if absent). -/
@[expose] def findIdxNat (l : List ℕ) (x : ℕ) : ℕ :=
  ((List.range l.length).find? fun i => decide (l.getD i 0 = x)).getD 0

private lemma findIdxNat_lt_and_getElem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    ∃ h : findIdxNat l x < l.length, l[findIdxNat l x]'h = x := by
  unfold findIdxNat
  cases hf : (List.range l.length).find? (fun i => decide (l.getD i 0 = x)) with
  | none =>
    exfalso
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hnone := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      decide_true] at hnone
    exact hnone trivial
  | some i =>
    have hi : i < l.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpred : l.getD i 0 = x := by
      simpa only [decide_eq_true_eq] using List.find?_some hf
    rw [List.getD_eq_getElem _ _ hi] at hpred
    exact ⟨by simpa using hi, by simpa using hpred⟩

private lemma findIdxNat_getElem {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    findIdxNat l l[i] = i := by
  obtain ⟨hlt, hget⟩ := findIdxNat_lt_and_getElem (List.getElem_mem hi)
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact congrArg Fin.val (hinj (a₁ := ⟨findIdxNat l l[i], hlt⟩) (a₂ := ⟨i, hi⟩) hget)

/-- Compact a subset of states `keepS`, surviving events `keepE`, initial state `init`, and
surviving edges `edges` into a reindexed `FinLTS`. -/
@[expose] def compactFinLTS (keepS keepE : List ℕ) (init : ℕ)
    (edges : List FinEdge) : FinLTS where
  numStates := keepS.length
  numEvents := keepE.length
  init := findIdxNat keepS init
  edges := edges.map fun t => (findIdxNat keepS t.1, findIdxNat keepE t.2.1, findIdxNat keepS t.2.2)

private lemma compactFinLTS_wellFormed {keepS keepE : List ℕ} {init : ℕ} {edges : List FinEdge}
    (hinit : init ∈ keepS)
    (hbd : ∀ t ∈ edges, t.1 ∈ keepS ∧ t.2.1 ∈ keepE ∧ t.2.2 ∈ keepS)
    (hdet : ∀ t₁ ∈ edges, ∀ t₂ ∈ edges,
      t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2 = t₂.2.2)
    (hnd : edges.Nodup) :
    (compactFinLTS keepS keepE init edges).WellFormed := by
  refine ⟨(findIdxNat_lt_and_getElem hinit).1, ?_, ?_, ?_⟩
  · intro t ht
    simp only [compactFinLTS, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact ⟨(findIdxNat_lt_and_getElem (hbd u hu).1).1,
      (findIdxNat_lt_and_getElem (hbd u hu).2.1).1,
      (findIdxNat_lt_and_getElem (hbd u hu).2.2).1⟩
  · intro t₁ ht₁ t₂ ht₂ h1 h2
    simp only [compactFinLTS, List.mem_map] at ht₁ ht₂
    obtain ⟨u₁, hu₁, rfl⟩ := ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := ht₂
    dsimp only at h1 h2 ⊢
    have hu1_eq : u₁.1 = u₂.1 := by
      have a1 := (findIdxNat_lt_and_getElem (hbd u₁ hu₁).1).2
      have a2 := (findIdxNat_lt_and_getElem (hbd u₂ hu₂).1).2
      rw [← a1, ← a2]; simp only [h1]
    have hu2_eq : u₁.2.1 = u₂.2.1 := by
      have a1 := (findIdxNat_lt_and_getElem (hbd u₁ hu₁).2.1).2
      have a2 := (findIdxNat_lt_and_getElem (hbd u₂ hu₂).2.1).2
      rw [← a1, ← a2]; simp only [h2]
    rw [hdet u₁ hu₁ u₂ hu₂ hu1_eq hu2_eq]
  · simp only [compactFinLTS]
    refine hnd.map_on fun u₁ hu₁ u₂ hu₂ heq => ?_
    simp only [Prod.mk.injEq] at heq
    have e1 : u₁.1 = u₂.1 := by
      have a1 := (findIdxNat_lt_and_getElem (hbd u₁ hu₁).1).2
      have a2 := (findIdxNat_lt_and_getElem (hbd u₂ hu₂).1).2
      rw [← a1, ← a2]; simp only [heq.1]
    have e2 : u₁.2.1 = u₂.2.1 := by
      have a1 := (findIdxNat_lt_and_getElem (hbd u₁ hu₁).2.1).2
      have a2 := (findIdxNat_lt_and_getElem (hbd u₂ hu₂).2.1).2
      rw [← a1, ← a2]; simp only [heq.2.1]
    have e3 : u₁.2.2 = u₂.2.2 := by
      have a1 := (findIdxNat_lt_and_getElem (hbd u₁ hu₁).2.2).2
      have a2 := (findIdxNat_lt_and_getElem (hbd u₂ hu₂).2.2).2
      rw [← a1, ← a2]; simp only [heq.2.2]
    exact Prod.ext e1 (Prod.ext e2 e3)

private lemma compactFinLTS_hasSepProp_iff {A : FinLTS} (hA : A.WellFormed)
    (B : SubLTS (A.toDetLTS hA.1)) {keepS keepE : List ℕ} {edges : List FinEdge}
    (hSnd : keepS.Nodup) (hEnd : keepE.Nodup)
    (hS_eq : ∀ s : Fin A.numStates, s ∈ B.states ↔ s.1 ∈ keepS)
    (hS_lt : ∀ s ∈ keepS, s < A.numStates)
    (hE_eq : ∀ e : Fin A.numEvents, e ∈ B.events ↔ e.1 ∈ keepE)
    (hE_lt : ∀ e ∈ keepE, e < A.numEvents)
    (hedges_eq : ∀ t : FinEdge, t ∈ edges ↔
      ∃ (hs : t.1 < A.numStates) (he : t.2.1 < A.numEvents) (hs' : t.2.2 < A.numStates),
        B.HasEdge ⟨t.1, hs⟩ ⟨t.2.1, he⟩ ⟨t.2.2, hs'⟩)
    (hnd_e : edges.Nodup) (impl : ImplKind) :
    (compactFinLTS keepS keepE A.init edges).hasSepPropBool impl = true ↔
      B.toDetLTS.HasSepProp impl := by
  have hinit : A.init ∈ keepS := (hS_eq ⟨A.init, hA.1⟩).mp B.init_mem
  have hbd : ∀ t ∈ edges, t.1 ∈ keepS ∧ t.2.1 ∈ keepE ∧ t.2.2 ∈ keepS := by
    intro t ht
    obtain ⟨hs, he, hs', htr⟩ := (hedges_eq t).mp ht
    have hm := B.delta_mem _ _ _ htr
    exact ⟨(hS_eq ⟨t.1, hs⟩).mp hm.1, (hE_eq ⟨t.2.1, he⟩).mp hm.2.1,
      (hS_eq ⟨t.2.2, hs'⟩).mp hm.2.2⟩
  have hdet : ∀ t₁ ∈ edges, ∀ t₂ ∈ edges,
      t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2 = t₂.2.2 := by
    intro t₁ ht₁ t₂ ht₂ h1 h2
    obtain ⟨hs1, he1, hs1', htr1⟩ := (hedges_eq t₁).mp ht₁
    obtain ⟨hs2, he2, hs2', htr2⟩ := (hedges_eq t₂).mp ht₂
    have htr1' : B.delta ⟨t₁.1, hs1⟩ ⟨t₁.2.1, he1⟩ = some ⟨t₁.2.2, hs1'⟩ := htr1
    have htr2' : B.delta ⟨t₁.1, hs1⟩ ⟨t₁.2.1, he1⟩ = some ⟨t₂.2.2, hs2'⟩ := by
      have hs_eq : (⟨t₂.1, hs2⟩ : Fin A.numStates) = ⟨t₁.1, hs1⟩ := Fin.ext h1.symm
      have he_eq : (⟨t₂.2.1, he2⟩ : Fin A.numEvents) = ⟨t₁.2.1, he1⟩ := Fin.ext h2.symm
      rw [← hs_eq, ← he_eq]
      exact htr2
    exact congrArg Fin.val (Option.some.inj (htr1'.symm.trans htr2'))
  have hwf := compactFinLTS_wellFormed hinit hbd hdet hnd_e
  rw [hasSepPropBool_eq_true_iff impl hwf]
  let eS : Fin (compactFinLTS keepS keepE A.init edges).numStates ≃ B.states :=
    { toFun := fun i =>
        ⟨⟨keepS[i.1]'i.2, hS_lt _ (List.getElem_mem i.2)⟩,
          (hS_eq _).mpr (List.getElem_mem i.2)⟩
      invFun := fun s =>
        ⟨findIdxNat keepS s.1.1, (findIdxNat_lt_and_getElem ((hS_eq s.1).mp s.2)).1⟩
      left_inv := fun i => Fin.ext (findIdxNat_getElem hSnd i.2)
      right_inv := fun s =>
        Subtype.ext (Fin.ext (findIdxNat_lt_and_getElem ((hS_eq s.1).mp s.2)).2) }
  let eE : Fin (compactFinLTS keepS keepE A.init edges).numEvents ≃ B.events :=
    { toFun := fun j =>
        ⟨⟨keepE[j.1]'j.2, hE_lt _ (List.getElem_mem j.2)⟩,
          (hE_eq _).mpr (List.getElem_mem j.2)⟩
      invFun := fun e =>
        ⟨findIdxNat keepE e.1.1, (findIdxNat_lt_and_getElem ((hE_eq e.1).mp e.2)).1⟩
      left_inv := fun j => Fin.ext (findIdxNat_getElem hEnd j.2)
      right_inv := fun e =>
        Subtype.ext (Fin.ext (findIdxNat_lt_and_getElem ((hE_eq e.1).mp e.2)).2) }
  refine hasSepProp_iff_of_equiv impl eS eE ?_
  intro s e s'
  rw [toDetLTS_hasEdge_iff hwf, SubLTS.toDetLTS_hasEdge_iff]
  simp only [compactFinLTS, List.mem_map]
  change (∃ a ∈ edges, _) ↔
    B.HasEdge ⟨keepS[s.1], hS_lt _ (List.getElem_mem s.2)⟩
      ⟨keepE[e.1], hE_lt _ (List.getElem_mem e.2)⟩
      ⟨keepS[s'.1], hS_lt _ (List.getElem_mem s'.2)⟩
  constructor
  · rintro ⟨t, ht, heq⟩
    simp only [Prod.mk.injEq] at heq
    have e1 : t.1 = keepS[s.1] := by
      have a := (findIdxNat_lt_and_getElem (hbd t ht).1).2
      rw [← a]; simp only [heq.1]
    have e2 : t.2.1 = keepE[e.1] := by
      have a := (findIdxNat_lt_and_getElem (hbd t ht).2.1).2
      rw [← a]; simp only [heq.2.1]
    have e3 : t.2.2 = keepS[s'.1] := by
      have a := (findIdxNat_lt_and_getElem (hbd t ht).2.2).2
      rw [← a]; simp only [heq.2.2]
    obtain ⟨hs, he, hs', htr⟩ := (hedges_eq t).mp ht
    have h1 : (⟨t.1, hs⟩ : Fin A.numStates) =
        ⟨keepS[s.1], hS_lt _ (List.getElem_mem s.2)⟩ := Fin.ext e1
    have h2 : (⟨t.2.1, he⟩ : Fin A.numEvents) =
        ⟨keepE[e.1], hE_lt _ (List.getElem_mem e.2)⟩ := Fin.ext e2
    have h3 : (⟨t.2.2, hs'⟩ : Fin A.numStates) =
        ⟨keepS[s'.1], hS_lt _ (List.getElem_mem s'.2)⟩ := Fin.ext e3
    rw [← h1, ← h2, ← h3]
    exact htr
  · intro htr
    have hmem : (keepS[s.1], keepE[e.1], keepS[s'.1]) ∈ edges :=
      (hedges_eq _).mpr ⟨hS_lt _ (List.getElem_mem s.2), hE_lt _ (List.getElem_mem e.2),
        hS_lt _ (List.getElem_mem s'.2), htr⟩
    exact ⟨_, hmem, Prod.ext (findIdxNat_getElem hSnd s.2)
      (Prod.ext (findIdxNat_getElem hEnd e.2) (findIdxNat_getElem hSnd s'.2))⟩

/-! ### Exact boolean verifiers for edge, event, and state removals -/

/-- Exact polynomial-time verifier testing whether removing edge subset `K` from `A` produces a
reachable `impl`-implementable edge removal with removed-edge set equal to `K`. -/
@[expose] def checkEdgeRemovalBool (impl : ImplKind) (A : FinLTS) (K : List FinEdge) : Bool :=
  if !A.isValidBool then false
  else
    let edges' := A.edges.filter fun t => !K.contains t
    let vis := reachableMask ⟨A.numStates, A.numEvents, A.init, edges'⟩
    if !(edges'.all fun t => vis.getD t.1 false) then false
    else
      let keepS := (List.range A.numStates).filter fun s => vis.getD s false
      (compactFinLTS keepS (List.range A.numEvents) A.init edges').hasSepPropBool impl

/-- Exact polynomial-time verifier testing whether removing event subset `Erem` from `A` produces a
reachable `impl`-implementable event removal with removed-event set equal to `Erem`. -/
@[expose] def checkEventRemovalBool (impl : ImplKind) (A : FinLTS) (Erem : List ℕ) : Bool :=
  if !A.isValidBool then false
  else
    let edges' := A.edges.filter fun t => !Erem.contains t.2.1
    let vis := reachableMask ⟨A.numStates, A.numEvents, A.init, edges'⟩
    if !(edges'.all fun t => vis.getD t.1 false) then false
    else
      let keepS := (List.range A.numStates).filter fun s => vis.getD s false
      let keepE := (List.range A.numEvents).filter fun e => !Erem.contains e
      (compactFinLTS keepS keepE A.init edges').hasSepPropBool impl

/-- Exact polynomial-time verifier testing whether removing state subset `Srem` from `A` produces a
reachable `impl`-implementable state removal with removed-state set equal to `Srem`. -/
@[expose] def checkStateRemovalBool (impl : ImplKind) (A : FinLTS) (Srem : List ℕ) : Bool :=
  if !A.isValidBool || Srem.contains A.init then false
  else
    let edges' := A.edges.filter fun t => !Srem.contains t.1 && !Srem.contains t.2.2
    let vis := reachableMask ⟨A.numStates, A.numEvents, A.init, edges'⟩
    if !((List.range A.numStates).all fun s => vis.getD s false == !Srem.contains s) then false
    else
      let keepS := (List.range A.numStates).filter fun s => !Srem.contains s
      (compactFinLTS keepS (List.range A.numEvents) A.init edges').hasSepPropBool impl

private lemma subEdges_wellFormed {A : FinLTS} (hA : A.WellFormed) {p : FinEdge → Bool} :
    (⟨A.numStates, A.numEvents, A.init, A.edges.filter p⟩ : FinLTS).WellFormed := by
  refine ⟨hA.1, ?_, ?_, hA.2.2.2.filter p⟩
  · intro t ht; exact hA.2.1 t (List.mem_filter.mp ht).1
  · intro t₁ ht₁ t₂ ht₂
    exact hA.2.2.1 t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1

private lemma not_contains_eq_true_iff {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    (!l.contains x) = true ↔ x ∉ l := by
  simp

private lemma path_lift_subLTS {S E : Type*} {A A' : DetLTS S E} {B : SubLTS A}
    {s t : B.states} {w : List B.events} (hp : B.toDetLTS.Path s w t)
    (hsub : ∀ u e v, B.HasEdge u e v → A'.HasEdge u e v) :
    A'.Path s.1 (w.map Subtype.val) t.1 := by
  induction w generalizing s with
  | nil =>
    cases hp
    exact A'.path_refl _
  | cons e ws ih =>
    cases hp with
    | stepL hstep hrest =>
      have hB : B.HasEdge s.1 e.1 _ := (SubLTS.toDetLTS_hasEdge_iff B s e _).mp hstep
      exact A'.path_cons (hsub _ _ _ hB) (ih hrest)

private lemma path_descend_subLTS {S E : Type*} {A A' : DetLTS S E} {B : SubLTS A}
    (hsub_iff : ∀ u e v, A'.HasEdge u e v → u ∈ B.states → B.HasEdge u e v)
    {s t : S} {w : List E} (hp : A'.Path s w t) (hs : s ∈ B.states) :
    ∃ (ht : t ∈ B.states) (w' : List B.events), B.toDetLTS.Path ⟨s, hs⟩ w' ⟨t, ht⟩ := by
  induction w generalizing s with
  | nil =>
    cases hp
    exact ⟨hs, [], B.toDetLTS.path_refl _⟩
  | cons e ws ih =>
    cases hp with
    | stepL hstep hrest =>
      have hB : B.HasEdge s e _ := hsub_iff s e _ hstep hs
      have hm := B.delta_mem s e _ hB
      obtain ⟨ht, w'', hpath⟩ := ih hrest hm.2.2
      exact ⟨ht, ⟨e, hm.2.1⟩ :: w'',
        B.toDetLTS.path_cons
          ((SubLTS.toDetLTS_hasEdge_iff B ⟨s, hs⟩ ⟨e, hm.2.1⟩ ⟨_, hm.2.2⟩).mpr hB)
          hpath⟩

private lemma subEdges_reachableMask_spec {A : FinLTS} (hA : A.WellFormed)
    (p : FinEdge → Bool) :
    let A' : FinLTS := ⟨A.numStates, A.numEvents, A.init, A.edges.filter p⟩
    ∃ hA' : A'.WellFormed, ∀ s : Fin A.numStates,
      (reachableMask A').getD s.1 false = true ↔
        ∃ w : List (Fin A.numEvents), (A'.toDetLTS hA'.1).Path ⟨A.init, hA'.1⟩ w s :=
  ⟨subEdges_wellFormed hA, fun s => reachableMask_getD_eq_true_iff (subEdges_wellFormed hA) s⟩

theorem checkEdgeRemovalBool_eq_true_iff (impl : ImplKind) (A : FinLTS) (K : List FinEdge)
    (hKsub : ∀ t ∈ K, t ∈ A.edges) :
    checkEdgeRemovalBool impl A K = true ↔
      ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (A.toDetLTS h.1),
          B.IsEdgeRemoval ∧
          (∀ t : Fin A.numStates × Fin A.numEvents × Fin A.numStates,
            t ∈ B.removedEdges ↔ (t.1.1, t.2.1.1, t.2.2.1) ∈ K) ∧
          B.toDetLTS.HasSepProp impl := by
  unfold checkEdgeRemovalBool
  by_cases hval : A.isValidBool = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hA, hAreach⟩ := (isValidBool_eq_true_iff A).mp hval
    set edges' := A.edges.filter fun t => !K.contains t
    set A' : FinLTS := ⟨A.numStates, A.numEvents, A.init, edges'⟩
    obtain ⟨hA', hvis_iff⟩ := subEdges_reachableMask_spec hA (fun t => !K.contains t)
    set vis := reachableMask A'
    constructor
    · intro hchk
      by_cases hall : (edges'.all fun t => vis.getD t.1 false) = true
      · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hall' : ∀ t ∈ edges', vis.getD t.1 false = true := List.all_eq_true.mp hall
        let B : SubLTS (A.toDetLTS hA.1) :=
          { states := {s | vis.getD s.1 false = true}
            events := Set.univ
            init_mem := (hvis_iff ⟨A.init, hA.1⟩).mpr ⟨[], (A'.toDetLTS hA'.1).path_refl _⟩
            delta := (A'.toDetLTS hA'.1).delta
            delta_mem := fun s e s' htr => by
              have hmem : (s.1, e.1, s'.1) ∈ edges' := (toDetLTS_hasEdge_iff hA' s s' e).mp htr
              have hs_vis : vis.getD s.1 false = true := hall' _ hmem
              obtain ⟨w, hw⟩ := (hvis_iff s).mp hs_vis
              have hs'_vis : vis.getD s'.1 false = true :=
                (hvis_iff s').mpr ⟨w ++ [e],
                  (A'.toDetLTS hA'.1).path_comp hw ((A'.toDetLTS hA'.1).path_single htr)⟩
              exact ⟨hs_vis, trivial, hs'_vis⟩ }
        have hBreach : B.IsReachable := by
          rintro ⟨s, hs⟩
          obtain ⟨w, hw⟩ := (hvis_iff s).mp hs
          obtain ⟨_, w', hp⟩ :=
            path_descend_subLTS (A' := A'.toDetLTS hA'.1) (B := B)
              (fun _ _ _ htr _ => htr) hw B.init_mem
          exact ⟨w', hp⟩
        have hBedge : B.IsEdgeRemoval := by
          refine ⟨hBreach, fun s e s' htr => ?_⟩
          have hmem : (s.1, e.1, s'.1) ∈ edges' := (toDetLTS_hasEdge_iff hA' s s' e).mp htr
          exact (toDetLTS_hasEdge_iff hA s s' e).mpr (List.mem_filter.mp hmem).1
        have hBrem : ∀ t : Fin A.numStates × Fin A.numEvents × Fin A.numStates,
            t ∈ B.removedEdges ↔ (t.1.1, t.2.1.1, t.2.2.1) ∈ K := by
          rintro ⟨s, e, s'⟩
          rw [SubLTS.mem_removedEdges_iff]
          have hBtr : B.HasEdge s e s' ↔ (A'.toDetLTS hA'.1).HasEdge s e s' := Iff.rfl
          rw [hBtr, toDetLTS_hasEdge_iff hA, toDetLTS_hasEdge_iff hA']
          simp only [List.mem_filter, not_contains_eq_true_iff]
          constructor
          · rintro ⟨hin, hnot⟩
            by_contra hnotK
            exact hnot ⟨hin, hnotK⟩
          · intro hK
            exact ⟨hKsub _ hK, fun h => h.2 hK⟩
        have hsep : B.toDetLTS.HasSepProp impl := by
          refine (compactFinLTS_hasSepProp_iff hA B
            (keepS := (List.range A.numStates).filter fun s => vis.getD s false)
            (keepE := List.range A.numEvents) (edges := edges')
            (List.nodup_range.filter _) List.nodup_range ?_ ?_ ?_ ?_ ?_
            (hA.2.2.2.filter _) impl).mp hchk
          · intro s; simp [B, s.2]
          · intro s hs; exact List.mem_range.mp (List.mem_filter.mp hs).1
          · intro e; simp [B, e.2]
          · intro e he; exact List.mem_range.mp he
          · intro t
            constructor
            · intro ht
              have hbd := hA'.2.1 t ht
              exact ⟨hbd.1, hbd.2.1, hbd.2.2, (toDetLTS_hasEdge_iff hA' ⟨t.1, hbd.1⟩
                ⟨t.2.2, hbd.2.2⟩ ⟨t.2.1, hbd.2.1⟩).mpr ht⟩
            · rintro ⟨hs, he, hs', htr⟩
              exact (toDetLTS_hasEdge_iff hA' ⟨t.1, hs⟩ ⟨t.2.2, hs'⟩ ⟨t.2.1, he⟩).mp htr
        exact ⟨hA, hAreach, B, hBedge, hBrem, hsep⟩
      · simp only [hall, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
    · rintro ⟨_, _, B, hBedge, hBrem, hsep⟩
      have hBdelta (s s' : Fin A.numStates) (e : Fin A.numEvents) :
          B.HasEdge s e s' ↔ (s.1, e.1, s'.1) ∈ edges' := by
        constructor
        · intro htr
          have hA_tr : (A.toDetLTS hA.1).HasEdge s e s' := hBedge.2 s e s' htr
          have hA_mem : (s.1, e.1, s'.1) ∈ A.edges := (toDetLTS_hasEdge_iff hA s s' e).mp hA_tr
          have hnotK : (s.1, e.1, s'.1) ∉ K := fun hK =>
            ((hBrem (s, e, s')).mpr hK).2 htr
          simp only [edges', List.mem_filter, not_contains_eq_true_iff]
          exact ⟨hA_mem, hnotK⟩
        · intro hmem
          simp only [edges', List.mem_filter, not_contains_eq_true_iff] at hmem
          have hA_tr : (A.toDetLTS hA.1).HasEdge s e s' :=
            (toDetLTS_hasEdge_iff hA s s' e).mpr hmem.1
          by_contra hnotB
          exact hmem.2 ((hBrem (s, e, s')).mp ⟨hA_tr, hnotB⟩)
      have hBstates (s : Fin A.numStates) : s ∈ B.states ↔ vis.getD s.1 false = true := by
        rw [hvis_iff s]
        constructor
        · intro hs
          obtain ⟨w, hw⟩ := hBedge.1 ⟨s, hs⟩
          exact ⟨w.map Subtype.val, path_lift_subLTS hw (fun u e v htr =>
            (toDetLTS_hasEdge_iff hA' u v e).mpr ((hBdelta u v e).mp htr))⟩
        · rintro ⟨w, hw⟩
          obtain ⟨hs, _, _⟩ := path_descend_subLTS (B := B)
            (fun u e v htr _ => (hBdelta u v e).mpr ((toDetLTS_hasEdge_iff hA' u v e).mp htr))
            hw B.init_mem
          exact hs
      have hall : (edges'.all fun t => vis.getD t.1 false) = true := by
        rw [List.all_eq_true]
        intro t ht
        have hbd := hA'.2.1 t ht
        have htr : B.HasEdge ⟨t.1, hbd.1⟩ ⟨t.2.1, hbd.2.1⟩ ⟨t.2.2, hbd.2.2⟩ :=
          (hBdelta _ _ _).mpr ht
        exact (hBstates ⟨t.1, hbd.1⟩).mp (B.delta_mem _ _ _ htr).1
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsepU : B.withUnivEvents.toDetLTS.HasSepProp impl :=
        (subLTS_hasSepProp_iff_univ_events B impl).mp hsep
      refine (compactFinLTS_hasSepProp_iff hA B.withUnivEvents
        (keepS := (List.range A.numStates).filter fun s => vis.getD s false)
        (keepE := List.range A.numEvents) (edges := edges')
        (List.nodup_range.filter _) List.nodup_range ?_ ?_ ?_ ?_ ?_
        (hA.2.2.2.filter _) impl).mpr hsepU
      · intro s; simp [SubLTS.withUnivEvents, hBstates s, s.2]
      · intro s hs; exact List.mem_range.mp (List.mem_filter.mp hs).1
      · intro e; simp [SubLTS.withUnivEvents, e.2]
      · intro e he; exact List.mem_range.mp he
      · intro t
        constructor
        · intro ht
          have hbd := hA'.2.1 t ht
          exact ⟨hbd.1, hbd.2.1, hbd.2.2, (hBdelta _ _ _).mpr ht⟩
        · rintro ⟨hs, he, hs', htr⟩
          exact (hBdelta ⟨t.1, hs⟩ ⟨t.2.2, hs'⟩ ⟨t.2.1, he⟩).mp htr
  · have hf : A.isValidBool = false := Bool.eq_false_iff.mpr hval
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hA, hAreach, _⟩
    exact hval ((isValidBool_eq_true_iff A).mpr ⟨hA, hAreach⟩)

theorem checkEventRemovalBool_eq_true_iff (impl : ImplKind) (A : FinLTS) (Erem : List ℕ) :
    checkEventRemovalBool impl A Erem = true ↔
      ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (A.toDetLTS h.1),
          B.IsEventRemoval ∧
          (∀ e : Fin A.numEvents, e ∈ B.removedEvents ↔ e.1 ∈ Erem) ∧
          B.toDetLTS.HasSepProp impl := by
  unfold checkEventRemovalBool
  by_cases hval : A.isValidBool = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hA, hAreach⟩ := (isValidBool_eq_true_iff A).mp hval
    set edges' := A.edges.filter fun t => !Erem.contains t.2.1
    set A' : FinLTS := ⟨A.numStates, A.numEvents, A.init, edges'⟩
    obtain ⟨hA', hvis_iff⟩ := subEdges_reachableMask_spec hA (fun t => !Erem.contains t.2.1)
    set vis := reachableMask A'
    constructor
    · intro hchk
      by_cases hall : (edges'.all fun t => vis.getD t.1 false) = true
      · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hall' : ∀ t ∈ edges', vis.getD t.1 false = true := List.all_eq_true.mp hall
        let B : SubLTS (A.toDetLTS hA.1) :=
          { states := {s | vis.getD s.1 false = true}
            events := {e | e.1 ∉ Erem}
            init_mem := (hvis_iff ⟨A.init, hA.1⟩).mpr ⟨[], (A'.toDetLTS hA'.1).path_refl _⟩
            delta := (A'.toDetLTS hA'.1).delta
            delta_mem := fun s e s' htr => by
              have hmem : (s.1, e.1, s'.1) ∈ edges' := (toDetLTS_hasEdge_iff hA' s s' e).mp htr
              have hs_vis : vis.getD s.1 false = true := hall' _ hmem
              obtain ⟨w, hw⟩ := (hvis_iff s).mp hs_vis
              have hs'_vis : vis.getD s'.1 false = true :=
                (hvis_iff s').mpr ⟨w ++ [e],
                  (A'.toDetLTS hA'.1).path_comp hw ((A'.toDetLTS hA'.1).path_single htr)⟩
              have he_not : e.1 ∉ Erem := by
                have hf := (List.mem_filter.mp hmem).2
                simpa using hf
              exact ⟨hs_vis, he_not, hs'_vis⟩ }
        have hBreach : B.IsReachable := by
          rintro ⟨s, hs⟩
          obtain ⟨w, hw⟩ := (hvis_iff s).mp hs
          obtain ⟨_, w', hp⟩ :=
            path_descend_subLTS (A' := A'.toDetLTS hA'.1) (B := B)
              (fun _ _ _ htr _ => htr) hw B.init_mem
          exact ⟨w', hp⟩
        have hBevent : B.IsEventRemoval := by
          refine ⟨hBreach, fun e he s s' => ?_⟩
          have hBtr : B.HasEdge s e s' ↔ (A'.toDetLTS hA'.1).HasEdge s e s' := Iff.rfl
          rw [hBtr, toDetLTS_hasEdge_iff hA', toDetLTS_hasEdge_iff hA]
          simp only [List.mem_filter, not_contains_eq_true_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, he⟩⟩
        have hBrem : ∀ e : Fin A.numEvents, e ∈ B.removedEvents ↔ e.1 ∈ Erem := by
          intro e; rw [SubLTS.mem_removedEvents_iff]; simp [B]
        have hsep : B.toDetLTS.HasSepProp impl := by
          refine (compactFinLTS_hasSepProp_iff hA B
            (keepS := (List.range A.numStates).filter fun s => vis.getD s false)
            (keepE := (List.range A.numEvents).filter fun e => !Erem.contains e)
            (edges := edges')
            (List.nodup_range.filter _) (List.nodup_range.filter _) ?_ ?_ ?_ ?_ ?_
            (hA.2.2.2.filter _) impl).mp hchk
          · intro s; simp [B, s.2]
          · intro s hs; exact List.mem_range.mp (List.mem_filter.mp hs).1
          · intro e; simp [B, e.2]
          · intro e he; exact List.mem_range.mp (List.mem_filter.mp he).1
          · intro t
            constructor
            · intro ht
              have hbd := hA'.2.1 t ht
              exact ⟨hbd.1, hbd.2.1, hbd.2.2, (toDetLTS_hasEdge_iff hA' ⟨t.1, hbd.1⟩
                ⟨t.2.2, hbd.2.2⟩ ⟨t.2.1, hbd.2.1⟩).mpr ht⟩
            · rintro ⟨hs, he, hs', htr⟩
              exact (toDetLTS_hasEdge_iff hA' ⟨t.1, hs⟩ ⟨t.2.2, hs'⟩ ⟨t.2.1, he⟩).mp htr
        exact ⟨hA, hAreach, B, hBevent, hBrem, hsep⟩
      · simp only [hall, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
    · rintro ⟨_, _, B, hBevent, hBrem, hsep⟩
      have hBev (e : Fin A.numEvents) : e ∈ B.events ↔ e.1 ∉ Erem := by
        have := hBrem e
        rw [SubLTS.mem_removedEvents_iff] at this
        tauto
      have hBdelta (s s' : Fin A.numStates) (e : Fin A.numEvents) :
          B.HasEdge s e s' ↔ (s.1, e.1, s'.1) ∈ edges' := by
        constructor
        · intro htr
          have he : e ∈ B.events := (B.delta_mem s e s' htr).2.1
          have hA_tr : (A.toDetLTS hA.1).HasEdge s e s' := (hBevent.2 e he s s').mp htr
          have hA_mem : (s.1, e.1, s'.1) ∈ A.edges := (toDetLTS_hasEdge_iff hA s s' e).mp hA_tr
          simp only [edges', List.mem_filter, not_contains_eq_true_iff]
          exact ⟨hA_mem, (hBev e).mp he⟩
        · intro hmem
          simp only [edges', List.mem_filter, not_contains_eq_true_iff] at hmem
          have he : e ∈ B.events := (hBev e).mpr hmem.2
          exact (hBevent.2 e he s s').mpr ((toDetLTS_hasEdge_iff hA s s' e).mpr hmem.1)
      have hBstates (s : Fin A.numStates) : s ∈ B.states ↔ vis.getD s.1 false = true := by
        rw [hvis_iff s]
        constructor
        · intro hs
          obtain ⟨w, hw⟩ := hBevent.1 ⟨s, hs⟩
          exact ⟨w.map Subtype.val, path_lift_subLTS hw (fun u e v htr =>
            (toDetLTS_hasEdge_iff hA' u v e).mpr ((hBdelta u v e).mp htr))⟩
        · rintro ⟨w, hw⟩
          obtain ⟨hs, _, _⟩ := path_descend_subLTS (B := B)
            (fun u e v htr _ => (hBdelta u v e).mpr ((toDetLTS_hasEdge_iff hA' u v e).mp htr))
            hw B.init_mem
          exact hs
      have hall : (edges'.all fun t => vis.getD t.1 false) = true := by
        rw [List.all_eq_true]
        intro t ht
        have hbd := hA'.2.1 t ht
        have htr : B.HasEdge ⟨t.1, hbd.1⟩ ⟨t.2.1, hbd.2.1⟩ ⟨t.2.2, hbd.2.2⟩ :=
          (hBdelta _ _ _).mpr ht
        exact (hBstates ⟨t.1, hbd.1⟩).mp (B.delta_mem _ _ _ htr).1
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine (compactFinLTS_hasSepProp_iff hA B
        (keepS := (List.range A.numStates).filter fun s => vis.getD s false)
        (keepE := (List.range A.numEvents).filter fun e => !Erem.contains e)
        (edges := edges')
        (List.nodup_range.filter _) (List.nodup_range.filter _) ?_ ?_ ?_ ?_ ?_
        (hA.2.2.2.filter _) impl).mpr hsep
      · intro s; simp [hBstates s, s.2]
      · intro s hs; exact List.mem_range.mp (List.mem_filter.mp hs).1
      · intro e; simp [hBev e, e.2]
      · intro e he; exact List.mem_range.mp (List.mem_filter.mp he).1
      · intro t
        constructor
        · intro ht
          have hbd := hA'.2.1 t ht
          exact ⟨hbd.1, hbd.2.1, hbd.2.2, (hBdelta _ _ _).mpr ht⟩
        · rintro ⟨hs, he, hs', htr⟩
          exact (hBdelta ⟨t.1, hs⟩ ⟨t.2.2, hs'⟩ ⟨t.2.1, he⟩).mp htr
  · have hf : A.isValidBool = false := Bool.eq_false_iff.mpr hval
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hA, hAreach, _⟩
    exact hval ((isValidBool_eq_true_iff A).mpr ⟨hA, hAreach⟩)

theorem checkStateRemovalBool_eq_true_iff (impl : ImplKind) (A : FinLTS) (Srem : List ℕ) :
    checkStateRemovalBool impl A Srem = true ↔
      ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable ∧
        ∃ B : SubLTS (A.toDetLTS h.1),
          B.IsStateRemoval ∧
          (∀ s : Fin A.numStates, s ∈ B.removedStates ↔ s.1 ∈ Srem) ∧
          B.toDetLTS.HasSepProp impl := by
  unfold checkStateRemovalBool
  by_cases hval : A.isValidBool = true
  · obtain ⟨hA, hAreach⟩ := (isValidBool_eq_true_iff A).mp hval
    by_cases hinit_rem : Srem.contains A.init = true
    · simp only [hval, Bool.not_true, hinit_rem, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
        false_iff]
      rintro ⟨_, _, B, _, hBrem, _⟩
      have h1 : ⟨A.init, hA.1⟩ ∈ B.removedStates :=
        (hBrem ⟨A.init, hA.1⟩).mpr (List.contains_iff_mem.mp hinit_rem)
      exact h1 B.init_mem
    · have hinit_f : Srem.contains A.init = false := Bool.eq_false_iff.mpr hinit_rem
      have hinit_not : A.init ∉ Srem := fun hm => hinit_rem (List.contains_iff_mem.mpr hm)
      simp only [hval, Bool.not_true, hinit_f, Bool.or_self]
      set edges' := A.edges.filter fun t => !Srem.contains t.1 && !Srem.contains t.2.2
      set A' : FinLTS := ⟨A.numStates, A.numEvents, A.init, edges'⟩
      obtain ⟨hA', hvis_iff⟩ :=
        subEdges_reachableMask_spec hA (fun t => !Srem.contains t.1 && !Srem.contains t.2.2)
      set vis := reachableMask A'
      constructor
      · intro hchk
        by_cases hall :
            ((List.range A.numStates).all fun s => vis.getD s false == !Srem.contains s) = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hvis_eq (s : Fin A.numStates) : vis.getD s.1 false = true ↔ s.1 ∉ Srem := by
            have h1 := List.all_eq_true.mp hall s.1 (List.mem_range.mpr s.2)
            simp only [beq_iff_eq] at h1
            rw [h1]
            simp
          let B : SubLTS (A.toDetLTS hA.1) :=
            { states := {s | s.1 ∉ Srem}
              events := Set.univ
              init_mem := hinit_not
              delta := (A'.toDetLTS hA'.1).delta
              delta_mem := fun s e s' htr => by
                have hmem : (s.1, e.1, s'.1) ∈ edges' := (toDetLTS_hasEdge_iff hA' s s' e).mp htr
                have hf := (List.mem_filter.mp hmem).2
                simp only [Bool.and_eq_true, not_contains_eq_true_iff] at hf
                exact ⟨hf.1, trivial, hf.2⟩ }
          have hBreach : B.IsReachable := by
            rintro ⟨s, hs⟩
            obtain ⟨w, hw⟩ := (hvis_iff s).mp ((hvis_eq s).mpr hs)
            obtain ⟨_, w', hp⟩ :=
              path_descend_subLTS (A' := A'.toDetLTS hA'.1) (B := B)
                (fun _ _ _ htr _ => htr) hw B.init_mem
            exact ⟨w', hp⟩
          have hBstate : B.IsStateRemoval := by
            refine ⟨hBreach, fun e _ s hs s' hs' => ?_, fun s e s' hAtr hnotB => ?_⟩
            · have hBtr : B.HasEdge s e s' ↔ (A'.toDetLTS hA'.1).HasEdge s e s' := Iff.rfl
              rw [hBtr, toDetLTS_hasEdge_iff hA', toDetLTS_hasEdge_iff hA]
              simp only [List.mem_filter, Bool.and_eq_true, not_contains_eq_true_iff]
              exact ⟨fun h => h.1, fun h => ⟨h, hs, hs'⟩⟩
            · by_contra hboth
              push Not at hboth
              apply hnotB
              have hBtr : B.HasEdge s e s' ↔ (A'.toDetLTS hA'.1).HasEdge s e s' := Iff.rfl
              rw [hBtr, toDetLTS_hasEdge_iff hA']
              simp only [List.mem_filter, Bool.and_eq_true, not_contains_eq_true_iff]
              exact ⟨(toDetLTS_hasEdge_iff hA s s' e).mp hAtr, hboth.1, hboth.2⟩
          have hBrem : ∀ s : Fin A.numStates, s ∈ B.removedStates ↔ s.1 ∈ Srem := by
            intro s; rw [SubLTS.mem_removedStates_iff]; simp [B]
          have hsep : B.toDetLTS.HasSepProp impl := by
            refine (compactFinLTS_hasSepProp_iff hA B
              (keepS := (List.range A.numStates).filter fun s => !Srem.contains s)
              (keepE := List.range A.numEvents) (edges := edges')
              (List.nodup_range.filter _) List.nodup_range ?_ ?_ ?_ ?_ ?_
              (hA.2.2.2.filter _) impl).mp hchk
            · intro s; simp [B, s.2]
            · intro s hs; exact List.mem_range.mp (List.mem_filter.mp hs).1
            · intro e; simp [B, e.2]
            · intro e he; exact List.mem_range.mp he
            · intro t
              constructor
              · intro ht
                have hbd := hA'.2.1 t ht
                exact ⟨hbd.1, hbd.2.1, hbd.2.2, (toDetLTS_hasEdge_iff hA' ⟨t.1, hbd.1⟩
                  ⟨t.2.2, hbd.2.2⟩ ⟨t.2.1, hbd.2.1⟩).mpr ht⟩
              · rintro ⟨hs, he, hs', htr⟩
                exact (toDetLTS_hasEdge_iff hA'
                  ⟨t.1, hs⟩ ⟨t.2.2, hs'⟩ ⟨t.2.1, he⟩).mp htr
          exact ⟨hA, hAreach, B, hBstate, hBrem, hsep⟩
        · simp only [hall, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
      · rintro ⟨_, _, B, hBstate, hBrem, hsep⟩
        have hBst (s : Fin A.numStates) : s ∈ B.states ↔ s.1 ∉ Srem := by
          have := hBrem s
          rw [SubLTS.mem_removedStates_iff] at this
          tauto
        have hBdelta (s s' : Fin A.numStates) (e : Fin A.numEvents) :
            B.HasEdge s e s' ↔ (s.1, e.1, s'.1) ∈ edges' := by
          constructor
          · intro htr
            have hm := B.delta_mem s e s' htr
            have hA_tr : (A.toDetLTS hA.1).HasEdge s e s' :=
              (hBstate.2.1 e hm.2.1 s hm.1 s' hm.2.2).mp htr
            simp only [edges', List.mem_filter, Bool.and_eq_true, not_contains_eq_true_iff]
            exact ⟨(toDetLTS_hasEdge_iff hA s s' e).mp hA_tr,
              (hBst s).mp hm.1, (hBst s').mp hm.2.2⟩
          · intro hmem
            simp only [edges', List.mem_filter, Bool.and_eq_true, not_contains_eq_true_iff] at hmem
            have hA_tr : (A.toDetLTS hA.1).HasEdge s e s' :=
              (toDetLTS_hasEdge_iff hA s s' e).mpr hmem.1
            by_contra hnotB
            rcases hBstate.2.2 s e s' hA_tr hnotB with hs | hs'
            · exact hs ((hBst s).mpr hmem.2.1)
            · exact hs' ((hBst s').mpr hmem.2.2)
        have hvis_eq (s : Fin A.numStates) : vis.getD s.1 false = true ↔ s.1 ∉ Srem := by
          rw [hvis_iff s, ← hBst s]
          constructor
          · rintro ⟨w, hw⟩
            obtain ⟨hs, _, _⟩ := path_descend_subLTS (B := B)
              (fun u e v htr _ => (hBdelta u v e).mpr ((toDetLTS_hasEdge_iff hA' u v e).mp htr))
              hw B.init_mem
            exact hs
          · intro hs
            obtain ⟨w, hw⟩ := hBstate.1 ⟨s, hs⟩
            exact ⟨w.map Subtype.val, path_lift_subLTS hw (fun u e v htr =>
              (toDetLTS_hasEdge_iff hA' u v e).mpr ((hBdelta u v e).mp htr))⟩
        have hall : ((List.range A.numStates).all fun s =>
            vis.getD s false == !Srem.contains s) = true := by
          rw [List.all_eq_true]
          intro s hs
          have hs' : s < A.numStates := List.mem_range.mp hs
          simp only [beq_iff_eq]
          cases hb : vis.getD s false with
          | true =>
            have hnot : s ∉ Srem := (hvis_eq ⟨s, hs'⟩).mp hb
            simp [hnot]
          | false =>
            have hin : s ∈ Srem := by
              by_contra hnot
              have := (hvis_eq ⟨s, hs'⟩).mpr hnot
              rw [hb] at this; cases this
            simp [hin]
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hsepU : B.withUnivEvents.toDetLTS.HasSepProp impl :=
          (subLTS_hasSepProp_iff_univ_events B impl).mp hsep
        refine (compactFinLTS_hasSepProp_iff hA B.withUnivEvents
          (keepS := (List.range A.numStates).filter fun s => !Srem.contains s)
          (keepE := List.range A.numEvents) (edges := edges')
          (List.nodup_range.filter _) List.nodup_range ?_ ?_ ?_ ?_ ?_
          (hA.2.2.2.filter _) impl).mpr hsepU
        · intro s; simp [SubLTS.withUnivEvents, hBst s, s.2]
        · intro s hs; exact List.mem_range.mp (List.mem_filter.mp hs).1
        · intro e; simp [SubLTS.withUnivEvents, e.2]
        · intro e he; exact List.mem_range.mp he
        · intro t
          constructor
          · intro ht
            have hbd := hA'.2.1 t ht
            exact ⟨hbd.1, hbd.2.1, hbd.2.2, (hBdelta _ _ _).mpr ht⟩
          · rintro ⟨hs, he, hs', htr⟩
            exact (hBdelta ⟨t.1, hs⟩ ⟨t.2.2, hs'⟩ ⟨t.2.1, he⟩).mp htr
  · have hf : A.isValidBool = false := Bool.eq_false_iff.mpr hval
    simp only [hf, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hA, hAreach, _⟩
    exact hval ((isValidBool_eq_true_iff A).mpr ⟨hA, hAreach⟩)

/-! ### Polynomial-time computability of the subset verifiers and NP membership -/

private lemma poly_findIdxNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => findIdxNat p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold findIdxNat
  set E := encPair (encList encUnary) encUnary
  have hl : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1) E (encList encUnary) :=
    fst (encList encUnary) encUnary
  have hx : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2) E encUnary :=
    snd (encList encUnary) encUnary
  have hfind : ComputableInPolyTime (fun p : List ℕ × ℕ =>
      (List.range p.1.length).find? fun i => decide (p.1.getD i 0 = p.2))
      E (encOption encUnary) := by
    refine findWithInput (range.comp ((length (enc := encUnary)).comp hl)) ?_
    exact unary_eq' (listGetDWithInput (hl.comp (fst E encUnary)) (snd E encUnary) 0)
      (hx.comp (fst E encUnary))
  exact (optionElimWithInput hfind (const 0) (snd E encUnary)).of_enc_eq fun p => by
    cases (List.range p.1.length).find? fun i => decide (p.1.getD i 0 = p.2) <;> rfl

private lemma poly_compactFinLTS :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List FinEdge =>
        compactFinLTS p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encUnary) (encList encUnary)) encUnary)
        (encList encFinEdge))
      encFinLTS := by
  unfold compactFinLTS
  set E0 := encPair (encList encUnary) (encList encUnary)
  set E1 := encPair E0 encUnary
  set E := encPair E1 (encList encFinEdge)
  have hS : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List FinEdge => p.1.1.1) E (encList encUnary) :=
    (fst (encList encUnary) (encList encUnary)).comp
      ((fst E0 encUnary).comp (fst E1 (encList encFinEdge)))
  have hE : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List FinEdge => p.1.1.2) E (encList encUnary) :=
    (snd (encList encUnary) (encList encUnary)).comp
      ((fst E0 encUnary).comp (fst E1 (encList encFinEdge)))
  have hinit : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List FinEdge => p.1.2) E encUnary :=
    (snd E0 encUnary).comp (fst E1 (encList encFinEdge))
  have hedges : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List FinEdge => p.2) E (encList encFinEdge) :=
    snd E1 (encList encFinEdge)
  have hnS := (length (enc := encUnary)).comp hS
  have hnE := (length (enc := encUnary)).comp hE
  have hinit' := poly_findIdxNat.comp (hS.prod hinit)
  have hedges' : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List FinEdge =>
        p.2.map fun t =>
          (findIdxNat p.1.1.1 t.1, findIdxNat p.1.1.2 t.2.1, findIdxNat p.1.1.1 t.2.2))
      E (encList encFinEdge) := by
    refine mapWithInput hedges ?_
    have ht1 := (fst encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge)
    have ht21 := (fst encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge))
    have ht22 := (snd encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge))
    have h1 := poly_findIdxNat.comp ((hS.comp (fst E encFinEdge)).prod ht1)
    have h2 := poly_findIdxNat.comp ((hE.comp (fst E encFinEdge)).prod ht21)
    have h3 := poly_findIdxNat.comp ((hS.comp (fst E encFinEdge)).prod ht22)
    exact h1.prod (h2.prod h3)
  exact encFinLTS_mk_polyTime hnS hnE hinit' hedges'

/-- `checkEdgeRemovalBool impl` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkEdgeRemovalBool (impl : ImplKind) :
    ComputableInPolyTime (fun p : FinLTS × List FinEdge => checkEdgeRemovalBool impl p.1 p.2)
      (encPair encFinLTS (encList encFinEdge)) encBool := by
  unfold checkEdgeRemovalBool
  set E := encPair encFinLTS (encList encFinEdge)
  have hA : ComputableInPolyTime (fun p : FinLTS × List FinEdge => p.1) E encFinLTS :=
    fst encFinLTS (encList encFinEdge)
  have hK : ComputableInPolyTime (fun p : FinLTS × List FinEdge => p.2) E (encList encFinEdge) :=
    snd encFinLTS (encList encFinEdge)
  refine (bool_not.comp (computableInPolyTime_isValidBool.comp hA)).ite' (const false) ?_
  have hedges' : ComputableInPolyTime (fun p : FinLTS × List FinEdge =>
      p.1.edges.filter fun t => !p.2.contains t) E (encList encFinEdge) :=
    filterWithInput (encFinLTS_edges_polyTime hA)
      (bool_not.comp
        (ComputableInPolyTime.contains (hK.comp (fst E encFinEdge)) (snd E encFinEdge)))
  have hA' : ComputableInPolyTime (fun p : FinLTS × List FinEdge =>
      (⟨p.1.numStates, p.1.numEvents, p.1.init, p.1.edges.filter fun t => !p.2.contains t⟩ :
        FinLTS)) E encFinLTS :=
    encFinLTS_mk_polyTime (encFinLTS_numStates_polyTime hA) (encFinLTS_numEvents_polyTime hA)
      (encFinLTS_init_polyTime hA) hedges'
  have hvis := computableInPolyTime_reachableMask.comp hA'
  have hall : ComputableInPolyTime (fun p : FinLTS × List FinEdge =>
      (p.1.edges.filter fun t => !p.2.contains t).all fun t =>
        (reachableMask ⟨p.1.numStates, p.1.numEvents, p.1.init,
          p.1.edges.filter fun t => !p.2.contains t⟩).getD t.1 false) E encBool :=
    allWithInput hedges' (bitsGetDWithInput (hvis.comp (fst E encFinEdge))
      ((fst encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge)) false)
  refine (bool_not.comp hall).ite' (const false) ?_
  have hkeepS : ComputableInPolyTime (fun p : FinLTS × List FinEdge =>
      (List.range p.1.numStates).filter fun s =>
        (reachableMask ⟨p.1.numStates, p.1.numEvents, p.1.init,
          p.1.edges.filter fun t => !p.2.contains t⟩).getD s false) E (encList encUnary) :=
    filterWithInput (range.comp (encFinLTS_numStates_polyTime hA))
      (bitsGetDWithInput (hvis.comp (fst E encUnary)) (snd E encUnary) false)
  have hkeepE := range.comp (encFinLTS_numEvents_polyTime hA)
  have hcomp := poly_compactFinLTS.comp
    (((hkeepS.prod hkeepE).prod (encFinLTS_init_polyTime hA)).prod hedges')
  exact (computableInPolyTime_hasSepPropBool impl).comp hcomp

/-- `checkEventRemovalBool impl` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkEventRemovalBool (impl : ImplKind) :
    ComputableInPolyTime (fun p : FinLTS × List ℕ => checkEventRemovalBool impl p.1 p.2)
      (encPair encFinLTS (encList encUnary)) encBool := by
  unfold checkEventRemovalBool
  set E := encPair encFinLTS (encList encUnary)
  have hA : ComputableInPolyTime (fun p : FinLTS × List ℕ => p.1) E encFinLTS :=
    fst encFinLTS (encList encUnary)
  have hEr : ComputableInPolyTime (fun p : FinLTS × List ℕ => p.2) E (encList encUnary) :=
    snd encFinLTS (encList encUnary)
  refine (bool_not.comp (computableInPolyTime_isValidBool.comp hA)).ite' (const false) ?_
  have hedges' : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      p.1.edges.filter fun t => !p.2.contains t.2.1) E (encList encFinEdge) :=
    filterWithInput (encFinLTS_edges_polyTime hA)
      (bool_not.comp (ComputableInPolyTime.contains (hEr.comp (fst E encFinEdge))
        ((fst encUnary encUnary).comp
          ((snd encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge)))))
  have hA' : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      (⟨p.1.numStates, p.1.numEvents, p.1.init, p.1.edges.filter fun t => !p.2.contains t.2.1⟩ :
        FinLTS)) E encFinLTS :=
    encFinLTS_mk_polyTime (encFinLTS_numStates_polyTime hA) (encFinLTS_numEvents_polyTime hA)
      (encFinLTS_init_polyTime hA) hedges'
  have hvis := computableInPolyTime_reachableMask.comp hA'
  have hall : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      (p.1.edges.filter fun t => !p.2.contains t.2.1).all fun t =>
        (reachableMask ⟨p.1.numStates, p.1.numEvents, p.1.init,
          p.1.edges.filter fun t => !p.2.contains t.2.1⟩).getD t.1 false) E encBool :=
    allWithInput hedges' (bitsGetDWithInput (hvis.comp (fst E encFinEdge))
      ((fst encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge)) false)
  refine (bool_not.comp hall).ite' (const false) ?_
  have hkeepS : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      (List.range p.1.numStates).filter fun s =>
        (reachableMask ⟨p.1.numStates, p.1.numEvents, p.1.init,
          p.1.edges.filter fun t => !p.2.contains t.2.1⟩).getD s false) E (encList encUnary) :=
    filterWithInput (range.comp (encFinLTS_numStates_polyTime hA))
      (bitsGetDWithInput (hvis.comp (fst E encUnary)) (snd E encUnary) false)
  have hkeepE : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      (List.range p.1.numEvents).filter fun e => !p.2.contains e) E (encList encUnary) :=
    filterWithInput (range.comp (encFinLTS_numEvents_polyTime hA))
      (bool_not.comp (ComputableInPolyTime.contains (hEr.comp (fst E encUnary)) (snd E encUnary)))
  have hcomp := poly_compactFinLTS.comp
    (((hkeepS.prod hkeepE).prod (encFinLTS_init_polyTime hA)).prod hedges')
  exact (computableInPolyTime_hasSepPropBool impl).comp hcomp

/-- `checkStateRemovalBool impl` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkStateRemovalBool (impl : ImplKind) :
    ComputableInPolyTime (fun p : FinLTS × List ℕ => checkStateRemovalBool impl p.1 p.2)
      (encPair encFinLTS (encList encUnary)) encBool := by
  unfold checkStateRemovalBool
  set E := encPair encFinLTS (encList encUnary)
  have hA : ComputableInPolyTime (fun p : FinLTS × List ℕ => p.1) E encFinLTS :=
    fst encFinLTS (encList encUnary)
  have hSr : ComputableInPolyTime (fun p : FinLTS × List ℕ => p.2) E (encList encUnary) :=
    snd encFinLTS (encList encUnary)
  have hbad := bool_or.comp
    ((bool_not.comp (computableInPolyTime_isValidBool.comp hA)).prod
      (ComputableInPolyTime.contains hSr (encFinLTS_init_polyTime hA)))
  refine hbad.ite' (const false) ?_
  have hedges' : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      p.1.edges.filter fun t => !p.2.contains t.1 && !p.2.contains t.2.2) E (encList encFinEdge) :=
    filterWithInput (encFinLTS_edges_polyTime hA)
      (bool_and.comp
        ((bool_not.comp (ComputableInPolyTime.contains (hSr.comp (fst E encFinEdge))
          ((fst encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge)))).prod
         (bool_not.comp (ComputableInPolyTime.contains (hSr.comp (fst E encFinEdge))
          ((snd encUnary encUnary).comp
            ((snd encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge)))))))
  have hA' : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      (⟨p.1.numStates, p.1.numEvents, p.1.init,
        p.1.edges.filter fun t => !p.2.contains t.1 && !p.2.contains t.2.2⟩ : FinLTS))
      E encFinLTS :=
    encFinLTS_mk_polyTime (encFinLTS_numStates_polyTime hA) (encFinLTS_numEvents_polyTime hA)
      (encFinLTS_init_polyTime hA) hedges'
  have hvis := computableInPolyTime_reachableMask.comp hA'
  have hall : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      (List.range p.1.numStates).all fun s =>
        (reachableMask ⟨p.1.numStates, p.1.numEvents, p.1.init,
          p.1.edges.filter fun t => !p.2.contains t.1 && !p.2.contains t.2.2⟩).getD s false ==
          !p.2.contains s) E encBool := by
    refine allWithInput (range.comp (encFinLTS_numStates_polyTime hA)) ?_
    have b1 := bitsGetDWithInput (hvis.comp (fst E encUnary)) (snd E encUnary) false
    have b2 := bool_not.comp
      (ComputableInPolyTime.contains (hSr.comp (fst E encUnary)) (snd E encUnary))
    exact (bool_or.comp ((bool_and.comp (b1.prod b2)).prod
      (bool_and.comp ((bool_not.comp b1).prod (bool_not.comp b2))))).of_enc_eq fun q => by
      dsimp only [Function.comp_apply]
      cases (reachableMask _).getD q.2 false <;> cases q.1.2.contains q.2 <;> rfl
  refine (bool_not.comp hall).ite' (const false) ?_
  have hkeepS : ComputableInPolyTime (fun p : FinLTS × List ℕ =>
      (List.range p.1.numStates).filter fun s => !p.2.contains s) E (encList encUnary) :=
    filterWithInput (range.comp (encFinLTS_numStates_polyTime hA))
      (bool_not.comp (ComputableInPolyTime.contains (hSr.comp (fst E encUnary)) (snd E encUnary)))
  have hkeepE := range.comp (encFinLTS_numEvents_polyTime hA)
  have hcomp := poly_compactFinLTS.comp
    (((hkeepS.prod hkeepE).prod (encFinLTS_init_polyTime hA)).prod hedges')
  exact (computableInPolyTime_hasSepPropBool impl).comp hcomp

private lemma ncard_eq_finset_card_of_equiv {α β : Type*}
    {S : Set α} {T : Finset β} (f : α → β) (hf : Function.Injective f)
    (hmem : ∀ a, a ∈ S ↔ f a ∈ T) (hsurj : ∀ b ∈ T, ∃ a, f a = b) :
    S.ncard = T.card := by
  classical
  have himg : f '' S = (T : Set β) := by
    ext b
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (hmem a).mp ha
    · intro hb; obtain ⟨a, rfl⟩ := hsurj b hb; exact ⟨a, (hmem a).mpr hb, rfl⟩
  rw [← Set.ncard_image_of_injective S hf, himg, Set.ncard_coe_finset]

/-- **NP membership for all nine removal decision problems** (Sections 3, 4, and 5). -/
theorem RemovalProblem_mem_NP (mod : ModKind) (impl : ImplKind) :
    RemovalProblem mod impl ∈ NP encRemovalInstance := by
  classical
  cases mod with
  | edge =>
    have hmem := mem_NP_of_subsetWitness (encγ := encFinEdge)
      (vs := fun p : FinLTS × ℕ => p.1.edges)
      (encFinLTS_edges_polyTime (fst encFinLTS encNat))
      (check := fun q : (FinLTS × ℕ) × List FinEdge =>
        decide (q.2.length ≤ q.1.2) && checkEdgeRemovalBool impl q.1.1 q.2)
      (by
        have hlen := unary_to_binary.comp
          ((length (enc := encFinEdge)).comp (snd encRemovalInstance (encList encFinEdge)))
        have hκ := (snd encFinLTS encNat).comp (fst encRemovalInstance (encList encFinEdge))
        have hchk := (computableInPolyTime_checkEdgeRemovalBool impl).comp
          (((fst encFinLTS encNat).comp (fst encRemovalInstance (encList encFinEdge))).prod
            (snd encRemovalInstance (encList encFinEdge)))
        exact bool_and.comp ((binary_le' hlen hκ).prod hchk))
      (P := fun p S =>
        S.card ≤ p.2 ∧
        ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
          ∃ B : SubLTS (p.1.toDetLTS h.1),
            B.IsEdgeRemoval ∧
            (∀ t : Fin p.1.numStates × Fin p.1.numEvents × Fin p.1.numStates,
              t ∈ B.removedEdges ↔ (t.1.1, t.2.1.1, t.2.2.1) ∈ S) ∧
            B.toDetLTS.HasSepProp impl)
      (fun p l hnd hsub => by
        rw [Bool.and_eq_true, decide_eq_true_eq, List.toFinset_card_of_nodup hnd,
          checkEdgeRemovalBool_eq_true_iff impl p.1 l hsub]
        simp only [List.mem_toFinset])
    convert hmem using 1
    ext ⟨A, κ⟩
    simp only [RemovalProblem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hAr, B, hBe, hcard, hsep⟩
      let S : Finset FinEdge := (A.edges.filter fun t =>
        if ht : t.1 < A.numStates ∧ t.2.1 < A.numEvents ∧ t.2.2 < A.numStates then
          decide ((⟨t.1, ht.1⟩, ⟨t.2.1, ht.2.1⟩, ⟨t.2.2, ht.2.2⟩) ∈ B.removedEdges)
        else false).toFinset
      have hSsub : ∀ t ∈ S, t ∈ A.edges := fun t ht =>
        (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
      have hmem_S (t : Fin A.numStates × Fin A.numEvents × Fin A.numStates) :
          t ∈ B.removedEdges ↔ (t.1.1, t.2.1.1, t.2.2.1) ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_filter, t.1.2, t.2.1.2, t.2.2.2, and_self,
          ↓reduceDIte, decide_eq_true_eq]
        constructor
        · intro ht
          exact ⟨(toDetLTS_hasEdge_iff hA t.1 t.2.2 t.2.1).mp ht.1, ht⟩
        · intro h; exact h.2
      have hcard_eq : B.removedEdges.ncard = S.card := by
        refine ncard_eq_finset_card_of_equiv
          (fun t : Fin A.numStates × Fin A.numEvents × Fin A.numStates =>
            (t.1.1, t.2.1.1, t.2.2.1))
          (fun a b hab => by
            simp only [Prod.mk.injEq] at hab
            exact Prod.ext (Fin.ext hab.1) (Prod.ext (Fin.ext hab.2.1) (Fin.ext hab.2.2)))
          hmem_S fun b hb => ?_
        have hbd := hA.2.1 b (hSsub b hb)
        exact ⟨(⟨b.1, hbd.1⟩, ⟨b.2.1, hbd.2.1⟩, ⟨b.2.2, hbd.2.2⟩), rfl⟩
      exact ⟨S, hSsub, hcard_eq ▸ hcard, hA, hAr, B, hBe, hmem_S, hsep⟩
    · rintro ⟨S, hSsub, hScard, hA, hAr, B, hBe, hmem_S, hsep⟩
      have hcard_eq : B.removedEdges.ncard = S.card := by
        refine ncard_eq_finset_card_of_equiv
          (fun t : Fin A.numStates × Fin A.numEvents × Fin A.numStates =>
            (t.1.1, t.2.1.1, t.2.2.1))
          (fun a b hab => by
            simp only [Prod.mk.injEq] at hab
            exact Prod.ext (Fin.ext hab.1) (Prod.ext (Fin.ext hab.2.1) (Fin.ext hab.2.2)))
          hmem_S fun b hb => ?_
        have hbd := hA.2.1 b (hSsub b hb)
        exact ⟨(⟨b.1, hbd.1⟩, ⟨b.2.1, hbd.2.1⟩, ⟨b.2.2, hbd.2.2⟩), rfl⟩
      exact ⟨hA, hAr, B, hBe, hcard_eq.symm ▸ hScard, hsep⟩
  | event =>
    have hmem := mem_NP_of_subsetWitness (encγ := encUnary)
      (vs := fun p : FinLTS × ℕ => List.range p.1.numEvents)
      (range.comp (encFinLTS_numEvents_polyTime (fst encFinLTS encNat)))
      (check := fun q : (FinLTS × ℕ) × List ℕ =>
        decide (q.2.length ≤ q.1.2) && checkEventRemovalBool impl q.1.1 q.2)
      (by
        have hlen := unary_to_binary.comp
          ((length (enc := encUnary)).comp (snd encRemovalInstance (encList encUnary)))
        have hκ := (snd encFinLTS encNat).comp (fst encRemovalInstance (encList encUnary))
        have hchk := (computableInPolyTime_checkEventRemovalBool impl).comp
          (((fst encFinLTS encNat).comp (fst encRemovalInstance (encList encUnary))).prod
            (snd encRemovalInstance (encList encUnary)))
        exact bool_and.comp ((binary_le' hlen hκ).prod hchk))
      (P := fun p S =>
        S.card ≤ p.2 ∧
        ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
          ∃ B : SubLTS (p.1.toDetLTS h.1),
            B.IsEventRemoval ∧
            (∀ e : Fin p.1.numEvents, e ∈ B.removedEvents ↔ e.1 ∈ S) ∧
            B.toDetLTS.HasSepProp impl)
      (fun p l hnd _ => by
        rw [Bool.and_eq_true, decide_eq_true_eq, List.toFinset_card_of_nodup hnd,
          checkEventRemovalBool_eq_true_iff impl p.1 l]
        simp only [List.mem_toFinset])
    convert hmem using 1
    ext ⟨A, κ⟩
    simp only [RemovalProblem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hAr, B, hBe, hcard, hsep⟩
      let S : Finset ℕ := ((List.range A.numEvents).filter fun e =>
        if he : e < A.numEvents then decide (⟨e, he⟩ ∈ B.removedEvents) else false).toFinset
      have hSsub : ∀ e ∈ S, e ∈ List.range A.numEvents := fun e he =>
        (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      have hmem_S (e : Fin A.numEvents) : e ∈ B.removedEvents ↔ e.1 ∈ S := by
        simp [S, e.2]
      have hcard_eq : B.removedEvents.ncard = S.card :=
        ncard_eq_finset_card_of_equiv Fin.val Fin.val_injective hmem_S fun b hb =>
          ⟨⟨b, List.mem_range.mp (hSsub b hb)⟩, rfl⟩
      exact ⟨S, hSsub, hcard_eq ▸ hcard, hA, hAr, B, hBe, hmem_S, hsep⟩
    · rintro ⟨S, hSsub, hScard, hA, hAr, B, hBe, hmem_S, hsep⟩
      have hcard_eq : B.removedEvents.ncard = S.card :=
        ncard_eq_finset_card_of_equiv Fin.val Fin.val_injective hmem_S fun b hb =>
          ⟨⟨b, List.mem_range.mp (hSsub b hb)⟩, rfl⟩
      exact ⟨hA, hAr, B, hBe, hcard_eq.symm ▸ hScard, hsep⟩
  | state =>
    have hmem := mem_NP_of_subsetWitness (encγ := encUnary)
      (vs := fun p : FinLTS × ℕ => List.range p.1.numStates)
      (range.comp (encFinLTS_numStates_polyTime (fst encFinLTS encNat)))
      (check := fun q : (FinLTS × ℕ) × List ℕ =>
        decide (q.2.length ≤ q.1.2) && checkStateRemovalBool impl q.1.1 q.2)
      (by
        have hlen := unary_to_binary.comp
          ((length (enc := encUnary)).comp (snd encRemovalInstance (encList encUnary)))
        have hκ := (snd encFinLTS encNat).comp (fst encRemovalInstance (encList encUnary))
        have hchk := (computableInPolyTime_checkStateRemovalBool impl).comp
          (((fst encFinLTS encNat).comp (fst encRemovalInstance (encList encUnary))).prod
            (snd encRemovalInstance (encList encUnary)))
        exact bool_and.comp ((binary_le' hlen hκ).prod hchk))
      (P := fun p S =>
        S.card ≤ p.2 ∧
        ∃ h : p.1.WellFormed, (p.1.toDetLTS h.1).IsReachable ∧
          ∃ B : SubLTS (p.1.toDetLTS h.1),
            B.IsStateRemoval ∧
            (∀ s : Fin p.1.numStates, s ∈ B.removedStates ↔ s.1 ∈ S) ∧
            B.toDetLTS.HasSepProp impl)
      (fun p l hnd _ => by
        rw [Bool.and_eq_true, decide_eq_true_eq, List.toFinset_card_of_nodup hnd,
          checkStateRemovalBool_eq_true_iff impl p.1 l]
        simp only [List.mem_toFinset])
    convert hmem using 1
    ext ⟨A, κ⟩
    simp only [RemovalProblem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hAr, B, hBs, hcard, hsep⟩
      let S : Finset ℕ := ((List.range A.numStates).filter fun s =>
        if hs : s < A.numStates then decide (⟨s, hs⟩ ∈ B.removedStates) else false).toFinset
      have hSsub : ∀ s ∈ S, s ∈ List.range A.numStates := fun s hs =>
        (List.mem_filter.mp (List.mem_toFinset.mp hs)).1
      have hmem_S (s : Fin A.numStates) : s ∈ B.removedStates ↔ s.1 ∈ S := by
        simp [S, s.2]
      have hcard_eq : B.removedStates.ncard = S.card :=
        ncard_eq_finset_card_of_equiv Fin.val Fin.val_injective hmem_S fun b hb =>
          ⟨⟨b, List.mem_range.mp (hSsub b hb)⟩, rfl⟩
      exact ⟨S, hSsub, hcard_eq ▸ hcard, hA, hAr, B, hBs, hmem_S, hsep⟩
    · rintro ⟨S, hSsub, hScard, hA, hAr, B, hBs, hmem_S, hsep⟩
      have hcard_eq : B.removedStates.ncard = S.card :=
        ncard_eq_finset_card_of_equiv Fin.val Fin.val_injective hmem_S fun b hb =>
          ⟨⟨b, List.mem_range.mp (hSsub b hb)⟩, rfl⟩
      exact ⟨hA, hAr, B, hBs, hcard_eq.symm ▸ hScard, hsep⟩

end Papers.arxiv_2112_03605
