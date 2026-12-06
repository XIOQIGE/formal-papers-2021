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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Transition Systems, Petri Nets, Regions, and Separation Properties

This module formalizes Section 2 of Raymond Devillers and Ronny Tredup,
*"Some Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues"*
(`arXiv:2112.03605`).

## Main definitions

* `DetLTS`: deterministic labeled transition systems `A = (S, E, δ, ι)` with a bridge to
  `Cslib.LTS`.
* `DetLTS.IsSimulation`, `DetLTS.IsEmbedding`, `DetLTS.IsLanguageSimulation`, `DetLTS.IsIso`:
  simulations, embeddings, language-simulations, and isomorphisms.
* `SubLTS`, `SubLTS.IsEdgeRemoval`, `SubLTS.IsEventRemoval`, `SubLTS.IsStateRemoval`:
  reachable edge, event, and state removals of an LTS.
* `PetriNet`, `PetriNet.Fires`, `PetriNet.reachabilityGraph`: weighted Petri nets and their
  reachability graphs.
* `Region`, `Region.effect`, `synthesizedNet`: regions of an LTS, event effects, and synthesized
  Petri nets.
* `DetLTS.HasSSP`, `DetLTS.HasESSP`, `DetLTS.IsSSPWitness`, `DetLTS.IsESSPWitness`: state and
  event/state separation properties and region witnesses.
* `ImplKind`, `ModKind`: implementation kinds (embedding, language-simulation, realization) and
  modification kinds (edge, event, state removal).

## Main results

* `DetLTS.language_eq_of_isLanguageSimulation`: language-simulations preserve languages.
* `Region.effect_on_path`: Lemma 1 (`lem:effect_on_a_path`), relating support along a path to
  the sum of event effects.
* `DetLTS.embeds_synthesizedNet_iff`, `DetLTS.langSimulates_synthesizedNet_iff`,
  `DetLTS.isomorphic_synthesizedNet_iff`, `DetLTS.exists_embedding_petriNet_iff`,
  `DetLTS.exists_langSim_petriNet_iff`, `DetLTS.exists_realization_petriNet_iff`:
  Lemma 2 (`lem:badouel`), parts 1–3, characterizing Petri net implementability via SSP and ESSP.
* Examples 1–4 (`ex:modifications`, `ex:embedding`, `ex:not_essp`, `ex:removals`): concrete
  non-degenerate transition systems and witnesses from Figures 1–4.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
* E. Badouel, L. Bernardinello, and P. Darondeau, *Petri Net Synthesis*, Springer (2015).
-/

public section

namespace Papers.arxiv_2112_03605

/-! ### Transition systems and simulations -/

/-- A deterministic labeled transition system `A = (S, E, δ, ι)` (Definition 1). -/
@[ext]
structure DetLTS (S : Type*) (E : Type*) where
  /-- Partial transition function `δ : S × E ⇀ S`. -/
  delta : S → E → Option S
  /-- Initial state `ι ∈ S`. -/
  init : S

namespace DetLTS

variable {S S' E : Type*}

/-- Underlying `Cslib.LTS` whose transition relation is the graph of `delta`. -/
@[expose] def toCslibLTS (A : DetLTS S E) : Cslib.LTS S E where
  Tr s e s' := A.delta s e = some s'

/-- Edge predicate `s -e-> s' ∈ A`. -/
@[expose] def HasEdge (A : DetLTS S E) (s : S) (e : E) (s' : S) : Prop :=
  A.delta s e = some s'

theorem hasEdge_iff (A : DetLTS S E) (s : S) (e : E) (s' : S) :
    A.HasEdge s e s' ↔ A.delta s e = some s' :=
  Iff.rfl

/-- Occurrence predicate `s -e->` (`δ(s, e)` is defined). -/
@[expose] def Occurs (A : DetLTS S E) (s : S) (e : E) : Prop :=
  (A.delta s e).isSome

/-- Non-occurrence predicate `s -¬e->` (`δ(s, e)` is undefined). -/
@[expose] def NotOccurs (A : DetLTS S E) (s : S) (e : E) : Prop :=
  A.delta s e = none

theorem notOccurs_iff (A : DetLTS S E) (s : S) (e : E) :
    A.NotOccurs s e ↔ A.delta s e = none :=
  Iff.rfl

/-- Directed labeled path `s -w-> s'` in `A`, via `Cslib.LTS.MTr`. -/
@[expose] def Path (A : DetLTS S E) (s : S) (w : List E) (s' : S) : Prop :=
  A.toCslibLTS.MTr s w s'

/-- `A` is reachable if every state is reachable by a directed path from `A.init`. -/
@[expose] def IsReachable (A : DetLTS S E) : Prop :=
  ∀ s : S, ∃ w : List E, A.Path A.init w s

theorem isReachable_iff (A : DetLTS S E) :
    A.IsReachable ↔ ∀ s : S, ∃ w : List E, A.Path A.init w s :=
  Iff.rfl

/-- The language `L(A)` of words firing from `A.init`. -/
@[expose] def Language (A : DetLTS S E) : Set (List E) :=
  {w | ∃ s : S, A.Path A.init w s}

theorem occurs_iff_exists_hasEdge (A : DetLTS S E) (s : S) (e : E) :
    A.Occurs s e ↔ ∃ s', A.HasEdge s e s' := by
  simp [Occurs, HasEdge, Option.isSome_iff_exists]

theorem notOccurs_iff_forall_not_hasEdge (A : DetLTS S E) (s : S) (e : E) :
    A.NotOccurs s e ↔ ∀ s', ¬ A.HasEdge s e s' := by
  simp [NotOccurs, HasEdge, Option.eq_none_iff_forall_ne_some]

theorem hasEdge_unique {A : DetLTS S E} {s : S} {e : E} {s₁ s₂ : S}
    (h₁ : A.HasEdge s e s₁) (h₂ : A.HasEdge s e s₂) : s₁ = s₂ := by
  rw [HasEdge] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

theorem path_refl (A : DetLTS S E) (s : S) : A.Path s [] s :=
  Cslib.LTS.MTr.refl

theorem path_single {A : DetLTS S E} {s : S} {e : E} {s' : S} (h : A.HasEdge s e s') :
    A.Path s [e] s' :=
  Cslib.LTS.MTr.single A.toCslibLTS h

theorem path_cons {A : DetLTS S E} {s₁ s₂ s₃ : S} {e : E} {w : List E}
    (h₁ : A.HasEdge s₁ e s₂) (h₂ : A.Path s₂ w s₃) : A.Path s₁ (e :: w) s₃ :=
  Cslib.LTS.MTr.stepL h₁ h₂

theorem path_comp {A : DetLTS S E} {s₁ s₂ s₃ : S} {w₁ w₂ : List E}
    (h₁ : A.Path s₁ w₁ s₂) (h₂ : A.Path s₂ w₂ s₃) : A.Path s₁ (w₁ ++ w₂) s₃ :=
  Cslib.LTS.MTr.comp A.toCslibLTS h₁ h₂

theorem path_unique {A : DetLTS S E} {s s₁ s₂ : S} {w : List E}
    (h₁ : A.Path s w s₁) (h₂ : A.Path s w s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | refl => exact Cslib.LTS.MTr.nil_eq _ h₂
  | stepL hstep _ ih =>
    cases h₂ with
    | stepL hstep' hrest' =>
      obtain rfl := hasEdge_unique hstep hstep'
      exact ih hrest'

theorem nil_mem_language (A : DetLTS S E) : [] ∈ A.Language :=
  ⟨A.init, A.path_refl A.init⟩

/-- A simulation from `A` to `B` (Definition 2). -/
@[expose] def IsSimulation (A : DetLTS S E) (B : DetLTS S' E) (φ : S → S') : Prop :=
  φ A.init = B.init ∧ ∀ s e s', A.HasEdge s e s' → B.HasEdge (φ s) e (φ s')

/-- An embedding from `A` to `B` (`A ↪ B`, Definition 2). -/
@[expose] def IsEmbedding (A : DetLTS S E) (B : DetLTS S' E) (φ : S → S') : Prop :=
  A.IsSimulation B φ ∧ Function.Injective φ

/-- Existential embedding relation `A ↪ B`. -/
@[expose] def Embeds (A : DetLTS S E) (B : DetLTS S' E) : Prop :=
  ∃ φ, A.IsEmbedding B φ

/-- A language-simulation from `A` to `B` (`A ▷ B`, Definition 2). -/
@[expose] def IsLanguageSimulation (A : DetLTS S E) (B : DetLTS S' E) (φ : S → S') : Prop :=
  A.IsSimulation B φ ∧ ∀ s e, A.NotOccurs s e → B.NotOccurs (φ s) e

/-- Existential language-simulation relation `A ▷ B`. -/
@[expose] def LangSimulates (A : DetLTS S E) (B : DetLTS S' E) : Prop :=
  ∃ φ, A.IsLanguageSimulation B φ

/-- An isomorphism from `A` to `B` (`A ≅ B`, Definition 2). -/
@[expose] def IsIso (A : DetLTS S E) (B : DetLTS S' E) (φ : S → S') : Prop :=
  A.IsSimulation B φ ∧ Function.Bijective φ ∧
    ∀ s e s', A.HasEdge s e s' ↔ B.HasEdge (φ s) e (φ s')

/-- Existential isomorphism relation `A ≅ B`. -/
@[expose] def Isomorphic (A : DetLTS S E) (B : DetLTS S' E) : Prop :=
  ∃ φ, A.IsIso B φ

theorem IsSimulation.map_path {A : DetLTS S E} {B : DetLTS S' E} {φ : S → S'}
    (hφ : A.IsSimulation B φ) {s s' : S} {w : List E} (hp : A.Path s w s') :
    B.Path (φ s) w (φ s') := by
  induction hp with
  | refl => exact B.path_refl _
  | stepL hstep _ ih => exact B.path_cons (hφ.2 _ _ _ hstep) ih

theorem IsSimulation.unique_of_isReachable {A : DetLTS S E} {B : DetLTS S' E}
    (hA : A.IsReachable) {φ ψ : S → S'}
    (hφ : A.IsSimulation B φ) (hψ : A.IsSimulation B ψ) : φ = ψ := by
  funext s
  obtain ⟨w, hw⟩ := hA s
  have hp₁ : B.Path B.init w (φ s) := hφ.1 ▸ hφ.map_path hw
  have hp₂ : B.Path B.init w (ψ s) := hψ.1 ▸ hψ.map_path hw
  exact path_unique hp₁ hp₂

private theorem lift_path_of_isLanguageSimulation {S S' E : Type*} {A : DetLTS S E}
    {B : DetLTS S' E} {φ : S → S'} (hφ : A.IsLanguageSimulation B φ)
    {t₁ t : S'} {w : List E} (hp : B.Path t₁ w t) :
    ∀ s₁, φ s₁ = t₁ → ∃ s₂, A.Path s₁ w s₂ := by
  induction hp with
  | refl => intro s₁ _; exact ⟨s₁, A.path_refl s₁⟩
  | @stepL u e v w' _ hstep _ ih =>
    intro s₁ hst
    have hne : A.delta s₁ e ≠ none := by
      intro hnone
      have hbn : B.delta u e = none := hst ▸ hφ.2 s₁ e hnone
      exact Option.some_ne_none v (hstep.symm.trans hbn)
    obtain ⟨s₂, hs₂⟩ := Option.ne_none_iff_exists'.1 hne
    have hstep' : B.HasEdge u e (φ s₂) := hst ▸ hφ.1.2 s₁ e s₂ hs₂
    obtain ⟨s₃, hs₃⟩ := ih s₂ (hasEdge_unique hstep' hstep)
    exact ⟨s₃, A.path_cons hs₂ hs₃⟩

/-- Language-simulations preserve exact languages (`A ▷ B → L(A) = L(B)`). -/
theorem language_eq_of_isLanguageSimulation {A : DetLTS S E} {B : DetLTS S' E} {φ : S → S'}
    (hφ : A.IsLanguageSimulation B φ) : A.Language = B.Language := by
  ext w
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨φ s, hφ.1.1 ▸ hφ.1.map_path hs⟩
  · rintro ⟨t, ht⟩
    exact lift_path_of_isLanguageSimulation hφ ht A.init hφ.1.1

theorem IsIso.isEmbedding {A : DetLTS S E} {B : DetLTS S' E} {φ : S → S'}
    (h : A.IsIso B φ) : A.IsEmbedding B φ :=
  ⟨h.1, h.2.1.1⟩

theorem IsIso.isLanguageSimulation {A : DetLTS S E} {B : DetLTS S' E} {φ : S → S'}
    (h : A.IsIso B φ) : A.IsLanguageSimulation B φ := by
  refine ⟨h.1, fun s e hnone => ?_⟩
  rw [notOccurs_iff_forall_not_hasEdge] at hnone ⊢
  intro t ht
  obtain ⟨s', rfl⟩ := h.2.1.2 t
  exact hnone s' ((h.2.2 s e s').2 ht)

end DetLTS

/-! ### Sub-LTSs and edge, event, and state removals -/

/-- A sub-LTS `B = (S', E', δ', ι)` of `A = (S, E, δ, ι)` with `S' ⊆ S`, `E' ⊆ E`, `ι ∈ S'`. -/
@[ext]
structure SubLTS {S E : Type*} (A : DetLTS S E) where
  /-- Surviving states `S' ⊆ S`. -/
  states : Set S
  /-- Surviving events `E' ⊆ E`. -/
  events : Set E
  /-- The initial state `ι` belongs to `S'`. -/
  init_mem : A.init ∈ states
  /-- Partial transition function of the sub-LTS. -/
  delta : S → E → Option S
  /-- Every transition in `B` stays within `states` and `events`. -/
  delta_mem : ∀ s e s', delta s e = some s' → s ∈ states ∧ e ∈ events ∧ s' ∈ states

namespace SubLTS

variable {S E : Type*} {A : DetLTS S E}

/-- View a `SubLTS A` as a standalone `DetLTS` on its surviving states and events. -/
@[expose] def toDetLTS (B : SubLTS A) : DetLTS B.states B.events where
  delta s e :=
    match h : B.delta s.1 e.1 with
    | none => none
    | some s' => some ⟨s', (B.delta_mem s.1 e.1 s' h).2.2⟩
  init := ⟨A.init, B.init_mem⟩

/-- Edge predicate `s -e-> s' ∈ B`. -/
@[expose] def HasEdge (B : SubLTS A) (s : S) (e : E) (s' : S) : Prop :=
  B.delta s e = some s'

theorem hasEdge_iff (B : SubLTS A) (s : S) (e : E) (s' : S) :
    B.HasEdge s e s' ↔ B.delta s e = some s' :=
  Iff.rfl

theorem toDetLTS_init (B : SubLTS A) : B.toDetLTS.init = ⟨A.init, B.init_mem⟩ :=
  rfl

theorem toDetLTS_hasEdge_iff (B : SubLTS A) (s : B.states) (e : B.events) (s' : B.states) :
    B.toDetLTS.HasEdge s e s' ↔ B.HasEdge s.1 e.1 s'.1 := by
  simp only [DetLTS.HasEdge, toDetLTS, HasEdge]
  split
  · rename_i h
    simp [h]
  · rename_i u h
    simp [h, Subtype.ext_iff]

theorem toDetLTS_notOccurs_iff (B : SubLTS A) (s : B.states) (e : B.events) :
    B.toDetLTS.NotOccurs s e ↔ B.delta s.1 e.1 = none := by
  simp only [DetLTS.NotOccurs, toDetLTS]
  split <;> rename_i h <;> simp [h]

/-- Reachability of the sub-LTS `B`. -/
@[expose] def IsReachable (B : SubLTS A) : Prop :=
  B.toDetLTS.IsReachable

/-- Reachable edge removal of `A` (Definition 3). -/
@[expose] def IsEdgeRemoval (B : SubLTS A) : Prop :=
  B.IsReachable ∧ ∀ s e s', B.HasEdge s e s' → A.HasEdge s e s'

/-- Set `𝔎` of edges removed from `A` to obtain `B` (Definition 3). -/
@[expose] def removedEdges (B : SubLTS A) : Set (S × E × S) :=
  {t | A.HasEdge t.1 t.2.1 t.2.2 ∧ ¬ B.HasEdge t.1 t.2.1 t.2.2}

theorem mem_removedEdges_iff (B : SubLTS A) (t : S × E × S) :
    t ∈ B.removedEdges ↔ A.HasEdge t.1 t.2.1 t.2.2 ∧ ¬ B.HasEdge t.1 t.2.1 t.2.2 :=
  Iff.rfl

/-- Reachable event removal of `A` (Definition 4). -/
@[expose] def IsEventRemoval (B : SubLTS A) : Prop :=
  B.IsReachable ∧ ∀ e ∈ B.events, ∀ s s', B.HasEdge s e s' ↔ A.HasEdge s e s'

/-- Set `𝔈 = E \ E'` of events removed from `A` to obtain `B` (Definition 4). -/
@[expose] def removedEvents (B : SubLTS A) : Set E :=
  {e | e ∉ B.events}

theorem mem_removedEvents_iff (B : SubLTS A) (e : E) :
    e ∈ B.removedEvents ↔ e ∉ B.events :=
  Iff.rfl

/-- Reachable state removal of `A` (Definition 5). -/
@[expose] def IsStateRemoval (B : SubLTS A) : Prop :=
  B.IsReachable ∧
    (∀ e ∈ B.events, ∀ s ∈ B.states, ∀ s' ∈ B.states, B.HasEdge s e s' ↔ A.HasEdge s e s') ∧
    (∀ s e s', A.HasEdge s e s' → ¬ B.HasEdge s e s' → s ∉ B.states ∨ s' ∉ B.states)

/-- Set `𝔖 = S \ S'` of states removed from `A` to obtain `B` (Definition 5). -/
@[expose] def removedStates (B : SubLTS A) : Set S :=
  {s | s ∉ B.states}

theorem mem_removedStates_iff (B : SubLTS A) (s : S) :
    s ∈ B.removedStates ↔ s ∉ B.states :=
  Iff.rfl

/-- Every event removal is an edge removal. -/
theorem IsEventRemoval.isEdgeRemoval {B : SubLTS A} (h : B.IsEventRemoval) : B.IsEdgeRemoval :=
  ⟨h.1, fun s e s' hb => (h.2 e (B.delta_mem s e s' hb).2.1 s s').1 hb⟩

/-- Every state removal is an edge removal. -/
theorem IsStateRemoval.isEdgeRemoval {B : SubLTS A} (h : B.IsStateRemoval) : B.IsEdgeRemoval :=
  ⟨h.1, fun s e s' hb =>
    let hm := B.delta_mem s e s' hb
    (h.2.1 e hm.2.1 s hm.1 s' hm.2.2).1 hb⟩

end SubLTS

/-! ### Petri nets and implementations -/

/-- A weighted Petri net `N = (P, T, f, M₀)` (Definition 6). -/
@[ext]
structure PetriNet (P : Type*) (T : Type*) where
  /-- Flow weight `f(p, t)` from place `p` to transition `t`. -/
  pre : P → T → ℕ
  /-- Flow weight `f(t, p)` from transition `t` to place `p`. -/
  post : T → P → ℕ
  /-- Initial marking `M₀ : P → ℕ`. -/
  init : P → ℕ

namespace PetriNet

variable {P T : Type*}

/-- Transition `t` is enabled at marking `M` (`M -t->`). -/
@[expose] def Enabled (N : PetriNet P T) (M : P → ℕ) (t : T) : Prop :=
  ∀ p, N.pre p t ≤ M p

/-- Resulting marking after firing `t` at `M`. -/
@[expose] def fire (N : PetriNet P T) (M : P → ℕ) (t : T) : P → ℕ :=
  fun p => M p - N.pre p t + N.post t p

/-- Firing relation `M -t-> M'` (Definition 6). -/
@[expose] def Fires (N : PetriNet P T) (M : P → ℕ) (t : T) (M' : P → ℕ) : Prop :=
  N.Enabled M t ∧ M' = N.fire M t

/-- Underlying `Cslib.LTS` on all markings `P → ℕ`. -/
@[expose] def toCslibLTS (N : PetriNet P T) : Cslib.LTS (P → ℕ) T where
  Tr := N.Fires

/-- Reachability set `RS(N)` (Definition 6). -/
@[expose] def ReachableMarking (N : PetriNet P T) (M : P → ℕ) : Prop :=
  ∃ w : List T, N.toCslibLTS.MTr N.init w M

theorem init_reachable (N : PetriNet P T) : N.ReachableMarking N.init :=
  ⟨[], Cslib.LTS.MTr.refl⟩

theorem fire_reachable {N : PetriNet P T} {M : P → ℕ} {t : T}
    (hM : N.ReachableMarking M) (he : N.Enabled M t) :
    N.ReachableMarking (N.fire M t) := by
  obtain ⟨w, hw⟩ := hM
  exact ⟨w ++ [t], Cslib.LTS.MTr.stepR N.toCslibLTS hw ⟨he, rfl⟩⟩

/-- The reachability graph `A_N = (RS(N), T, δ, M₀)` of a Petri net `N` (Definition 6). -/
noncomputable def reachabilityGraph (N : PetriNet P T) :
    DetLTS {M : P → ℕ // N.ReachableMarking M} T where
  delta M t := by
    classical
    exact if h : N.Enabled M.1 t then some ⟨N.fire M.1 t, N.fire_reachable M.2 h⟩ else none
  init := ⟨N.init, N.init_reachable⟩

theorem reachabilityGraph_hasEdge_iff (N : PetriNet P T)
    (M M' : {M : P → ℕ // N.ReachableMarking M}) (t : T) :
    N.reachabilityGraph.HasEdge M t M' ↔ N.Fires M.1 t M'.1 := by
  classical
  simp only [DetLTS.HasEdge, reachabilityGraph, Fires]
  split_ifs with h
  · simp [Subtype.ext_iff, eq_comm, h]
  · simp [h]

theorem reachabilityGraph_notOccurs_iff (N : PetriNet P T)
    (M : {M : P → ℕ // N.ReachableMarking M}) (t : T) :
    N.reachabilityGraph.NotOccurs M t ↔ ¬ N.Enabled M.1 t := by
  classical
  simp only [DetLTS.NotOccurs, reachabilityGraph]
  split_ifs with h <;> simp [h]

private theorem reachabilityGraph_path_of_mtr (N : PetriNet P T) {M₁ M : P → ℕ} {w : List T}
    (htr : N.toCslibLTS.MTr M₁ w M) :
    ∀ (hM₁ : N.ReachableMarking M₁) (hM : N.ReachableMarking M),
      N.reachabilityGraph.Path ⟨M₁, hM₁⟩ w ⟨M, hM⟩ := by
  induction htr with
  | refl => intro hM₁ hM; exact N.reachabilityGraph.path_refl _
  | @stepL u t v w' _ hstep _ ih =>
    intro hM₁ hM
    have hv : N.ReachableMarking v := by
      rw [hstep.2]
      exact N.fire_reachable hM₁ hstep.1
    exact N.reachabilityGraph.path_cons
      ((N.reachabilityGraph_hasEdge_iff ⟨u, hM₁⟩ ⟨v, hv⟩ t).2 hstep) (ih hv hM)

theorem reachabilityGraph_isReachable (N : PetriNet P T) : N.reachabilityGraph.IsReachable := by
  rintro ⟨M, w, hw⟩
  exact ⟨w, reachabilityGraph_path_of_mtr N hw N.init_reachable ⟨w, hw⟩⟩

end PetriNet

/-- The three implementation kinds (Definition 7). -/
inductive ImplKind where
  /-- Embedding (`A ↪ A_N`). -/
  | embedding
  /-- Language-simulation (`A ▷ A_N`). -/
  | langSim
  /-- Realization (`A ≅ A_N`). -/
  | realization
  deriving DecidableEq, Repr

/-- The three LTS modification kinds. -/
inductive ModKind where
  /-- Edge removal. -/
  | edge
  /-- Event removal. -/
  | event
  /-- State removal. -/
  | state
  deriving DecidableEq, Repr

/-- Whether Petri net `N` implements `A` according to `kind` (Definition 7). -/
@[expose] def Implements {S E P : Type*} (kind : ImplKind) (A : DetLTS S E)
    (N : PetriNet P E) : Prop :=
  match kind with
  | .embedding => A.Embeds N.reachabilityGraph
  | .langSim => A.LangSimulates N.reachabilityGraph
  | .realization => A.Isomorphic N.reachabilityGraph

/-! ### Regions, effects, synthesized nets, and separation properties -/

/-- A region `R = (sup, con, pro)` of an LTS `A` (Definition 8). -/
@[ext]
structure Region {S E : Type*} (A : DetLTS S E) where
  /-- Support map `sup : S → ℕ`. -/
  sup : S → ℕ
  /-- Consume map `con : E → ℕ`. -/
  con : E → ℕ
  /-- Produce map `pro : E → ℕ`. -/
  pro : E → ℕ
  /-- Consumption bound along every edge. -/
  edge_le : ∀ s e s', A.HasEdge s e s' → con e ≤ sup s
  /-- Token conservation along every edge. -/
  edge_eq : ∀ s e s', A.HasEdge s e s' → sup s' = sup s - con e + pro e

namespace Region

variable {S E : Type*} {A : DetLTS S E}

/-- The integer effect `eff(e) = -con(e) + pro(e)` of event `e` in region `R` (Definition 9). -/
@[expose] def effect (R : Region A) (e : E) : ℤ :=
  -(R.con e : ℤ) + (R.pro e : ℤ)

theorem effect_eq (R : Region A) (e : E) :
    R.effect e = -(R.con e : ℤ) + (R.pro e : ℤ) :=
  rfl

theorem sup_eq_add_effect (R : Region A) {s s' : S} {e : E} (h : A.HasEdge s e s') :
    (R.sup s' : ℤ) = (R.sup s : ℤ) + R.effect e := by
  have hle := R.edge_le s e s' h
  have heq := R.edge_eq s e s' h
  simp only [effect]
  omega

/-- **Lemma 1 (`lem:effect_on_a_path`)**: along any directed path `s₀ -w-> sₙ`,
`sup(sₙ) = sup(s₀) + ∑_{e ∈ w} eff(e)`. -/
theorem effect_on_path (R : Region A) {s₀ sₙ : S} {w : List E} (h : A.Path s₀ w sₙ) :
    (R.sup sₙ : ℤ) = (R.sup s₀ : ℤ) + (w.map R.effect).sum := by
  induction h with
  | refl => simp
  | stepL hstep _ ih =>
    rename_i u e v w'
    have h1 := R.sup_eq_add_effect hstep
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Two regions of a reachable LTS with equal `sup(ι)`, `con`, and `pro` are equal (Remark 1). -/
theorem ext_of_isReachable (hA : A.IsReachable) {R₁ R₂ : Region A}
    (hinit : R₁.sup A.init = R₂.sup A.init) (hcon : R₁.con = R₂.con) (hpro : R₁.pro = R₂.pro) :
    R₁ = R₂ := by
  ext s
  · obtain ⟨w, hw⟩ := hA s
    have h1 := R₁.effect_on_path hw
    have h2 := R₂.effect_on_path hw
    have heff : R₁.effect = R₂.effect := by
      funext e
      simp [effect, hcon, hpro]
    rw [heff, hinit] at h1
    omega
  · exact congrFun hcon s
  · exact congrFun hpro s

end Region

/-- Synthesized Petri net `N_A^ℛ` from a finite set `ℛ` of regions of `A` (Definition 10). -/
@[expose] def synthesizedNet {S E : Type*} (A : DetLTS S E) (ℛ : Finset (Region A)) :
    PetriNet ℛ E where
  pre R e := R.1.con e
  post e R := R.1.pro e
  init R := R.1.sup A.init

namespace DetLTS

variable {S E : Type*}

/-- State separation atom (SSA): distinct states `s ≠ s'` (Definition 11). -/
@[expose] def IsSSA (_A : DetLTS S E) (s s' : S) : Prop :=
  s ≠ s'

/-- Region `R` solves SSA `(s, s')` when `sup(s) ≠ sup(s')` (Definition 11). -/
@[expose] def SolvesSSA {A : DetLTS S E} (R : Region A) (s s' : S) : Prop :=
  R.sup s ≠ R.sup s'

/-- State separation property (SSP, Definition 11). -/
@[expose] def HasSSP (A : DetLTS S E) : Prop :=
  ∀ s s' : S, s ≠ s' → ∃ R : Region A, R.sup s ≠ R.sup s'

theorem hasSSP_iff (A : DetLTS S E) :
    A.HasSSP ↔ ∀ s s' : S, s ≠ s' → ∃ R : Region A, R.sup s ≠ R.sup s' :=
  Iff.rfl

/-- Event/state separation atom (ESSA): `(e, s)` with `s -¬e->` (Definition 12). -/
@[expose] def IsESSA (A : DetLTS S E) (e : E) (s : S) : Prop :=
  A.NotOccurs s e

/-- Region `R` solves ESSA `(e, s)` when `sup(s) < con(e)` (Definition 12). -/
@[expose] def SolvesESSA {A : DetLTS S E} (R : Region A) (e : E) (s : S) : Prop :=
  R.sup s < R.con e

/-- Event/state separation property (ESSP, Definition 12). -/
@[expose] def HasESSP (A : DetLTS S E) : Prop :=
  ∀ (e : E) (s : S), A.NotOccurs s e → ∃ R : Region A, R.sup s < R.con e

theorem hasESSP_iff (A : DetLTS S E) :
    A.HasESSP ↔ ∀ (e : E) (s : S), A.NotOccurs s e → ∃ R : Region A, R.sup s < R.con e :=
  Iff.rfl

/-- Finite witness set `ℛ` for the SSP of `A`. -/
@[expose] def IsSSPWitness (A : DetLTS S E) (ℛ : Finset (Region A)) : Prop :=
  ∀ s s' : S, s ≠ s' → ∃ R ∈ ℛ, R.sup s ≠ R.sup s'

/-- Finite witness set `ℛ` for the ESSP of `A`. -/
@[expose] def IsESSPWitness (A : DetLTS S E) (ℛ : Finset (Region A)) : Prop :=
  ∀ (e : E) (s : S), A.NotOccurs s e → ∃ R ∈ ℛ, R.sup s < R.con e

/-- Separation condition corresponding to `ImplKind`. -/
@[expose] def HasSepProp (kind : ImplKind) (A : DetLTS S E) : Prop :=
  match kind with
  | .embedding => A.HasSSP
  | .langSim => A.HasESSP
  | .realization => A.HasSSP ∧ A.HasESSP

theorem hasSepProp_embedding (A : DetLTS S E) : A.HasSepProp .embedding ↔ A.HasSSP :=
  Iff.rfl

theorem hasSepProp_langSim (A : DetLTS S E) : A.HasSepProp .langSim ↔ A.HasESSP :=
  Iff.rfl

theorem hasSepProp_realization (A : DetLTS S E) :
    A.HasSepProp .realization ↔ A.HasSSP ∧ A.HasESSP :=
  Iff.rfl

/-- Canonical state-to-marking map into the synthesized net `N_A^ℛ`. -/
private def synthMarking (A : DetLTS S E) (ℛ : Finset (Region A)) (s : S) : ℛ → ℕ :=
  fun R => R.1.sup s

private theorem synthMarking_fires (A : DetLTS S E) (ℛ : Finset (Region A))
    {s s' : S} {e : E} (h : A.HasEdge s e s') :
    (synthesizedNet A ℛ).Fires (synthMarking A ℛ s) e (synthMarking A ℛ s') := by
  refine ⟨fun R => R.1.edge_le s e s' h, ?_⟩
  funext R
  exact R.1.edge_eq s e s' h

private theorem synthMarking_mtr (A : DetLTS S E) (ℛ : Finset (Region A))
    {s₁ s₂ : S} {w : List E} (hw : A.Path s₁ w s₂) :
    (synthesizedNet A ℛ).toCslibLTS.MTr (synthMarking A ℛ s₁) w (synthMarking A ℛ s₂) := by
  induction hw with
  | refl => exact Cslib.LTS.MTr.refl
  | stepL hstep _ ih => exact Cslib.LTS.MTr.stepL (synthMarking_fires A ℛ hstep) ih

private theorem synthMarking_reachable (A : DetLTS S E) (hA : A.IsReachable)
    (ℛ : Finset (Region A)) (s : S) :
    (synthesizedNet A ℛ).ReachableMarking (synthMarking A ℛ s) := by
  obtain ⟨w, hw⟩ := hA s
  exact ⟨w, synthMarking_mtr A ℛ hw⟩

/-- Canonical simulation map `φ : S → RS(N_A^ℛ)`. -/
private def synthSim (A : DetLTS S E) (hA : A.IsReachable) (ℛ : Finset (Region A)) (s : S) :
    {M : ℛ → ℕ // (synthesizedNet A ℛ).ReachableMarking M} :=
  ⟨synthMarking A ℛ s, synthMarking_reachable A hA ℛ s⟩

private theorem synthSim_isSimulation (A : DetLTS S E) (hA : A.IsReachable)
    (ℛ : Finset (Region A)) :
    A.IsSimulation (synthesizedNet A ℛ).reachabilityGraph (synthSim A hA ℛ) := by
  refine ⟨rfl, fun s e s' h => ?_⟩
  exact ((synthesizedNet A ℛ).reachabilityGraph_hasEdge_iff _ _ e).2
    (synthMarking_fires A ℛ h)

/-- Place-induced region from a simulation `φ : A → A_N`. -/
@[expose] def placeRegion {P : Type*} {A : DetLTS S E} {N : PetriNet P E}
    {φ : S → {M : P → ℕ // N.ReachableMarking M}}
    (hφ : A.IsSimulation N.reachabilityGraph φ) (p : P) : Region A where
  sup s := (φ s).1 p
  con e := N.pre p e
  pro e := N.post e p
  edge_le s e s' h := by
    have hf := (N.reachabilityGraph_hasEdge_iff _ _ e).1 (hφ.2 s e s' h)
    exact hf.1 p
  edge_eq s e s' h := by
    have hf := (N.reachabilityGraph_hasEdge_iff _ _ e).1 (hφ.2 s e s' h)
    exact congrFun hf.2 p

/-- **Lemma 2 (`lem:badouel`), part 1 (synthesized net)**:
`A ↪ A_{N_A^ℛ}` iff `ℛ` witnesses the SSP of `A`. -/
theorem embeds_synthesizedNet_iff {A : DetLTS S E} (hA : A.IsReachable)
    (ℛ : Finset (Region A)) :
    A.Embeds (synthesizedNet A ℛ).reachabilityGraph ↔ A.IsSSPWitness ℛ := by
  constructor
  · rintro ⟨φ, hsim, hinj⟩ s₁ s₂ hne
    have heq := IsSimulation.unique_of_isReachable hA hsim (synthSim_isSimulation A hA ℛ)
    subst heq
    by_contra hall
    push Not at hall
    apply hne
    apply hinj
    apply Subtype.ext
    funext R
    exact hall R.1 R.2
  · intro hw
    refine ⟨synthSim A hA ℛ, synthSim_isSimulation A hA ℛ, fun s₁ s₂ h => ?_⟩
    by_contra hne
    obtain ⟨R, hR, hsup⟩ := hw s₁ s₂ hne
    have hval := congrFun (congrArg Subtype.val h) ⟨R, hR⟩
    exact hsup hval

/-- **Lemma 2 (`lem:badouel`), part 2 (synthesized net)**:
`A ▷ A_{N_A^ℛ}` iff `ℛ` witnesses the ESSP of `A`. -/
theorem langSimulates_synthesizedNet_iff {A : DetLTS S E} (hA : A.IsReachable)
    (ℛ : Finset (Region A)) :
    A.LangSimulates (synthesizedNet A ℛ).reachabilityGraph ↔ A.IsESSPWitness ℛ := by
  constructor
  · rintro ⟨φ, hsim, hno⟩ e s hnot
    have heq := IsSimulation.unique_of_isReachable hA hsim (synthSim_isSimulation A hA ℛ)
    subst heq
    have hdis := (synthesizedNet A ℛ).reachabilityGraph_notOccurs_iff _ e |>.1 (hno s e hnot)
    simp only [PetriNet.Enabled, synthesizedNet, synthSim, synthMarking, not_forall, not_le] at hdis
    obtain ⟨⟨R, hR⟩, hlt⟩ := hdis
    exact ⟨R, hR, hlt⟩
  · intro hw
    refine ⟨synthSim A hA ℛ, synthSim_isSimulation A hA ℛ, fun s e hnot => ?_⟩
    rw [(synthesizedNet A ℛ).reachabilityGraph_notOccurs_iff]
    obtain ⟨R, hR, hlt⟩ := hw e s hnot
    intro hen
    exact absurd (hen ⟨R, hR⟩) (not_le_of_gt hlt)

private theorem lift_mtr_to_marking {P : Type*} {A : DetLTS S E} {N : PetriNet P E}
    (mk : S → P → ℕ) (hfires : ∀ s t s', A.HasEdge s t s' → N.Fires (mk s) t (mk s'))
    (hno : ∀ s t, A.NotOccurs s t → ¬ N.Enabled (mk s) t)
    {M₁ M : P → ℕ} {w : List E} (htr : N.toCslibLTS.MTr M₁ w M) :
    (∃ s₁, mk s₁ = M₁) → ∃ s₂, mk s₂ = M := by
  induction htr with
  | refl => exact id
  | @stepL u t v w' _ hstep _ ih =>
    rintro ⟨s₁, hs₁⟩
    have hocc : A.delta s₁ t ≠ none := fun hnone => hno s₁ t hnone (hs₁ ▸ hstep.1)
    obtain ⟨s₂, hs₂⟩ := Option.ne_none_iff_exists'.1 hocc
    have hf := hfires s₁ t s₂ hs₂
    rw [hs₁] at hf
    exact ih ⟨s₂, by rw [hf.2, hstep.2]⟩

/-- **Lemma 2 (`lem:badouel`), part 3 (synthesized net)**:
`A ≅ A_{N_A^ℛ}` iff `ℛ` witnesses both the SSP and the ESSP of `A`. -/
theorem isomorphic_synthesizedNet_iff {A : DetLTS S E} (hA : A.IsReachable)
    (ℛ : Finset (Region A)) :
    A.Isomorphic (synthesizedNet A ℛ).reachabilityGraph ↔
      A.IsSSPWitness ℛ ∧ A.IsESSPWitness ℛ := by
  constructor
  · rintro ⟨φ, hiso⟩
    exact ⟨(embeds_synthesizedNet_iff hA ℛ).1 ⟨φ, hiso.isEmbedding⟩,
      (langSimulates_synthesizedNet_iff hA ℛ).1 ⟨φ, hiso.isLanguageSimulation⟩⟩
  · rintro ⟨hssp, hessp⟩
    have hsim := synthSim_isSimulation A hA ℛ
    have hinj : Function.Injective (synthSim A hA ℛ) := by
      obtain ⟨φ, hφs, hφi⟩ := (embeds_synthesizedNet_iff hA ℛ).2 hssp
      rwa [IsSimulation.unique_of_isReachable hA hφs hsim] at hφi
    have hlang : ∀ s e, A.NotOccurs s e →
        (synthesizedNet A ℛ).reachabilityGraph.NotOccurs (synthSim A hA ℛ s) e := by
      obtain ⟨φ, hφs, hφl⟩ := (langSimulates_synthesizedNet_iff hA ℛ).2 hessp
      rwa [IsSimulation.unique_of_isReachable hA hφs hsim] at hφl
    have hno : ∀ s t, A.NotOccurs s t → ¬ (synthesizedNet A ℛ).Enabled (synthMarking A ℛ s) t :=
      fun s t hnot => ((synthesizedNet A ℛ).reachabilityGraph_notOccurs_iff _ t).1 (hlang s t hnot)
    have hsurj : Function.Surjective (synthSim A hA ℛ) := by
      rintro ⟨M, w, hw⟩
      obtain ⟨s₂, hs₂⟩ := lift_mtr_to_marking (synthMarking A ℛ)
        (fun _ _ _ => synthMarking_fires A ℛ) hno hw ⟨A.init, rfl⟩
      exact ⟨s₂, Subtype.ext hs₂⟩
    refine ⟨synthSim A hA ℛ, hsim, ⟨hinj, hsurj⟩, fun s e s' => ⟨hsim.2 s e s', fun hb => ?_⟩⟩
    have hocc : A.delta s e ≠ none := by
      intro hnone
      have hno' := hlang s e hnone
      exact Option.some_ne_none _ (hb.symm.trans hno')
    obtain ⟨s'', hs''⟩ := Option.ne_none_iff_exists'.1 hocc
    have hb' := hsim.2 s e s'' hs''
    have heq := hinj (hasEdge_unique hb' hb)
    exact heq ▸ hs''

theorem hasSSP_iff_exists_witness [Finite S] (A : DetLTS S E) :
    A.HasSSP ↔ ∃ ℛ : Finset (Region A), A.IsSSPWitness ℛ := by
  classical
  let _ := Fintype.ofFinite S
  constructor
  · intro h
    let chooseR : S × S → Option (Region A) := fun p =>
      if hne : p.1 ≠ p.2 then some (h p.1 p.2 hne).choose else none
    refine ⟨Finset.univ.biUnion fun p => (chooseR p).toFinset, fun s₁ s₂ hne => ?_⟩
    refine ⟨(h s₁ s₂ hne).choose, ?_, (h s₁ s₂ hne).choose_spec⟩
    refine Finset.mem_biUnion.2 ⟨(s₁, s₂), Finset.mem_univ _, ?_⟩
    simp [chooseR, hne]
  · rintro ⟨ℛ, hℛ⟩ s₁ s₂ hne
    obtain ⟨R, -, hR⟩ := hℛ s₁ s₂ hne
    exact ⟨R, hR⟩

theorem hasESSP_iff_exists_witness [Finite S] [Finite E] (A : DetLTS S E) :
    A.HasESSP ↔ ∃ ℛ : Finset (Region A), A.IsESSPWitness ℛ := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite E
  constructor
  · intro h
    let chooseR : E × S → Option (Region A) := fun p =>
      if hno : A.NotOccurs p.2 p.1 then some (h p.1 p.2 hno).choose else none
    refine ⟨Finset.univ.biUnion fun p => (chooseR p).toFinset, fun e s hno => ?_⟩
    refine ⟨(h e s hno).choose, ?_, (h e s hno).choose_spec⟩
    refine Finset.mem_biUnion.2 ⟨(e, s), Finset.mem_univ _, ?_⟩
    simp [chooseR, hno]
  · rintro ⟨ℛ, hℛ⟩ e s hno
    obtain ⟨R, -, hR⟩ := hℛ e s hno
    exact ⟨R, hR⟩

private theorem net_mtr_of_path {P : Type*} {A : DetLTS S E} {N : PetriNet P E}
    (mk : S → P → ℕ) (hfires : ∀ s t s', A.HasEdge s t s' → N.Fires (mk s) t (mk s'))
    {s₁ s₂ : S} {w : List E} (hw : A.Path s₁ w s₂) :
    N.toCslibLTS.MTr (mk s₁) w (mk s₂) := by
  induction hw with
  | refl => exact Cslib.LTS.MTr.refl
  | stepL hstep _ ih => exact Cslib.LTS.MTr.stepL (hfires _ _ _ hstep) ih

private lemma finNet_of_regionSet {A : DetLTS S E} (hA : A.IsReachable) (ℛ : Finset (Region A)) :
    ∃ (N : PetriNet (Fin (Fintype.card ℛ)) E)
      (mk : S → (Fin (Fintype.card ℛ) → ℕ))
      (hreach : ∀ s, N.ReachableMarking (mk s)),
      (∀ s t s', A.HasEdge s t s' → N.Fires (mk s) t (mk s')) ∧
      A.IsSimulation N.reachabilityGraph (fun s => ⟨mk s, hreach s⟩) ∧
      (∀ s i, mk s i = ((Fintype.equivFin ℛ).symm i).1.sup s) ∧
      (∀ i t, N.pre i t = ((Fintype.equivFin ℛ).symm i).1.con t) := by
  let e := (Fintype.equivFin ℛ).symm
  let N : PetriNet (Fin (Fintype.card ℛ)) E :=
    { pre := fun i t => (e i).1.con t
      post := fun t i => (e i).1.pro t
      init := fun i => (e i).1.sup A.init }
  let mk : S → (Fin (Fintype.card ℛ) → ℕ) := fun s i => (e i).1.sup s
  have hfires : ∀ s t s', A.HasEdge s t s' → N.Fires (mk s) t (mk s') := fun s t s' h =>
    ⟨fun i => (e i).1.edge_le s t s' h, funext fun i => (e i).1.edge_eq s t s' h⟩
  have hreach : ∀ s, N.ReachableMarking (mk s) := fun s =>
    let ⟨w, hw⟩ := hA s; ⟨w, net_mtr_of_path mk hfires hw⟩
  exact ⟨N, mk, hreach, hfires,
    ⟨rfl, fun s t s' h => (N.reachabilityGraph_hasEdge_iff _ _ t).2 (hfires s t s' h)⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Lemma 2 (`lem:badouel`), part 1 (existence)**: `A` has an embedding Petri net iff `A` has
the SSP. -/
theorem exists_embedding_petriNet_iff [Finite S] {A : DetLTS S E} (hA : A.IsReachable) :
    (∃ (P : Type) (_ : Fintype P) (N : PetriNet P E), A.Embeds N.reachabilityGraph) ↔
      A.HasSSP := by
  classical
  constructor
  · rintro ⟨P, _, N, φ, hsim, hinj⟩ s₁ s₂ hne
    have hne' : (φ s₁).1 ≠ (φ s₂).1 := fun h => hne (hinj (Subtype.ext h))
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hne'
    exact ⟨placeRegion hsim p, hp⟩
  · intro hssp
    obtain ⟨ℛ, hℛ⟩ := (hasSSP_iff_exists_witness A).1 hssp
    obtain ⟨N, mk, hreach, _, hsim, hmk, _⟩ := finNet_of_regionSet hA ℛ
    refine ⟨Fin (Fintype.card ℛ), inferInstance, N, fun s => ⟨mk s, hreach s⟩, hsim,
      fun s₁ s₂ h => ?_⟩
    by_contra hne
    obtain ⟨R, hR, hsup⟩ := hℛ s₁ s₂ hne
    have hval := congrFun (congrArg Subtype.val h) (Fintype.equivFin ℛ ⟨R, hR⟩)
    dsimp only at hval
    rw [hmk, hmk, Equiv.symm_apply_apply] at hval
    exact hsup hval

/-- **Lemma 2 (`lem:badouel`), part 2 (existence)**: `A` has a language-simulating Petri net iff
`A` has the ESSP. -/
theorem exists_langSim_petriNet_iff [Finite S] [Finite E] {A : DetLTS S E} (hA : A.IsReachable) :
    (∃ (P : Type) (_ : Fintype P) (N : PetriNet P E), A.LangSimulates N.reachabilityGraph) ↔
      A.HasESSP := by
  classical
  constructor
  · rintro ⟨P, _, N, φ, hsim, hno⟩ e s hnot
    have hdis := (N.reachabilityGraph_notOccurs_iff _ e).1 (hno s e hnot)
    simp only [PetriNet.Enabled, not_forall, not_le] at hdis
    obtain ⟨p, hp⟩ := hdis
    exact ⟨placeRegion hsim p, hp⟩
  · intro hessp
    obtain ⟨ℛ, hℛ⟩ := (hasESSP_iff_exists_witness A).1 hessp
    obtain ⟨N, mk, hreach, _, hsim, hmk, hpre⟩ := finNet_of_regionSet hA ℛ
    refine ⟨Fin (Fintype.card ℛ), inferInstance, N, fun s => ⟨mk s, hreach s⟩, hsim,
      fun s t hnot => ?_⟩
    rw [N.reachabilityGraph_notOccurs_iff]
    obtain ⟨R, hR, hlt⟩ := hℛ t s hnot
    intro hen
    have hi := hen (Fintype.equivFin ℛ ⟨R, hR⟩)
    dsimp only at hi
    rw [hpre, hmk, Equiv.symm_apply_apply] at hi
    exact absurd hi (not_le_of_gt hlt)

/-- **Lemma 2 (`lem:badouel`), part 3 (existence)**: `A` has a realizing Petri net iff `A` has
both the SSP and the ESSP. -/
theorem exists_realization_petriNet_iff [Finite S] [Finite E] {A : DetLTS S E}
    (hA : A.IsReachable) :
    (∃ (P : Type) (_ : Fintype P) (N : PetriNet P E), A.Isomorphic N.reachabilityGraph) ↔
      A.HasSSP ∧ A.HasESSP := by
  classical
  constructor
  · rintro ⟨P, hfin, N, φ, hiso⟩
    exact ⟨(exists_embedding_petriNet_iff hA).1 ⟨P, hfin, N, φ, hiso.isEmbedding⟩,
      (exists_langSim_petriNet_iff hA).1 ⟨P, hfin, N, φ, hiso.isLanguageSimulation⟩⟩
  · rintro ⟨hssp, hessp⟩
    obtain ⟨ℛ₁, hℛ₁⟩ := (hasSSP_iff_exists_witness A).1 hssp
    obtain ⟨ℛ₂, hℛ₂⟩ := (hasESSP_iff_exists_witness A).1 hessp
    let ℛ := ℛ₁ ∪ ℛ₂
    have hssp' : A.IsSSPWitness ℛ := fun s₁ s₂ h =>
      let ⟨R, hR, hs⟩ := hℛ₁ s₁ s₂ h; ⟨R, Finset.mem_union_left _ hR, hs⟩
    have hessp' : A.IsESSPWitness ℛ := fun e s h =>
      let ⟨R, hR, hs⟩ := hℛ₂ e s h; ⟨R, Finset.mem_union_right _ hR, hs⟩
    obtain ⟨N, mk, hreach, hfires, hsim, hmk, hpre⟩ := finNet_of_regionSet hA ℛ
    let φ : S → {M : Fin (Fintype.card ℛ) → ℕ // N.ReachableMarking M} :=
      fun s => ⟨mk s, hreach s⟩
    have hinj : Function.Injective φ := fun s₁ s₂ h => by
      by_contra hne
      obtain ⟨R, hR, hsup⟩ := hssp' s₁ s₂ hne
      have hval := congrFun (congrArg Subtype.val h) (Fintype.equivFin ℛ ⟨R, hR⟩)
      dsimp only [φ] at hval
      rw [hmk, hmk, Equiv.symm_apply_apply] at hval
      exact hsup hval
    have hno : ∀ s t, A.NotOccurs s t → ¬ N.Enabled (mk s) t := fun s t hnot hen => by
      obtain ⟨R, hR, hlt⟩ := hessp' t s hnot
      have hi := hen (Fintype.equivFin ℛ ⟨R, hR⟩)
      rw [hpre, hmk, Equiv.symm_apply_apply] at hi
      exact absurd hi (not_le_of_gt hlt)
    have hsurj : Function.Surjective φ := by
      rintro ⟨M, w, hw⟩
      obtain ⟨s₂, hs₂⟩ :=
        lift_mtr_to_marking mk hfires hno hw ⟨A.init, congrArg Subtype.val hsim.1⟩
      exact ⟨s₂, Subtype.ext hs₂⟩
    refine ⟨Fin (Fintype.card ℛ), inferInstance, N, φ, hsim, ⟨hinj, hsurj⟩,
      fun s t s' => ⟨hsim.2 s t s', fun hb => ?_⟩⟩
    have hf := (N.reachabilityGraph_hasEdge_iff _ _ t).1 hb
    have hocc : A.delta s t ≠ none := fun hnone => hno s t hnone hf.1
    obtain ⟨s'', hs''⟩ := Option.ne_none_iff_exists'.1 hocc
    have heq := hinj (hasEdge_unique (hsim.2 s t s'' hs'') hb)
    exact heq ▸ hs''

end DetLTS

/-! ### Examples 1–4 from Figures 1–4 (`ex:modifications`, `ex:embedding`, `ex:not_essp`,
`ex:removals`) -/

/-- States of the example LTS `A` of Figure 1. -/
inductive FigAState where
  | bot | s0 | s1 | s2 | s3 | t0 | t1 | q0 | q1
  deriving DecidableEq, Repr

/-- Events of the example LTS `A` of Figure 1. -/
inductive FigAEvent where
  | u | v | w | x | y | a
  deriving DecidableEq, Repr

/-- The LTS `A` of Figure 1 (`fig:A`). -/
@[expose] def figA : DetLTS FigAState FigAEvent where
  init := .bot
  delta
    | .bot, .u => some .s0
    | .bot, .v => some .t0
    | .bot, .w => some .q0
    | .s0, .x => some .s1
    | .s1, .y => some .s2
    | .s2, .x => some .s3
    | .t0, .x => some .t1
    | .t0, .a => some .t1
    | .q0, .y => some .q1
    | .q0, .a => some .q1
    | _, _ => none

theorem figA_isReachable : figA.IsReachable := by
  intro s
  cases s with
  | bot => exact ⟨[], figA.path_refl _⟩
  | s0 => exact ⟨[.u], figA.path_single rfl⟩
  | s1 => exact ⟨[.u, .x], figA.path_cons rfl (figA.path_single rfl)⟩
  | s2 => exact ⟨[.u, .x, .y], figA.path_cons rfl (figA.path_cons rfl (figA.path_single rfl))⟩
  | s3 =>
    exact ⟨[.u, .x, .y, .x],
      figA.path_cons rfl (figA.path_cons rfl (figA.path_cons rfl (figA.path_single rfl)))⟩
  | t0 => exact ⟨[.v], figA.path_single rfl⟩
  | t1 => exact ⟨[.v, .x], figA.path_cons rfl (figA.path_single rfl)⟩
  | q0 => exact ⟨[.w], figA.path_single rfl⟩
  | q1 => exact ⟨[.w, .y], figA.path_cons rfl (figA.path_single rfl)⟩

/-- State removal `B` of `figA` obtained by removing `s3` (Figure 2, Example 1). -/
@[expose] def figB : SubLTS figA where
  states := {s | s ≠ .s3}
  events := Set.univ
  init_mem := by decide
  delta
    | .s2, .x => none
    | s, e => figA.delta s e
  delta_mem s e s' h := by
    cases s <;> cases e <;>
      simp only [figA, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> decide

/-- Event removal `C` of `figA` obtained by removing event `a` (Figure 3, Example 1). -/
@[expose] def figC : SubLTS figA where
  states := Set.univ
  events := {e | e ≠ .a}
  init_mem := trivial
  delta
    | _, .a => none
    | s, e => figA.delta s e
  delta_mem s e s' h := by
    cases s <;> cases e <;>
      simp only [figA, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

/-- **Example 1 (`ex:modifications`), part 1**: `figB` is a reachable state removal and edge
removal of `figA`, but not an event removal. -/
theorem ex_modifications_figB :
    figB.IsStateRemoval ∧ figB.IsEdgeRemoval ∧ ¬ figB.IsEventRemoval := by
  have hreach : figB.IsReachable := by
    rintro ⟨s, hs⟩
    cases s with
    | bot => exact ⟨[], figB.toDetLTS.path_refl _⟩
    | s0 => exact ⟨[⟨.u, trivial⟩], figB.toDetLTS.path_single rfl⟩
    | s1 =>
      exact ⟨[⟨.u, trivial⟩, ⟨.x, trivial⟩],
        figB.toDetLTS.path_cons rfl (figB.toDetLTS.path_single rfl)⟩
    | s2 =>
      exact ⟨[⟨.u, trivial⟩, ⟨.x, trivial⟩, ⟨.y, trivial⟩],
        figB.toDetLTS.path_cons rfl (figB.toDetLTS.path_cons rfl (figB.toDetLTS.path_single rfl))⟩
    | s3 => exact absurd rfl hs
    | t0 => exact ⟨[⟨.v, trivial⟩], figB.toDetLTS.path_single rfl⟩
    | t1 =>
      exact ⟨[⟨.v, trivial⟩, ⟨.x, trivial⟩],
        figB.toDetLTS.path_cons rfl (figB.toDetLTS.path_single rfl)⟩
    | q0 => exact ⟨[⟨.w, trivial⟩], figB.toDetLTS.path_single rfl⟩
    | q1 =>
      exact ⟨[⟨.w, trivial⟩, ⟨.y, trivial⟩],
        figB.toDetLTS.path_cons rfl (figB.toDetLTS.path_single rfl)⟩
  have hst : figB.IsStateRemoval := by
    refine ⟨hreach, ?_, ?_⟩
    · intro e _ s _ s' hs'
      have hs'ne : s' ≠ FigAState.s3 := by simpa [figB] using hs'
      cases s <;> cases e <;> simp only [SubLTS.HasEdge, DetLTS.HasEdge, figB, figA]
      exact ⟨fun h => (by cases h), fun h => absurd (Option.some.inj h).symm hs'ne⟩
    · intro s e s' ha hnb
      cases s <;> cases e <;>
        simp only [DetLTS.HasEdge, figA, Option.some.injEq, reduceCtorEq] at ha
      all_goals
        subst ha
        first
        | exact absurd rfl hnb
        | exact Or.inr (by simp [figB])
  refine ⟨hst, hst.isEdgeRemoval, ?_⟩
  intro hev
  have h := (hev.2 .x trivial .s2 .s3).2 rfl
  simp [SubLTS.HasEdge, figB] at h

/-- **Example 1 (`ex:modifications`), part 2**: `figC` is a reachable event removal and edge
removal of `figA`, but not a state removal. -/
theorem ex_modifications_figC :
    figC.IsEventRemoval ∧ figC.IsEdgeRemoval ∧ ¬ figC.IsStateRemoval := by
  have hu : FigAEvent.u ∈ figC.events := by simp [figC]
  have hv : FigAEvent.v ∈ figC.events := by simp [figC]
  have hw : FigAEvent.w ∈ figC.events := by simp [figC]
  have hx : FigAEvent.x ∈ figC.events := by simp [figC]
  have hy : FigAEvent.y ∈ figC.events := by simp [figC]
  have hreach : figC.IsReachable := by
    rintro ⟨s, _⟩
    cases s with
    | bot => exact ⟨[], figC.toDetLTS.path_refl _⟩
    | s0 => exact ⟨[⟨.u, hu⟩], figC.toDetLTS.path_single rfl⟩
    | s1 =>
      exact ⟨[⟨.u, hu⟩, ⟨.x, hx⟩],
        figC.toDetLTS.path_cons rfl (figC.toDetLTS.path_single rfl)⟩
    | s2 =>
      exact ⟨[⟨.u, hu⟩, ⟨.x, hx⟩, ⟨.y, hy⟩],
        figC.toDetLTS.path_cons rfl (figC.toDetLTS.path_cons rfl (figC.toDetLTS.path_single rfl))⟩
    | s3 =>
      exact ⟨[⟨.u, hu⟩, ⟨.x, hx⟩, ⟨.y, hy⟩, ⟨.x, hx⟩],
        figC.toDetLTS.path_cons rfl
          (figC.toDetLTS.path_cons rfl
            (figC.toDetLTS.path_cons rfl (figC.toDetLTS.path_single rfl)))⟩
    | t0 => exact ⟨[⟨.v, hv⟩], figC.toDetLTS.path_single rfl⟩
    | t1 =>
      exact ⟨[⟨.v, hv⟩, ⟨.x, hx⟩],
        figC.toDetLTS.path_cons rfl (figC.toDetLTS.path_single rfl)⟩
    | q0 => exact ⟨[⟨.w, hw⟩], figC.toDetLTS.path_single rfl⟩
    | q1 =>
      exact ⟨[⟨.w, hw⟩, ⟨.y, hy⟩],
        figC.toDetLTS.path_cons rfl (figC.toDetLTS.path_single rfl)⟩
  have hev : figC.IsEventRemoval := by
    refine ⟨hreach, fun e he s s' => ?_⟩
    cases e <;> simp_all [SubLTS.HasEdge, DetLTS.HasEdge, figC, figA]
  refine ⟨hev, hev.isEdgeRemoval, ?_⟩
  intro hst
  have h := hst.2.2 .t0 .a .t1 rfl (by simp [SubLTS.HasEdge, figC])
  simp [figC] at h

/-- **Example 2 (`ex:embedding`)**: the single region `R` solves all SSAs of `figA`, so `figA`
has the SSP and is embedded in `N_{figA}^{{R}}`. -/
theorem ex_embedding_figA : figA.HasSSP := by
  let R : Region figA :=
    { sup := fun
        | .bot => 8 | .s0 => 7 | .s1 => 6 | .s2 => 5 | .s3 => 4
        | .t0 => 3 | .t1 => 2 | .q0 => 1 | .q1 => 0
      con := fun | .v => 5 | .w => 7 | _ => 1
      pro := fun _ => 0
      edge_le := by
        intro s e s' h
        cases s <;> cases e <;> simp only [DetLTS.HasEdge, figA, reduceCtorEq] at h <;> decide
      edge_eq := by
        intro s e s' h
        cases s <;> cases e <;>
          simp only [DetLTS.HasEdge, figA, Option.some.injEq, reduceCtorEq] at h <;>
          subst h <;> rfl }
  intro s₁ s₂ hne
  refine ⟨R, ?_⟩
  cases s₁ <;> cases s₂ <;> simp_all [R]

/-- **Example 3 (`ex:not_essp`)**: `figA` does not have the ESSP because the ESSA `(x, s1)`
is not solvable. -/
theorem ex_not_essp_figA : ¬ figA.HasESSP := by
  intro hessp
  obtain ⟨R, hlt⟩ := hessp .x .s1 rfl
  have h1 := R.edge_le .s0 .x .s1 rfl
  have h2 := R.edge_eq .s0 .x .s1 rfl
  have h3 := R.edge_le .t0 .x .t1 rfl
  have h4 := R.edge_eq .t0 .x .t1 rfl
  have h5 := R.edge_le .t0 .a .t1 rfl
  have h6 := R.edge_eq .t0 .a .t1 rfl
  have h7 := R.edge_le .s2 .x .s3 rfl
  have h8 := R.edge_le .s1 .y .s2 rfl
  have h9 := R.edge_eq .s1 .y .s2 rfl
  have h10 := R.edge_le .q0 .y .q1 rfl
  have h11 := R.edge_eq .q0 .y .q1 rfl
  have h12 := R.edge_le .q0 .a .q1 rfl
  have h13 := R.edge_eq .q0 .a .q1 rfl
  omega

/-- **Example 4 (`ex:removals`)**: both `figB` and `figC` solve the ESSA `(x, s1)`. -/
theorem ex_removals_solve_x_s1 :
    (∃ R : Region figB.toDetLTS, R.sup ⟨.s1, by simp [figB]⟩ < R.con ⟨.x, trivial⟩) ∧
    (∃ R' : Region figC.toDetLTS, R'.sup ⟨.s1, trivial⟩ < R'.con ⟨.x, by simp [figC]⟩) := by
  refine ⟨⟨{
    sup := fun s => match s.1 with
      | .bot => 2 | .s0 => 2 | .s1 => 1 | .s2 => 0 | .s3 => 0
      | .t0 => 2 | .t1 => 1 | .q0 => 2 | .q1 => 1
    con := fun e => match e.1 with | .x => 2 | .y => 1 | .a => 1 | _ => 0
    pro := fun e => match e.1 with | .x => 1 | _ => 0
    edge_le := by
      rintro ⟨s, hs⟩ ⟨e, he⟩ ⟨s', hs'⟩ h
      rw [SubLTS.toDetLTS_hasEdge_iff] at h
      cases s <;> cases e <;>
        simp only [SubLTS.HasEdge, figB, figA, Option.some.injEq, reduceCtorEq] at h <;>
        (dsimp only; decide)
    edge_eq := by
      rintro ⟨s, hs⟩ ⟨e, he⟩ ⟨s', hs'⟩ h
      rw [SubLTS.toDetLTS_hasEdge_iff] at h
      cases s <;> cases e <;>
        simp only [SubLTS.HasEdge, figB, figA, Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> rfl
  }, by decide⟩, ⟨{
    sup := fun s => match s.1 with
      | .bot => 1 | .s0 => 1 | .s1 => 0 | .s2 => 1 | .s3 => 0
      | .t0 => 1 | .t1 => 0 | .q0 => 1 | .q1 => 2
    con := fun e => match e.1 with | .x => 1 | _ => 0
    pro := fun e => match e.1 with | .y => 1 | _ => 0
    edge_le := by
      rintro ⟨s, hs⟩ ⟨e, he⟩ ⟨s', hs'⟩ h
      rw [SubLTS.toDetLTS_hasEdge_iff] at h
      cases s <;> cases e <;>
        simp only [SubLTS.HasEdge, figC, figA, Option.some.injEq, reduceCtorEq] at h <;>
        (dsimp only; decide)
    edge_eq := by
      rintro ⟨s, hs⟩ ⟨e, he⟩ ⟨s', hs'⟩ h
      rw [SubLTS.toDetLTS_hasEdge_iff] at h
      cases s <;> cases e <;>
        simp only [SubLTS.HasEdge, figC, figA, Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> rfl
  }, by decide⟩⟩

end Papers.arxiv_2112_03605
