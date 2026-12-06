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

public import CslibFrontier.Computability.Complexity.Reduction.LinearApproximation
public import Papers.arxiv_2112_03605.EventRemoval
public import Papers.arxiv_2112_03605.StateRemoval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Section 7: Inapproximability of Minimum Component Removal for Petri Net Synthesis

Formalization of Section 7 of Devillers & Tredup (arXiv:2112.03605):

* The 9 minimization NP-optimization problems **Minimum X-Removal for Y**
  (`X ∈ {Edge, Event, State}`, `Y ∈ {Embedding, Language Simulation, Realization}`), given both
  as typed `Cslib.Complexity.NPOptimizationProblem` instances (`minRemovalNPO mod impl`) and as
  `MinOptProblem` instances (`minRemovalOpt mod impl`).
* **Lemma `lem:l_reduction` (`l_reduction_hittingSet_removal`)**: For every `mod : ModKind` and
  `impl : ImplKind`, there is an L-reduction `(f, g, 1, 1)` from `minHittingSetNPO` to
  `minRemovalNPO mod impl`.
* **Theorem `the:inapproximability` (`removal_inapproximability`)**: For every `mod : ModKind`,
  `impl : ImplKind`, and constant `c ≥ 1` (in fact every `c ≥ 0`), any polynomial-time
  `c`-approximation algorithm for `minRemovalOpt mod impl` implies `P = NP`.

## Main definitions

* `ValidFinLTS`, `encValidFinLTS`: subtype of well-formed reachable finite LTS instances.
* `RemovalSol`, `encRemovalSol`: candidate removal-set solution carriers and encodings.
* `IsFeasibleRemoval`, `optRemovalSize`: feasibility predicate and optimal removal size.
* `minRemovalNPO`: typed `NPOptimizationProblem` view of all 9 minimization problems.
* `minRemovalOpt`: `MinOptProblem` view of all 9 minimization problems.

## Main results

* `l_reduction_hittingSet_removal`: **Lemma `lem:l_reduction`** (`α = β = 1`).
* `approxPreservingReducible_hittingSet_removal`: factor-`1` approximation-preserving reduction
  from `minHittingSet` to `minRemovalOpt mod impl`.
* `removal_inapproximability`: **Theorem `the:inapproximability`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Valid LTS instances, solution carriers, and `Min-NPO` definitions -/

/-- Valid (well-formed and reachable) `FinLTS` instances for typed `NPOptimizationProblem`s. -/
abbrev ValidFinLTS : Type := {A : FinLTS // A.Valid}

/-- Binary encoding of `ValidFinLTS` inherited from `encFinLTS`. -/
def encValidFinLTS : ValidFinLTS ↪ List Bool :=
  (⟨Subtype.val, Subtype.val_injective⟩ : ValidFinLTS ↪ FinLTS).trans encFinLTS

/-- Solution carrier type for `mod`-removal optimization problems: duplicate-free list of removed
edges, events, or states. -/
abbrev RemovalSol : ModKind → Type
  | .edge => List FinEdge
  | .event => List ℕ
  | .state => List ℕ

/-- Binary encoding of `RemovalSol mod`. -/
def encRemovalSol : (mod : ModKind) → RemovalSol mod ↪ List Bool
  | .edge => encList encFinEdge
  | .event => encList encUnary
  | .state => encList encUnary

/-- Length of a removal solution list. -/
@[expose] def removalSolLength : (mod : ModKind) → RemovalSol mod → ℕ
  | .edge, R => R.length
  | .event, R => R.length
  | .state, R => R.length

/-- Feasibility of a candidate removal list `R` for `(mod, impl)` on `FinLTS` instance `A`: `R` is
duplicate-free, contains only valid components of `A`, and removing `R` yields a reachable
`impl`-implementable `mod`-removal of `A`. -/
@[expose] def IsFeasibleRemoval (mod : ModKind) (impl : ImplKind) (A : FinLTS) :
    RemovalSol mod → Prop :=
  match mod with
  | .edge => fun R => R.Nodup ∧ (∀ t ∈ R, t ∈ A.edges) ∧ checkEdgeRemovalBool impl A R = true
  | .event => fun R => R.Nodup ∧ (∀ e ∈ R, e < A.numEvents) ∧ checkEventRemovalBool impl A R = true
  | .state => fun R => R.Nodup ∧ (∀ s ∈ R, s < A.numStates) ∧ checkStateRemovalBool impl A R = true

/-- Minimum number of components that must be removed from `A` to achieve `impl`-implementability
under modification kind `mod`. -/
noncomputable def optRemovalSize (mod : ModKind) (impl : ImplKind) (A : FinLTS) : ℕ :=
  sInf {k : ℕ | (A, k) ∈ RemovalProblem mod impl}

/-- Every valid `FinLTS` admits a trivial feasible `mod`-removal (removing all edges, all events,
or all non-initial states yields a 1-state reachable LTS satisfying both SSP and ESSP). -/
theorem exists_feasibleRemoval (mod : ModKind) (impl : ImplKind) {A : FinLTS} (hV : A.Valid) :
    ∃ R : RemovalSol mod, IsFeasibleRemoval mod impl A R := by
  obtain ⟨hA, hAr⟩ := hV
  cases mod with
  | edge =>
    refine ⟨A.edges, hA.2.2.2, fun _ h => h, ?_⟩
    rw [checkEdgeRemovalBool_eq_true_iff impl A A.edges (fun _ h => h)]
    let B : SubLTS (A.toDetLTS hA.1) :=
      { states := {⟨A.init, hA.1⟩}
        events := ∅
        delta := fun _ _ => none
        init_mem := rfl
        delta_mem := fun _ _ _ h => by cases h }
    have hreach : B.IsReachable := by
      rintro ⟨s, hs⟩
      have hs' : s = ⟨A.init, hA.1⟩ := hs
      exact ⟨[], by subst hs'; exact B.toDetLTS.path_refl _⟩
    have hssp : B.toDetLTS.HasSSP := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne
      have h1 : s₁ = ⟨A.init, hA.1⟩ := hs₁
      have h2 : s₂ = ⟨A.init, hA.1⟩ := hs₂
      exact absurd (Subtype.ext (h1.trans h2.symm)) hne
    have hessp : B.toDetLTS.HasESSP := by rintro ⟨_, he⟩; exact False.elim he
    refine ⟨hA, hAr, B, ⟨hreach, fun _ _ _ h => by cases h⟩, fun t => ?_, ?_⟩
    · simp only [SubLTS.mem_removedEdges_iff, SubLTS.hasEdge_iff, B, reduceCtorEq,
        not_false_eq_true, and_true]
      exact FinLTS.toDetLTS_hasEdge_iff hA t.1 t.2.2 t.2.1
    · cases impl <;> first | exact hssp | exact hessp | exact ⟨hssp, hessp⟩
  | event =>
    refine ⟨List.range A.numEvents, List.nodup_range, fun _ h => List.mem_range.mp h, ?_⟩
    rw [checkEventRemovalBool_eq_true_iff impl A (List.range A.numEvents)]
    let B : SubLTS (A.toDetLTS hA.1) :=
      { states := {⟨A.init, hA.1⟩}
        events := ∅
        delta := fun _ _ => none
        init_mem := rfl
        delta_mem := fun _ _ _ h => by cases h }
    have hreach : B.IsReachable := by
      rintro ⟨s, hs⟩
      have hs' : s = ⟨A.init, hA.1⟩ := hs
      exact ⟨[], by subst hs'; exact B.toDetLTS.path_refl _⟩
    have hssp : B.toDetLTS.HasSSP := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne
      have h1 : s₁ = ⟨A.init, hA.1⟩ := hs₁
      have h2 : s₂ = ⟨A.init, hA.1⟩ := hs₂
      exact absurd (Subtype.ext (h1.trans h2.symm)) hne
    have hessp : B.toDetLTS.HasESSP := by rintro ⟨_, he⟩; exact False.elim he
    refine ⟨hA, hAr, B, ⟨hreach, fun _ he => False.elim he⟩, fun e => ?_, ?_⟩
    · simp [SubLTS.mem_removedEvents_iff, B, e.2]
    · cases impl <;> first | exact hssp | exact hessp | exact ⟨hssp, hessp⟩
  | state =>
    let R := (List.range A.numStates).filter fun s => decide (s ≠ A.init)
    refine ⟨R, List.nodup_range.filter _,
      fun s hs => List.mem_range.mp (List.mem_filter.mp hs).1, ?_⟩
    rw [checkStateRemovalBool_eq_true_iff impl A R]
    classical
    let initS : Fin A.numStates := ⟨A.init, hA.1⟩
    let B : SubLTS (A.toDetLTS hA.1) :=
      { states := {initS}
        events := {e | (A.toDetLTS hA.1).HasEdge initS e initS}
        delta := fun s e =>
          if s = initS ∧ (A.toDetLTS hA.1).HasEdge initS e initS then some initS else none
        init_mem := rfl
        delta_mem := fun s e s' h => by
          split_ifs at h with hc
          · simp only [Option.some.injEq] at h
            exact ⟨hc.1, hc.2, h.symm⟩ }
    have hreach : B.IsReachable := by
      rintro ⟨s, hs⟩
      have hs' : s = initS := hs
      exact ⟨[], by subst hs'; exact B.toDetLTS.path_refl _⟩
    have hBs : B.IsStateRemoval := by
      refine ⟨hreach, ?_, ?_⟩
      · intro e he s hs s' hs'
        have hs1 : s = initS := hs
        have hs2 : s' = initS := hs'
        subst hs1; subst hs2
        have he' : (A.toDetLTS hA.1).HasEdge initS e initS := he
        simp [SubLTS.hasEdge_iff, B, he']
      · intro s e s' hA_edge hnot
        by_contra hboth
        push Not at hboth
        have hs1 : s = initS := hboth.1
        have hs2 : s' = initS := hboth.2
        subst hs1; subst hs2
        exact hnot (by simp [SubLTS.hasEdge_iff, B, hA_edge])
    have hssp : B.toDetLTS.HasSSP := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne
      have h1 : s₁ = initS := hs₁
      have h2 : s₂ = initS := hs₂
      exact absurd (Subtype.ext (h1.trans h2.symm)) hne
    have hessp : B.toDetLTS.HasESSP := by
      rintro ⟨e, he⟩ ⟨s, hs⟩ hno
      have hs1 : s = initS := hs
      have he' : (A.toDetLTS hA.1).HasEdge initS e initS := he
      rw [SubLTS.toDetLTS_notOccurs_iff] at hno
      simp [B, hs1, he'] at hno
    refine ⟨hA, hAr, B, hBs, fun s => ?_, ?_⟩
    · simp only [SubLTS.mem_removedStates_iff, B, Set.mem_singleton_iff, R,
        List.mem_filter, List.mem_range, s.2, true_and, decide_eq_true_eq, Fin.ext_iff, initS]
    · cases impl <;> first | exact hssp | exact hessp | exact ⟨hssp, hessp⟩

private theorem feasibleRemoval_implies_mem (mod : ModKind) (impl : ImplKind) {A : FinLTS}
    {R : RemovalSol mod} (hR : IsFeasibleRemoval mod impl A R) :
    (A, removalSolLength mod R) ∈ RemovalProblem mod impl := by
  cases mod with
  | edge =>
    obtain ⟨hA, hAr, B, hBe, hmem, hsep⟩ :=
      (checkEdgeRemovalBool_eq_true_iff impl A R hR.2.1).mp hR.2.2
    let g : Fin A.numStates × Fin A.numEvents × Fin A.numStates → FinEdge :=
      fun t => (t.1.1, t.2.1.1, t.2.2.1)
    have hginj : Function.Injective g := fun a b h => by
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
    have hsub : g '' B.removedEdges ⊆ (R.toFinset : Set FinEdge) := by
      rintro _ ⟨t, ht, rfl⟩; exact List.mem_toFinset.mpr ((hmem t).mp ht)
    have hcard : B.removedEdges.ncard ≤ R.length := by
      have h1 : B.removedEdges.ncard = (g '' B.removedEdges).ncard :=
        (Set.ncard_image_of_injective B.removedEdges hginj).symm
      have h2 : (g '' B.removedEdges).ncard ≤ R.toFinset.card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact (h1 ▸ h2).trans (List.toFinset_card_le R)
    exact ⟨hA, hAr, B, hBe, hcard, hsep⟩
  | event =>
    obtain ⟨hA, hAr, B, hBe, hmem, hsep⟩ := (checkEventRemovalBool_eq_true_iff impl A R).mp hR.2.2
    have hsub : Fin.val '' B.removedEvents ⊆ (R.toFinset : Set ℕ) := by
      rintro _ ⟨e, he, rfl⟩; exact List.mem_toFinset.mpr ((hmem e).mp he)
    have hcard : B.removedEvents.ncard ≤ R.length := by
      have h1 : B.removedEvents.ncard = (Fin.val '' B.removedEvents).ncard :=
        (Set.ncard_image_of_injective B.removedEvents Fin.val_injective).symm
      have h2 : (Fin.val '' B.removedEvents).ncard ≤ R.toFinset.card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact (h1 ▸ h2).trans (List.toFinset_card_le R)
    exact ⟨hA, hAr, B, hBe, hcard, hsep⟩
  | state =>
    obtain ⟨hA, hAr, B, hBs, hmem, hsep⟩ := (checkStateRemovalBool_eq_true_iff impl A R).mp hR.2.2
    have hsub : Fin.val '' B.removedStates ⊆ (R.toFinset : Set ℕ) := by
      rintro _ ⟨s, hs, rfl⟩; exact List.mem_toFinset.mpr ((hmem s).mp hs)
    have hcard : B.removedStates.ncard ≤ R.length := by
      have h1 : B.removedStates.ncard = (Fin.val '' B.removedStates).ncard :=
        (Set.ncard_image_of_injective B.removedStates Fin.val_injective).symm
      have h2 : (Fin.val '' B.removedStates).ncard ≤ R.toFinset.card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact (h1 ▸ h2).trans (List.toFinset_card_le R)
    exact ⟨hA, hAr, B, hBs, hcard, hsep⟩

private theorem mem_implies_exists_feasibleRemoval (mod : ModKind) (impl : ImplKind)
    {A : FinLTS} {k : ℕ} (hk : (A, k) ∈ RemovalProblem mod impl) :
    ∃ R : RemovalSol mod, IsFeasibleRemoval mod impl A R ∧ removalSolLength mod R ≤ k := by
  classical
  cases mod with
  | edge =>
    obtain ⟨hA, hAr, B, hBe, hcard, hsep⟩ := hk
    let R : List FinEdge := A.edges.filter fun t =>
      if hs : t.1 < A.numStates then
        if he : t.2.1 < A.numEvents then
          if hs' : t.2.2 < A.numStates then
            decide ((⟨t.1, hs⟩, ⟨t.2.1, he⟩, ⟨t.2.2, hs'⟩) ∈ B.removedEdges)
          else false
        else false
      else false
    have hRmem : ∀ t : Fin A.numStates × Fin A.numEvents × Fin A.numStates,
        t ∈ B.removedEdges ↔ (t.1.1, t.2.1.1, t.2.2.1) ∈ R := by
      intro t
      simp only [R, List.mem_filter, t.1.2, t.2.1.2, t.2.2.2, ↓reduceDIte, decide_eq_true_eq]
      exact ⟨fun ht => ⟨(FinLTS.toDetLTS_hasEdge_iff hA t.1 t.2.2 t.2.1).mp ht.1, ht⟩,
        fun h => h.2⟩
    have hRlen : R.length = B.removedEdges.ncard := by
      let g : Fin A.numStates × Fin A.numEvents × Fin A.numStates → FinEdge :=
        fun t => (t.1.1, t.2.1.1, t.2.2.1)
      have hginj : Function.Injective g := fun a b h => by
        simp only [g, Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
      have himg : g '' B.removedEdges = (R.toFinset : Set FinEdge) := by
        ext e
        simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact (hRmem t).mp ht
        · intro he
          have heA : e ∈ A.edges := (List.mem_filter.mp he).1
          have hbd := hA.2.1 e heA
          let t : Fin A.numStates × Fin A.numEvents × Fin A.numStates :=
            (⟨e.1, hbd.1⟩, ⟨e.2.1, hbd.2.1⟩, ⟨e.2.2, hbd.2.2⟩)
          exact ⟨t, (hRmem t).mpr he, rfl⟩
      rw [← List.toFinset_card_of_nodup (hA.2.2.2.filter _), ← Set.ncard_coe_finset, ← himg,
        Set.ncard_image_of_injective _ hginj]
    refine ⟨R, ⟨hA.2.2.2.filter _, fun _ h => (List.mem_filter.mp h).1, ?_⟩,
      by simpa [removalSolLength, hRlen] using hcard⟩
    exact (checkEdgeRemovalBool_eq_true_iff impl A R (fun _ h => (List.mem_filter.mp h).1)).mpr
      ⟨hA, hAr, B, hBe, hRmem, hsep⟩
  | event =>
    obtain ⟨hA, hAr, B, hBe, hcard, hsep⟩ := hk
    let R : List ℕ := (List.range A.numEvents).filter fun e =>
      if he : e < A.numEvents then decide (⟨e, he⟩ ∈ B.removedEvents) else false
    have hRmem : ∀ e : Fin A.numEvents, e ∈ B.removedEvents ↔ e.1 ∈ R := by
      intro e; simp [R, e.2]
    have hRlen : R.length = B.removedEvents.ncard := by
      have himg : Fin.val '' B.removedEvents = (R.toFinset : Set ℕ) := by
        ext e; simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (hRmem x).mp hx
        · intro he
          have hlt := List.mem_range.mp (List.mem_filter.mp he).1
          exact ⟨⟨e, hlt⟩, (hRmem ⟨e, hlt⟩).mpr he, rfl⟩
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Set.ncard_coe_finset,
        ← himg, Set.ncard_image_of_injective _ Fin.val_injective]
    refine ⟨R, ⟨List.nodup_range.filter _, fun _ h => List.mem_range.mp (List.mem_filter.mp h).1,
      ?_⟩, by simpa [removalSolLength, hRlen] using hcard⟩
    exact (checkEventRemovalBool_eq_true_iff impl A R).mpr ⟨hA, hAr, B, hBe, hRmem, hsep⟩
  | state =>
    obtain ⟨hA, hAr, B, hBs, hcard, hsep⟩ := hk
    let R : List ℕ := (List.range A.numStates).filter fun s =>
      if hs : s < A.numStates then decide (⟨s, hs⟩ ∈ B.removedStates) else false
    have hRmem : ∀ s : Fin A.numStates, s ∈ B.removedStates ↔ s.1 ∈ R := by
      intro s; simp [R, s.2]
    have hRlen : R.length = B.removedStates.ncard := by
      have himg : Fin.val '' B.removedStates = (R.toFinset : Set ℕ) := by
        ext s; simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (hRmem x).mp hx
        · intro hs
          have hlt := List.mem_range.mp (List.mem_filter.mp hs).1
          exact ⟨⟨s, hlt⟩, (hRmem ⟨s, hlt⟩).mpr hs, rfl⟩
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Set.ncard_coe_finset,
        ← himg, Set.ncard_image_of_injective _ Fin.val_injective]
    refine ⟨R, ⟨List.nodup_range.filter _, fun _ h => List.mem_range.mp (List.mem_filter.mp h).1,
      ?_⟩, by simpa [removalSolLength, hRlen] using hcard⟩
    exact (checkStateRemovalBool_eq_true_iff impl A R).mpr ⟨hA, hAr, B, hBs, hRmem, hsep⟩

private theorem length_encList_eq_sum {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = (l.map fun x => (Turing.MultiTapeTM.frame (enc x)).length).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [encList_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem computableInPolyTime_nodupCheck {α β : Type} [DecidableEq β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (d : β)
    (heqB : ComputableInPolyTime (fun p : β × β => decide (p.1 = p.2))
      (encPair encB encB) encBool) :
    ComputableInPolyTime
      (fun p : α × List β =>
        (List.range p.2.length).all fun i =>
          (List.range p.2.length).all fun j =>
            decide (i = j) || decide (p.2.getD i d ≠ p.2.getD j d))
      (encPair encA (encList encB)) encBool := by
  set E := encPair encA (encList encB)
  have hl := snd encA (encList encB)
  have hlen := (length (enc := encB)).comp hl
  refine allWithInput (range.comp hlen) ?_
  refine allWithInput (range.comp (hlen.comp (fst E encUnary))) ?_
  have hl2 := hl.comp ((fst E encUnary).comp (fst (encPair E encUnary) encUnary))
  have hi := (snd E encUnary).comp (fst (encPair E encUnary) encUnary)
  have hj := snd (encPair E encUnary) encUnary
  have hne : ComputableInPolyTime
      (fun p : ((α × List β) × ℕ) × ℕ =>
        decide (p.1.1.2.getD p.1.2 d ≠ p.1.1.2.getD p.2 d))
      (encPair (encPair E encUnary) encUnary) encBool :=
    (bool_not.comp (heqB.comp
      ((listGetDWithInput hl2 hi d).prod (listGetDWithInput hl2 hj d)))).of_enc_eq fun _ =>
        congrArg encBool (by simp)
  exact bool_or.comp ((unary_eq' hi hj).prod hne)

private theorem nodupCheck_eq_true_iff {β : Type} [DecidableEq β] (d : β) (l : List β) :
    ((List.range l.length).all fun i =>
      (List.range l.length).all fun j =>
        decide (i = j) || decide (l.getD i d ≠ l.getD j d)) = true ↔ l.Nodup := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun heq => hne (Fin.ext heq)
    rcases h i.1 i.2 j.1 j.2 with heq | hne_val
    · exact hne' heq
    · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at hne_val
      exact hne_val hij
  · intro hinj i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      intro heq
      exact hij (congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))

/-- **Minimum X-Removal for Y** as a typed `Cslib.Complexity.NPOptimizationProblem`
(Definition 16 / Section 7) for every `mod : ModKind` and `impl : ImplKind`. -/
@[expose] def minRemovalNPO (mod : ModKind) (impl : ImplKind) :
    NPOptimizationProblem encValidFinLTS (encRemovalSol mod) where
  Feasible A R := IsFeasibleRemoval mod impl A.1 R
  exists_feasible A := exists_feasibleRemoval mod impl A.2
  feasible_mem_P := by
    have hval : ComputableInPolyTime (fun A : ValidFinLTS => A.1) encValidFinLTS encFinLTS :=
      id'.of_enc_eq fun _ => rfl
    cases mod with
    | edge =>
      have hA := hval.comp (fst encValidFinLTS (encList encFinEdge))
      have hR := snd encValidFinLTS (encList encFinEdge)
      have heqE : ComputableInPolyTime (fun p : FinEdge × FinEdge => decide (p.1 = p.2))
          (encPair encFinEdge encFinEdge) encBool := by
        have hp1 := fst encFinEdge encFinEdge
        have hp2 := snd encFinEdge encFinEdge
        have h1 := unary_eq' ((fst encUnary (encPair encUnary encUnary)).comp hp1)
          ((fst encUnary (encPair encUnary encUnary)).comp hp2)
        have h2 := unary_eq'
          ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hp1))
          ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hp2))
        have h3 := unary_eq'
          ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hp1))
          ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hp2))
        exact (bool_and.comp (h1.prod (bool_and.comp (h2.prod h3)))).of_enc_eq fun p => by
          dsimp only [Function.comp_apply]
          rcases p with ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
          by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> by_cases h3 : c1 = c2 <;>
            simp [h1, h2, h3]
      have hnd := computableInPolyTime_nodupCheck (encA := encValidFinLTS) (0, 0, 0) heqE
      have hsub : ComputableInPolyTime
          (fun p : ValidFinLTS × List FinEdge => p.2.all fun t => p.1.1.edges.contains t)
          (encPair encValidFinLTS (encList encFinEdge)) encBool := by
        refine allWithInput hR ?_
        have hedges := (encFinLTS_edges_polyTime hA).comp
          (fst (encPair encValidFinLTS (encList encFinEdge)) encFinEdge)
        exact ComputableInPolyTime.contains hedges
          (snd (encPair encValidFinLTS (encList encFinEdge)) encFinEdge)
      have hchk := (computableInPolyTime_checkEdgeRemovalBool impl).comp (hA.prod hR)
      refine ⟨_, bool_and.comp (hnd.prod (bool_and.comp (hsub.prod hchk))), fun ⟨A, R⟩ => ?_⟩
      simp only [Set.mem_ofPred_eq, IsFeasibleRemoval, Bool.and_eq_true, Function.comp_apply]
      rw [nodupCheck_eq_true_iff]
      simp only [List.all_eq_true, List.contains_iff_mem]
    | event =>
      have hA := hval.comp (fst encValidFinLTS (encList encUnary))
      have hR := snd encValidFinLTS (encList encUnary)
      have hnd := computableInPolyTime_nodupCheck (encA := encValidFinLTS) 0
        (unary_eq' (fst encUnary encUnary) (snd encUnary encUnary))
      have hsub : ComputableInPolyTime
          (fun p : ValidFinLTS × List ℕ => p.2.all fun e => decide (e < p.1.1.numEvents))
          (encPair encValidFinLTS (encList encUnary)) encBool := by
        refine allWithInput hR ?_
        exact unary_lt.comp ((snd (encPair encValidFinLTS (encList encUnary)) encUnary).prod
          ((encFinLTS_numEvents_polyTime hA).comp
            (fst (encPair encValidFinLTS (encList encUnary)) encUnary)))
      have hchk := (computableInPolyTime_checkEventRemovalBool impl).comp (hA.prod hR)
      refine ⟨_, bool_and.comp (hnd.prod (bool_and.comp (hsub.prod hchk))), fun ⟨A, R⟩ => ?_⟩
      simp only [Set.mem_ofPred_eq, IsFeasibleRemoval, Bool.and_eq_true, Function.comp_apply]
      rw [nodupCheck_eq_true_iff]
      simp only [List.all_eq_true, decide_eq_true_eq]
    | state =>
      have hA := hval.comp (fst encValidFinLTS (encList encUnary))
      have hR := snd encValidFinLTS (encList encUnary)
      have hnd := computableInPolyTime_nodupCheck (encA := encValidFinLTS) 0
        (unary_eq' (fst encUnary encUnary) (snd encUnary encUnary))
      have hsub : ComputableInPolyTime
          (fun p : ValidFinLTS × List ℕ => p.2.all fun s => decide (s < p.1.1.numStates))
          (encPair encValidFinLTS (encList encUnary)) encBool := by
        refine allWithInput hR ?_
        exact unary_lt.comp ((snd (encPair encValidFinLTS (encList encUnary)) encUnary).prod
          ((encFinLTS_numStates_polyTime hA).comp
            (fst (encPair encValidFinLTS (encList encUnary)) encUnary)))
      have hchk := (computableInPolyTime_checkStateRemovalBool impl).comp (hA.prod hR)
      refine ⟨_, bool_and.comp (hnd.prod (bool_and.comp (hsub.prod hchk))), fun ⟨A, R⟩ => ?_⟩
      simp only [Set.mem_ofPred_eq, IsFeasibleRemoval, Bool.and_eq_true, Function.comp_apply]
      rw [nodupCheck_eq_true_iff]
      simp only [List.all_eq_true, decide_eq_true_eq]
  solution_length_bound := by
    classical
    have hval : ComputableInPolyTime (fun A : ValidFinLTS => A.1) encValidFinLTS encFinLTS :=
      id'.of_enc_eq fun _ => rfl
    cases mod with
    | edge =>
      have hpoly : PolyBounded (fun A : ValidFinLTS => (encValidFinLTS A).length)
          (fun A => (encList encFinEdge A.1.edges).length) :=
        (encFinLTS_edges_polyTime hval).polyBounded_length
      obtain ⟨p, hp⟩ := hpoly.exists_polynomial
      refine ⟨p, fun A R ⟨hnd, hsub, _⟩ => ?_⟩
      have hsum_le : (encList encFinEdge R).length ≤ (encList encFinEdge A.1.edges).length := by
        rw [length_encList_eq_sum, length_encList_eq_sum, ← List.sum_toFinset _ hnd,
          ← List.sum_toFinset _ A.2.1.2.2.2]
        exact Finset.sum_le_sum_of_subset fun x hx =>
          List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
      exact hsum_le.trans (hp A)
    | event =>
      have hpoly : PolyBounded (fun A : ValidFinLTS => (encValidFinLTS A).length)
          (fun A => (encList encUnary (List.range A.1.numEvents)).length) :=
        (range.comp (encFinLTS_numEvents_polyTime hval)).polyBounded_length
      obtain ⟨p, hp⟩ := hpoly.exists_polynomial
      refine ⟨p, fun A R ⟨hnd, hsub, _⟩ => ?_⟩
      have hsum_le : (encList encUnary R).length ≤
          (encList encUnary (List.range A.1.numEvents)).length := by
        rw [length_encList_eq_sum, length_encList_eq_sum, ← List.sum_toFinset _ hnd,
          ← List.sum_toFinset _ List.nodup_range]
        exact Finset.sum_le_sum_of_subset fun x hx =>
          List.mem_toFinset.mpr (List.mem_range.mpr (hsub x (List.mem_toFinset.mp hx)))
      exact hsum_le.trans (hp A)
    | state =>
      have hpoly : PolyBounded (fun A : ValidFinLTS => (encValidFinLTS A).length)
          (fun A => (encList encUnary (List.range A.1.numStates)).length) :=
        (range.comp (encFinLTS_numStates_polyTime hval)).polyBounded_length
      obtain ⟨p, hp⟩ := hpoly.exists_polynomial
      refine ⟨p, fun A R ⟨hnd, hsub, _⟩ => ?_⟩
      have hsum_le : (encList encUnary R).length ≤
          (encList encUnary (List.range A.1.numStates)).length := by
        rw [length_encList_eq_sum, length_encList_eq_sum, ← List.sum_toFinset _ hnd,
          ← List.sum_toFinset _ List.nodup_range]
        exact Finset.sum_le_sum_of_subset fun x hx =>
          List.mem_toFinset.mpr (List.mem_range.mpr (hsub x (List.mem_toFinset.mp hx)))
      exact hsum_le.trans (hp A)
  value p := removalSolLength mod p.2
  computableInPolyTime_value := by
    cases mod with
    | edge =>
      exact unary_to_binary.comp ((length (enc := encFinEdge)).comp
        (snd encValidFinLTS (encList encFinEdge)))
    | event =>
      exact unary_to_binary.comp ((length (enc := encUnary)).comp
        (snd encValidFinLTS (encList encUnary)))
    | state =>
      exact unary_to_binary.comp ((length (enc := encUnary)).comp
        (snd encValidFinLTS (encList encUnary)))
  goal := .minimize

theorem minRemovalNPO_optimum (mod : ModKind) (impl : ImplKind) (A : ValidFinLTS) :
    (minRemovalNPO mod impl).optimum A = optRemovalSize mod impl A.1 := by
  apply le_antisymm
  · obtain ⟨R₀, hR₀⟩ := exists_feasibleRemoval mod impl A.2
    have hne : {k : ℕ | (A.1, k) ∈ RemovalProblem mod impl}.Nonempty :=
      ⟨removalSolLength mod R₀, feasibleRemoval_implies_mem mod impl hR₀⟩
    have hmem : (A.1, optRemovalSize mod impl A.1) ∈ RemovalProblem mod impl := Nat.sInf_mem hne
    obtain ⟨R, hR, hlen⟩ := mem_implies_exists_feasibleRemoval mod impl hmem
    exact ((minRemovalNPO mod impl).optimum_le_value rfl hR).trans hlen
  · obtain ⟨R, hR, hval⟩ := (minRemovalNPO mod impl).exists_optimum A
    exact (Nat.sInf_le (feasibleRemoval_implies_mem mod impl hR)).trans_eq hval

/-- `MinOptProblem` view of **Minimum X-Removal for Y** (Section 7), matching `minHittingSet` and
`minSetCover` for constant-factor inapproximability (`Theorem the:inapproximability`). -/
@[expose] noncomputable def minRemovalOpt (mod : ModKind) (impl : ImplKind) :
    MinOptProblem FinLTS (RemovalSol mod) where
  IsValid := FinLTS.Valid
  Feasible A R := IsFeasibleRemoval mod impl A R
  cost _ R := (removalSolLength mod R : ℝ)
  opt A := (optRemovalSize mod impl A : ℝ)
  opt_le A R _ hR := by exact_mod_cast Nat.sInf_le (feasibleRemoval_implies_mem mod impl hR)
  exists_opt A hA := by
    obtain ⟨R, hR, hval⟩ := (minRemovalNPO mod impl).exists_optimum ⟨A, hA⟩
    refine ⟨R, hR, ?_⟩
    exact_mod_cast hval.trans (minRemovalNPO_optimum mod impl ⟨A, hA⟩)

/-! ### Instance and solution-recovery maps for all 9 `(mod, impl)` pairs -/

/-- Instance map from `HittingSetSystem` to `FinLTS` for each `(mod, impl)`. -/
@[expose] def removalInstanceMap (mod : ModKind) (impl : ImplKind) (H : HittingSetSystem) :
    FinLTS :=
  match mod, impl with
  | .edge, .embedding => edgeEmbFinLTS H
  | .edge, .langSim => edgeRealFinLTS H
  | .edge, .realization => edgeRealFinLTS H
  | .event, _ => eventRemFinLTS H
  | .state, .embedding => edgeEmbFinLTS H
  | .state, .langSim => edgeRealFinLTS H
  | .state, .realization => edgeRealFinLTS H

private theorem removalInstanceMap_valid (mod : ModKind) (impl : ImplKind)
    {H : HittingSetSystem} (hH : H.Hittable) :
    (removalInstanceMap mod impl H).Valid := by
  cases mod with
  | edge =>
    cases impl with
    | embedding =>
      obtain ⟨hwf, _, _, _, _, hreach⟩ := edgeEmbFinLTS_equiv hH; exact ⟨hwf, hreach⟩
    | langSim =>
      obtain ⟨hwf, _, _, _, _, hreach⟩ := edgeRealFinLTS_equiv hH; exact ⟨hwf, hreach⟩
    | realization =>
      obtain ⟨hwf, _, _, _, _, hreach⟩ := edgeRealFinLTS_equiv hH; exact ⟨hwf, hreach⟩
  | event =>
    obtain ⟨hwf, _, _, _, _, hreach⟩ := eventRemFinLTS_equiv hH; exact ⟨hwf, hreach⟩
  | state =>
    cases impl with
    | embedding =>
      obtain ⟨hwf, _, _, _, _, hreach⟩ := edgeEmbFinLTS_equiv hH; exact ⟨hwf, hreach⟩
    | langSim =>
      obtain ⟨hwf, _, _, _, _, hreach⟩ := edgeRealFinLTS_equiv hH; exact ⟨hwf, hreach⟩
    | realization =>
      obtain ⟨hwf, _, _, _, _, hreach⟩ := edgeRealFinLTS_equiv hH; exact ⟨hwf, hreach⟩

private theorem computableInPolyTime_removalInstanceMap (mod : ModKind) (impl : ImplKind) :
    ComputableInPolyTime (removalInstanceMap mod impl) encHittingSetSystem encFinLTS := by
  cases mod <;> cases impl <;>
    first
    | exact computableInPolyTime_edgeEmbFinLTS
    | exact computableInPolyTime_edgeRealFinLTS
    | exact computableInPolyTime_eventRemFinLTS

/-- Polynomial-time hitting-set recovery map `g(H, R)` for every `(mod, impl)` (Lemma
`lem:l_reduction`). -/
@[expose] def removalRecover (mod : ModKind) (impl : ImplKind) (H : HittingSetSystem) :
    RemovalSol mod → List ℕ :=
  match mod, impl with
  | .edge, .embedding => fun R =>
    let n := H.numElements
    let Cs := cleanHSSets H
    if R.length ≤ n then
      (List.range n).filter fun r =>
        R.contains (eeIdxF n Cs r 0, r, eeIdxF n Cs r 1) ||
        R.contains (eeIdxF n Cs r 0, n, eeIdxF n Cs r 1)
    else List.range n
  | .edge, .langSim => fun R =>
    let n := H.numElements
    let Ps := paddedHSSets H
    if R.length ≤ n then
      (List.range n).filter fun r => R.contains (erIdxF n Ps r 0, r, erIdxF n Ps r 1)
    else List.range n
  | .edge, .realization => fun R =>
    let n := H.numElements
    let Ps := paddedHSSets H
    if R.length ≤ n then
      (List.range n).filter fun r => R.contains (erIdxF n Ps r 0, r, erIdxF n Ps r 1)
    else List.range n
  | .event, _ => fun R =>
    let n := H.numElements
    let Cs := cleanHSSets H
    let m := Cs.length
    let totT := evTotalT Cs
    (List.range n).filter fun r =>
      R.contains r ||
      (List.range m).any fun i =>
        let Ci := Cs.getD i []
        decide (Ci.getD 0 n = r) &&
        (R.contains (n + i) ||
          (List.range (Ci.length + 3)).any (fun k => R.contains (n + m + evTBase Cs i + k)) ||
          (List.range Ci.length).any (fun k => R.contains (n + m + totT + evDBase Cs i + k)))
  | .state, .embedding => fun R =>
    let n := H.numElements
    let Cs := cleanHSSets H
    if R.length ≤ n then
      (List.range n).filter fun r =>
        R.contains (eeIdxF n Cs r 0) || R.contains (eeIdxF n Cs r 1)
    else List.range n
  | .state, .langSim => fun R =>
    let n := H.numElements
    let Ps := paddedHSSets H
    if R.length ≤ n then
      (List.range n).filter fun r =>
        R.contains (erIdxF n Ps r 0) || R.contains (erIdxF n Ps r 1)
    else List.range n
  | .state, .realization => fun R =>
    let n := H.numElements
    let Ps := paddedHSSets H
    if R.length ≤ n then
      (List.range n).filter fun r =>
        R.contains (erIdxF n Ps r 0) || R.contains (erIdxF n Ps r 1)
    else List.range n

private lemma poly_cleanHSSets :
    ComputableInPolyTime cleanHSSets encHittingSetSystem (encList (encList encUnary)) :=
  (mapWithInput computableInPolyTime_hsSets
    (filterWithInput (range.comp (computableInPolyTime_hsNumElements.comp (fst _ _)))
      (ComputableInPolyTime.contains ((snd _ _).comp (fst _ _)) (snd _ _)))).of_enc_eq
    fun H => by rw [cleanHSSets_eq_map]

private lemma poly_paddedHSSets :
    ComputableInPolyTime paddedHSSets encHittingSetSystem (encList (encList encUnary)) := by
  refine (mapWithInput poly_cleanHSSets ?_).of_enc_eq fun H => by rw [paddedHSSets_eq_map]
  set E1 := encPair encHittingSetSystem (encList encUnary)
  have hM := snd encHittingSetSystem (encList encUnary)
  have hlen := (length (enc := encUnary)).comp hM
  have h1 := unary_eq' hlen (const 1)
  have happ := (listAppend encUnary).comp
    (hM.prod ((ComputableInPolyTime.cons encUnary).comp
      ((computableInPolyTime_hsNumElements.comp (fst encHittingSetSystem _)).prod (const []))))
  exact (h1.ite' happ hM).of_enc_eq fun p => by
    dsimp only [Function.comp_apply]
    rw [padSingletonSet_eq_ite]
    by_cases h : p.2.length = 1 <;> simp [h]

private lemma poly_listSumLenPlus {α : Type} {encIn : α ↪ List Bool} (c : ℕ)
    {f : α → List (List ℕ)}
    (hf : ComputableInPolyTime f encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => ((f x).map (·.length + c)).sum) encIn encUnary := by
  have hlens : ComputableInPolyTime (fun x => (f x).map (·.length + c)) encIn (encList encUnary) :=
    mapWithInput hf (unary_add.comp (((length (enc := encUnary)).comp (snd _ _)).prod (const c)))
  have hflat : ComputableInPolyTime
      (fun x => (((f x).map (·.length + c)).flatMap List.range).length) encIn encUnary :=
    (length (enc := encUnary)).comp (flatMapWithInput hlens (range.comp (snd _ _)))
  exact hflat.of_enc_eq fun x => by
    congr 1; simp [List.length_flatMap, List.map_map, Function.comp_def]

private lemma poly_erIdxF {α : Type} {encIn : α ↪ List Bool}
    {fH : α → HittingSetSystem} {fr : α → ℕ}
    (hH : ComputableInPolyTime fH encIn encHittingSetSystem)
    (hr : ComputableInPolyTime fr encIn encUnary) (b : ℕ) :
    ComputableInPolyTime (fun x => erIdxF (fH x).numElements (paddedHSSets (fH x)) (fr x) b)
      encIn encUnary := by
  have hn := computableInPolyTime_hsNumElements.comp hH
  have hn1 := unary_add.comp (hn.prod (const 1))
  have htot := unary_mul.comp (hn1.prod (poly_listSumLenPlus 2 (poly_paddedHSSets.comp hH)))
  exact unary_add.comp ((unary_add.comp ((unary_add.comp ((const 1).prod htot)).prod
    (unary_mul.comp ((const 2).prod hr)))).prod (const b))

private lemma poly_eeIdxF {α : Type} {encIn : α ↪ List Bool}
    {fH : α → HittingSetSystem} {fr : α → ℕ}
    (hH : ComputableInPolyTime fH encIn encHittingSetSystem)
    (hr : ComputableInPolyTime fr encIn encUnary) (b : ℕ) :
    ComputableInPolyTime (fun x => eeIdxF (fH x).numElements (cleanHSSets (fH x)) (fr x) b)
      encIn encUnary := by
  have hn := computableInPolyTime_hsNumElements.comp hH
  have hn1 := unary_add.comp (hn.prod (const 1))
  have hCs := poly_cleanHSSets.comp hH
  have htotT := unary_mul.comp (hn1.prod (poly_listSumLenPlus 2 hCs))
  have htotD := unary_mul.comp (hn1.prod (poly_listSumLenPlus 1 hCs))
  exact unary_add.comp ((unary_add.comp ((unary_add.comp
    ((unary_add.comp ((const 1).prod htotT)).prod htotD)).prod
    (unary_mul.comp ((const 2).prod hr)))).prod (const b))

private theorem computableInPolyTime_removalRecover (mod : ModKind) (impl : ImplKind) :
    ComputableInPolyTime
      (fun p : HittingSetSystem × RemovalSol mod => removalRecover mod impl p.1 p.2)
      (encPair encHittingSetSystem (encRemovalSol mod)) (encList encUnary) := by
  have hn0 := computableInPolyTime_hsNumElements
  cases mod with
  | edge =>
    set E0 := encPair encHittingSetSystem (encList encFinEdge)
    have hH0 := fst encHittingSetSystem (encList encFinEdge)
    have hR0 := snd encHittingSetSystem (encList encFinEdge)
    have hlenR := (length (enc := encFinEdge)).comp hR0
    have hcond := unary_le.comp (hlenR.prod (hn0.comp hH0))
    have hrange := range.comp (hn0.comp hH0)
    cases impl with
    | embedding =>
      have hfilt : ComputableInPolyTime
          (fun p : HittingSetSystem × List FinEdge =>
            (List.range p.1.numElements).filter fun r =>
              p.2.contains (eeIdxF p.1.numElements (cleanHSSets p.1) r 0, r,
                eeIdxF p.1.numElements (cleanHSSets p.1) r 1) ||
              p.2.contains (eeIdxF p.1.numElements (cleanHSSets p.1) r 0, p.1.numElements,
                eeIdxF p.1.numElements (cleanHSSets p.1) r 1)) E0 (encList encUnary) := by
        refine filterWithInput hrange ?_
        have hH := hH0.comp (fst E0 encUnary)
        have hR := hR0.comp (fst E0 encUnary)
        have hr := snd E0 encUnary
        have hf0 := poly_eeIdxF hH hr 0
        have hf1 := poly_eeIdxF hH hr 1
        have he1 := hf0.prod (hr.prod hf1)
        have he2 := hf0.prod ((hn0.comp hH).prod hf1)
        exact bool_or.comp ((ComputableInPolyTime.contains hR he1).prod
          (ComputableInPolyTime.contains hR he2))
      exact (hcond.ite' hfilt hrange).of_enc_eq fun p =>
        congrArg (encList encUnary) (by
          dsimp only [Function.comp_apply, removalRecover]
          by_cases h : p.2.length ≤ p.1.numElements <;> simp [h])
    | langSim | realization =>
      have hfilt : ComputableInPolyTime
          (fun p : HittingSetSystem × List FinEdge =>
            (List.range p.1.numElements).filter fun r =>
              p.2.contains (erIdxF p.1.numElements (paddedHSSets p.1) r 0, r,
                erIdxF p.1.numElements (paddedHSSets p.1) r 1)) E0 (encList encUnary) := by
        refine filterWithInput hrange ?_
        have hH := hH0.comp (fst E0 encUnary)
        have hR := hR0.comp (fst E0 encUnary)
        have hr := snd E0 encUnary
        have he1 := (poly_erIdxF hH hr 0).prod (hr.prod (poly_erIdxF hH hr 1))
        exact ComputableInPolyTime.contains hR he1
      exact (hcond.ite' hfilt hrange).of_enc_eq fun p =>
        congrArg (encList encUnary) (by
          dsimp only [Function.comp_apply, removalRecover]
          by_cases h : p.2.length ≤ p.1.numElements <;> simp [h])
  | state =>
    set E0 := encPair encHittingSetSystem (encList encUnary)
    have hH0 := fst encHittingSetSystem (encList encUnary)
    have hR0 := snd encHittingSetSystem (encList encUnary)
    have hlenR := (length (enc := encUnary)).comp hR0
    have hcond := unary_le.comp (hlenR.prod (hn0.comp hH0))
    have hrange := range.comp (hn0.comp hH0)
    cases impl with
    | embedding =>
      have hfilt : ComputableInPolyTime
          (fun p : HittingSetSystem × List ℕ =>
            (List.range p.1.numElements).filter fun r =>
              p.2.contains (eeIdxF p.1.numElements (cleanHSSets p.1) r 0) ||
              p.2.contains (eeIdxF p.1.numElements (cleanHSSets p.1) r 1))
          E0 (encList encUnary) := by
        refine filterWithInput hrange ?_
        have hH := hH0.comp (fst E0 encUnary)
        have hR := hR0.comp (fst E0 encUnary)
        have hr := snd E0 encUnary
        exact bool_or.comp ((ComputableInPolyTime.contains hR (poly_eeIdxF hH hr 0)).prod
          (ComputableInPolyTime.contains hR (poly_eeIdxF hH hr 1)))
      exact (hcond.ite' hfilt hrange).of_enc_eq fun p =>
        congrArg (encList encUnary) (by
          dsimp only [Function.comp_apply, removalRecover]
          by_cases h : p.2.length ≤ p.1.numElements <;> simp [h])
    | langSim | realization =>
      have hfilt : ComputableInPolyTime
          (fun p : HittingSetSystem × List ℕ =>
            (List.range p.1.numElements).filter fun r =>
              p.2.contains (erIdxF p.1.numElements (paddedHSSets p.1) r 0) ||
              p.2.contains (erIdxF p.1.numElements (paddedHSSets p.1) r 1))
          E0 (encList encUnary) := by
        refine filterWithInput hrange ?_
        have hH := hH0.comp (fst E0 encUnary)
        have hR := hR0.comp (fst E0 encUnary)
        have hr := snd E0 encUnary
        exact bool_or.comp ((ComputableInPolyTime.contains hR (poly_erIdxF hH hr 0)).prod
          (ComputableInPolyTime.contains hR (poly_erIdxF hH hr 1)))
      exact (hcond.ite' hfilt hrange).of_enc_eq fun p =>
        congrArg (encList encUnary) (by
          dsimp only [Function.comp_apply, removalRecover]
          by_cases h : p.2.length ≤ p.1.numElements <;> simp [h])
  | event =>
    set E0 := encPair encHittingSetSystem (encList encUnary)
    set E1 := encPair E0 encUnary
    set E2 := encPair E1 encUnary
    have hH0 := fst encHittingSetSystem (encList encUnary)
    have hR0 := snd encHittingSetSystem (encList encUnary)
    refine filterWithInput (range.comp (hn0.comp hH0)) ?_
    have hH1 := hH0.comp (fst E0 encUnary)
    have hR1 := hR0.comp (fst E0 encUnary)
    have hr1 := snd E0 encUnary
    have hCs1 := poly_cleanHSSets.comp hH1
    have hm1 := (length (enc := encList encUnary)).comp hCs1
    have hvar := ComputableInPolyTime.contains hR1 hr1
    have hany : ComputableInPolyTime
        (fun q : (HittingSetSystem × List ℕ) × ℕ =>
          (List.range (cleanHSSets q.1.1).length).any fun i =>
            let Ci := (cleanHSSets q.1.1).getD i []
            decide (Ci.getD 0 q.1.1.numElements = q.2) &&
            (q.1.2.contains (q.1.1.numElements + i) ||
              (List.range (Ci.length + 3)).any (fun k =>
                q.1.2.contains (q.1.1.numElements + (cleanHSSets q.1.1).length +
                  evTBase (cleanHSSets q.1.1) i + k)) ||
              (List.range Ci.length).any (fun k =>
                q.1.2.contains (q.1.1.numElements + (cleanHSSets q.1.1).length +
                  evTotalT (cleanHSSets q.1.1) + evDBase (cleanHSSets q.1.1) i + k))))
        E1 encBool := by
      refine anyWithInput (range.comp hm1) ?_
      have hH2 := hH1.comp (fst E1 encUnary)
      have hR2 := hR1.comp (fst E1 encUnary)
      have hr2 := hr1.comp (fst E1 encUnary)
      have hi2 := snd E1 encUnary
      have hCs2 := poly_cleanHSSets.comp hH2
      have hm2 := (length (enc := encList encUnary)).comp hCs2
      have hCi2 := listGetDWithInput hCs2 hi2 []
      have hlenCi := (length (enc := encUnary)).comp hCi2
      have hfirst' : ComputableInPolyTime
          (fun q : ((HittingSetSystem × List ℕ) × ℕ) × ℕ =>
            decide (((cleanHSSets q.1.1.1).getD q.2 []).getD 0 q.1.1.1.numElements = q.1.2))
          E2 encBool := by
        have hc0 : ComputableInPolyTime
            (fun q : ((HittingSetSystem × List ℕ) × ℕ) × ℕ =>
              ((cleanHSSets q.1.1.1).getD q.2 []).getD 0 q.1.1.1.numElements) E2 encUnary :=
          ((unary_eq' hlenCi (const 0)).ite' (hn0.comp hH2)
            (listGetDWithInput hCi2 (const 0) 0)).of_enc_eq fun q =>
              congrArg encUnary (by
                have hgetD0 : ∀ (l : List ℕ) (n : ℕ),
                    l.getD 0 n = if decide (l.length = 0) = true then n else l.getD 0 0 :=
                  fun l n => by cases l <;> simp
                exact hgetD0 ((cleanHSSets q.1.1.1).getD q.2 []) q.1.1.1.numElements)
        exact unary_eq' hc0 hr2
      have hk_ev := ComputableInPolyTime.contains hR2 (unary_add.comp ((hn0.comp hH2).prod hi2))
      have hTBase2 : ComputableInPolyTime
          (fun q : ((HittingSetSystem × List ℕ) × ℕ) × ℕ =>
            evTBase (cleanHSSets q.1.1.1) q.2) E2 encUnary :=
        poly_listSumLenPlus 3 (listTakeWithInput hCs2 hi2)
      have hDBase2 : ComputableInPolyTime
          (fun q : ((HittingSetSystem × List ℕ) × ℕ) × ℕ =>
            evDBase (cleanHSSets q.1.1.1) q.2) E2 encUnary :=
        (poly_listSumLenPlus 0 (listTakeWithInput hCs2 hi2)).of_enc_eq fun _ => by
          simp [evDBase_eq]
      have htotT2 : ComputableInPolyTime
          (fun q : ((HittingSetSystem × List ℕ) × ℕ) × ℕ =>
            evTotalT (cleanHSSets q.1.1.1)) E2 encUnary :=
        poly_listSumLenPlus 3 hCs2
      have hu_any : ComputableInPolyTime
          (fun q : ((HittingSetSystem × List ℕ) × ℕ) × ℕ =>
            (List.range (((cleanHSSets q.1.1.1).getD q.2 []).length + 3)).any fun k =>
              q.1.1.2.contains (q.1.1.1.numElements + (cleanHSSets q.1.1.1).length +
                evTBase (cleanHSSets q.1.1.1) q.2 + k)) E2 encBool := by
        refine anyWithInput (range.comp (unary_add.comp (hlenCi.prod (const 3)))) ?_
        have hq := fst E2 encUnary
        have hk := snd E2 encUnary
        have hidx := unary_add.comp ((unary_add.comp ((unary_add.comp
          (((hn0.comp hH2).comp hq).prod (hm2.comp hq))).prod (hTBase2.comp hq))).prod hk)
        exact ComputableInPolyTime.contains (hR2.comp hq) hidx
      have hv_any : ComputableInPolyTime
          (fun q : ((HittingSetSystem × List ℕ) × ℕ) × ℕ =>
            (List.range ((cleanHSSets q.1.1.1).getD q.2 []).length).any fun k =>
              q.1.1.2.contains (q.1.1.1.numElements + (cleanHSSets q.1.1.1).length +
                evTotalT (cleanHSSets q.1.1.1) + evDBase (cleanHSSets q.1.1.1) q.2 + k))
          E2 encBool := by
        refine anyWithInput (range.comp hlenCi) ?_
        have hq := fst E2 encUnary
        have hk := snd E2 encUnary
        have hidx := unary_add.comp ((unary_add.comp ((unary_add.comp ((unary_add.comp
          (((hn0.comp hH2).comp hq).prod (hm2.comp hq))).prod (htotT2.comp hq))).prod
          (hDBase2.comp hq))).prod hk)
        exact ComputableInPolyTime.contains (hR2.comp hq) hidx
      exact bool_and.comp
        (hfirst'.prod (bool_or.comp ((bool_or.comp (hk_ev.prod hu_any)).prod hv_any)))
    exact (bool_or.comp (hvar.prod hany)).of_enc_eq fun _ => rfl

/-! ### Correctness of `removalRecover` and exact optimum preservation -/

private theorem range_isHittingSet {H : HittingSetSystem} (hH : H.Hittable) :
    H.IsHittingSet (Finset.range H.numElements) := by
  obtain ⟨Z, hZ⟩ := hH
  refine ⟨fun r hr => Finset.mem_range.mp hr, fun M hM => ?_⟩
  obtain ⟨r, hrZ, hrM⟩ := hZ.2 M hM
  exact ⟨r, Finset.mem_range.mpr (hZ.1 r hrZ), hrM⟩

private theorem removalRecover_sound (mod : ModKind) (impl : ImplKind)
    {H : HittingSetSystem} (hH : H.Hittable) {R : RemovalSol mod}
    (hR : IsFeasibleRemoval mod impl (removalInstanceMap mod impl H) R) :
    (removalRecover mod impl H R).Nodup ∧
      H.isHittingSetList (removalRecover mod impl H R) = true ∧
      (removalRecover mod impl H R).length ≤ removalSolLength mod R := by
  cases mod with
  | edge =>
    cases impl with
    | embedding =>
      dsimp only [removalRecover, removalSolLength]
      by_cases hle : R.length ≤ H.numElements
      · simp only [hle, ↓reduceIte]
        obtain ⟨hwf, eS, eE, hinit, hedge, _, heS, heE⟩ := edgeEmbFinLTS_equiv_maps hH
        let hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements :=
          fun C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
        obtain ⟨hA, _, B, hBe, hRmem, hsep⟩ :=
          (checkEdgeRemovalBool_eq_true_iff .embedding (edgeEmbFinLTS H) R hR.2.1).mp hR.2.2
        have hinit' : eS.symm ((edgeEmbFinLTS H).toDetLTS hwf.1).init =
            (eeDetLTS H.numElements (cleanHSSets H) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s', ((edgeEmbFinLTS H).toDetLTS hwf.1).HasEdge s e s' ↔
            (eeDetLTS H.numElements (cleanHSSets H) hbd).HasEdge (eS.symm s) (eE.symm e)
              (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B .embedding
        have hcardR : B.removedEdges.ncard ≤ R.length := by
          have hmem := feasibleRemoval_implies_mem .edge .embedding hR
          let g : Fin (edgeEmbFinLTS H).numStates × Fin (edgeEmbFinLTS H).numEvents ×
              Fin (edgeEmbFinLTS H).numStates → FinEdge := fun t => (t.1.1, t.2.1.1, t.2.2.1)
          have hginj : Function.Injective g := fun a b h => by
            simp only [g, Prod.mk.injEq] at h
            exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
          have hsub : g '' B.removedEdges ⊆ (R.toFinset : Set FinEdge) := by
            rintro _ ⟨t, ht, rfl⟩; exact List.mem_toFinset.mpr ((hRmem t).mp ht)
          have h1 : B.removedEdges.ncard = (g '' B.removedEdges).ncard :=
            (Set.ncard_image_of_injective _ hginj).symm
          have h2 : (g '' B.removedEdges).ncard ≤ R.toFinset.card := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
          exact (h1 ▸ h2).trans (List.toFinset_card_le R)
        have hB'card : B'.removedEdges.ncard ≤ R.length := by
          rw [hprops.2.2.2.2.1]; exact hcardR
        obtain ⟨Z, hZsub, hZmem, hZhit, hZcard⟩ := edge_removal_ssp_implies_hs hH hbd
          (hprops.2.1 hBe) (hB'card.trans hle) (hprops.2.2.2.2.2.2.2.mp hsep)
        let out := (List.range H.numElements).filter fun r =>
          R.contains (eeIdxF H.numElements (cleanHSSets H) r 0, r,
            eeIdxF H.numElements (cleanHSSets H) r 1) ||
          R.contains (eeIdxF H.numElements (cleanHSSets H) r 0, H.numElements,
            eeIdxF H.numElements (cleanHSSets H) r 1)
        have htoFinset : out.toFinset = Z := by
          ext r
          simp only [out, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
            List.contains_iff_mem]
          by_cases hr : r < H.numElements
          · simp only [hr, true_and, hZmem r hr]
            have h1 : (eeIdxF H.numElements (cleanHSSets H) r 0, r,
                eeIdxF H.numElements (cleanHSSets H) r 1) ∈ R ↔
                ¬ B'.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) := by
              have hm := hRmem (eS (.f ⟨r, hr⟩ 0), eE (.var ⟨r, hr⟩), eS (.f ⟨r, hr⟩ 1))
              rw [heS, heE, heS] at hm
              simp only [eeStateToFin_f_val, eeEventToFin_var_val, Fin.val_zero, Fin.val_one] at hm
              rw [← hm, SubLTS.mem_removedEdges_iff]
              have hAedge : ((edgeEmbFinLTS H).toDetLTS hwf.1).HasEdge (eS (.f ⟨r, hr⟩ 0))
                  (eE (.var ⟨r, hr⟩)) (eS (.f ⟨r, hr⟩ 1)) :=
                (hedge _ _ _).mp (by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f])
              simp only [hAedge, true_and]
              have hBiff : B'.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) ↔
                  B.HasEdge (eS (.f ⟨r, hr⟩ 0)) (eE (.var ⟨r, hr⟩)) (eS (.f ⟨r, hr⟩ 1)) := by
                simpa [B', Equiv.symm_apply_apply] using
                  transportSubLTS_hasEdge_iff eS.symm eE.symm hinit' hedge' B
                    (eS (.f ⟨r, hr⟩ 0)) (eE (.var ⟨r, hr⟩)) (eS (.f ⟨r, hr⟩ 1))
              rw [hBiff]
            have h2 : (eeIdxF H.numElements (cleanHSSets H) r 0, H.numElements,
                eeIdxF H.numElements (cleanHSSets H) r 1) ∈ R ↔
                ¬ B'.HasEdge (.f ⟨r, hr⟩ 0) .a (.f ⟨r, hr⟩ 1) := by
              have hm := hRmem (eS (.f ⟨r, hr⟩ 0), eE .a, eS (.f ⟨r, hr⟩ 1))
              rw [heS, heE, heS] at hm
              simp only [eeStateToFin_f_val, eeEventToFin_a_val, Fin.val_zero, Fin.val_one] at hm
              rw [← hm, SubLTS.mem_removedEdges_iff]
              have hAedge : ((edgeEmbFinLTS H).toDetLTS hwf.1).HasEdge (eS (.f ⟨r, hr⟩ 0))
                  (eE .a) (eS (.f ⟨r, hr⟩ 1)) :=
                (hedge _ _ _).mp (by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f])
              simp only [hAedge, true_and]
              have hBiff : B'.HasEdge (.f ⟨r, hr⟩ 0) .a (.f ⟨r, hr⟩ 1) ↔
                  B.HasEdge (eS (.f ⟨r, hr⟩ 0)) (eE .a) (eS (.f ⟨r, hr⟩ 1)) := by
                simpa [B', Equiv.symm_apply_apply] using
                  transportSubLTS_hasEdge_iff eS.symm eE.symm hinit' hedge' B
                    (eS (.f ⟨r, hr⟩ 0)) (eE .a) (eS (.f ⟨r, hr⟩ 1))
              rw [hBiff]
            exact or_congr h1 h2
          · simp only [hr, false_and, false_iff]
            intro hrZ; exact hr (Finset.mem_range.mp (hZsub hrZ))
        have hnd : out.Nodup := List.nodup_range.filter _
        refine ⟨hnd, (H.isHittingSetList_eq_true_iff out).mpr (htoFinset ▸ hZhit), ?_⟩
        rw [← List.toFinset_card_of_nodup hnd, htoFinset]
        exact hZcard.trans hB'card
      · simp only [hle, ↓reduceIte]
        refine ⟨List.nodup_range, (H.isHittingSetList_eq_true_iff _).mpr ?_, by
          simp only [List.length_range]; omega⟩
        simpa [List.toFinset_range] using range_isHittingSet hH
    | langSim | realization =>
      dsimp only [removalRecover, removalSolLength]
      by_cases hle : R.length ≤ H.numElements
      · simp only [hle, ↓reduceIte]
        obtain ⟨hwf, eS, eE, hinit, hedge, _, heS, heE⟩ := edgeRealFinLTS_equiv_maps hH
        let hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1 :=
          fun P hP => let hp := paddedHSSets_props hH hP; ⟨hp.1, hp.2.2.1⟩
        obtain ⟨hA, _, B, hBe, hRmem, hsep⟩ :=
          (checkEdgeRemovalBool_eq_true_iff _ (edgeRealFinLTS H) R hR.2.1).mp hR.2.2
        have hinit' : eS.symm ((edgeRealFinLTS H).toDetLTS hwf.1).init =
            (erDetLTS H.numElements (paddedHSSets H) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s', ((edgeRealFinLTS H).toDetLTS hwf.1).HasEdge s e s' ↔
            (erDetLTS H.numElements (paddedHSSets H) hbd).HasEdge (eS.symm s) (eE.symm e)
              (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B .langSim
        have hcardR : B.removedEdges.ncard ≤ R.length := by
          let g : Fin (edgeRealFinLTS H).numStates × Fin (edgeRealFinLTS H).numEvents ×
              Fin (edgeRealFinLTS H).numStates → FinEdge := fun t => (t.1.1, t.2.1.1, t.2.2.1)
          have hginj : Function.Injective g := fun a b h => by
            simp only [g, Prod.mk.injEq] at h
            exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
          have hsub : g '' B.removedEdges ⊆ (R.toFinset : Set FinEdge) := by
            rintro _ ⟨t, ht, rfl⟩; exact List.mem_toFinset.mpr ((hRmem t).mp ht)
          have h1 : B.removedEdges.ncard = (g '' B.removedEdges).ncard :=
            (Set.ncard_image_of_injective _ hginj).symm
          have h2 : (g '' B.removedEdges).ncard ≤ R.toFinset.card := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
          exact (h1 ▸ h2).trans (List.toFinset_card_le R)
        have hB'card : B'.removedEdges.ncard ≤ R.length := by
          rw [hprops.2.2.2.2.1]; exact hcardR
        have hBessp : B.toDetLTS.HasESSP := by first | exact hsep | exact hsep.2
        have hB'essp : B'.toDetLTS.HasESSP := hprops.2.2.2.2.2.2.2.mp hBessp
        obtain ⟨Z, hZsub, hZmem, hZhit, hZcard⟩ := edge_removal_essp_implies_hs hH hbd
          (hprops.2.1 hBe) (hB'card.trans hle) hB'essp
        let out := (List.range H.numElements).filter fun r =>
          R.contains (erIdxF H.numElements (paddedHSSets H) r 0, r,
            erIdxF H.numElements (paddedHSSets H) r 1)
        have htoFinset : out.toFinset = Z := by
          ext r
          simp only [out, List.mem_toFinset, List.mem_filter, List.mem_range,
            List.contains_iff_mem]
          by_cases hr : r < H.numElements
          · simp only [hr, true_and, hZmem r hr]
            have hm := hRmem (eS (.f ⟨r, hr⟩ 0), eE (.var ⟨r, hr⟩), eS (.f ⟨r, hr⟩ 1))
            rw [heS, heE, heS] at hm
            simp only [erStateToFin_f_val, erEventToFin_var_val, Fin.val_zero, Fin.val_one] at hm
            rw [← hm, SubLTS.mem_removedEdges_iff]
            have hAedge : ((edgeRealFinLTS H).toDetLTS hwf.1).HasEdge (eS (.f ⟨r, hr⟩ 0))
                (eE (.var ⟨r, hr⟩)) (eS (.f ⟨r, hr⟩ 1)) :=
              (hedge _ _ _).mp (by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f])
            simp only [hAedge, true_and]
            have hBiff : B'.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) ↔
                B.HasEdge (eS (.f ⟨r, hr⟩ 0)) (eE (.var ⟨r, hr⟩)) (eS (.f ⟨r, hr⟩ 1)) := by
              simpa [B', Equiv.symm_apply_apply] using
                transportSubLTS_hasEdge_iff eS.symm eE.symm hinit' hedge' B
                  (eS (.f ⟨r, hr⟩ 0)) (eE (.var ⟨r, hr⟩)) (eS (.f ⟨r, hr⟩ 1))
            rw [hBiff]
          · simp only [hr, false_and, false_iff]
            intro hrZ; exact hr (Finset.mem_range.mp (hZsub hrZ))
        have hnd : out.Nodup := List.nodup_range.filter _
        refine ⟨hnd, (H.isHittingSetList_eq_true_iff out).mpr (htoFinset ▸ hZhit), ?_⟩
        rw [← List.toFinset_card_of_nodup hnd, htoFinset]
        exact hZcard.trans hB'card
      · simp only [hle, ↓reduceIte]
        refine ⟨List.nodup_range, (H.isHittingSetList_eq_true_iff _).mpr ?_, by
          simp only [List.length_range]; omega⟩
        simpa [List.toFinset_range] using range_isHittingSet hH
  | state =>
    cases impl with
    | embedding =>
      dsimp only [removalRecover, removalSolLength]
      by_cases hle : R.length ≤ H.numElements
      · simp only [hle, ↓reduceIte]
        obtain ⟨hwf, eS, eE, hinit, hedge, _, heS, _⟩ := edgeEmbFinLTS_equiv_maps hH
        let hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements :=
          fun C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
        obtain ⟨hA, _, B, hBs, hRmem, hsep⟩ :=
          (checkStateRemovalBool_eq_true_iff .embedding (edgeEmbFinLTS H) R).mp hR.2.2
        have hinit' : eS.symm ((edgeEmbFinLTS H).toDetLTS hwf.1).init =
            (eeDetLTS H.numElements (cleanHSSets H) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s', ((edgeEmbFinLTS H).toDetLTS hwf.1).HasEdge s e s' ↔
            (eeDetLTS H.numElements (cleanHSSets H) hbd).HasEdge (eS.symm s) (eE.symm e)
              (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B .embedding
        have hcardR : B.removedStates.ncard ≤ R.length := by
          have hsub : Fin.val '' B.removedStates ⊆ (R.toFinset : Set ℕ) := by
            rintro _ ⟨s, hs, rfl⟩; exact List.mem_toFinset.mpr ((hRmem s).mp hs)
          have h1 : B.removedStates.ncard = (Fin.val '' B.removedStates).ncard :=
            (Set.ncard_image_of_injective _ Fin.val_injective).symm
          have h2 : (Fin.val '' B.removedStates).ncard ≤ R.toFinset.card := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
          exact (h1 ▸ h2).trans (List.toFinset_card_le R)
        have hB'card : B'.removedStates.ncard ≤ R.length := by
          rw [hprops.2.2.2.2.2.2.1]; exact hcardR
        obtain ⟨Z, hZsub, hZmem, hZhit, hZcard⟩ := state_removal_ssp_implies_hs hH hbd
          (hprops.2.2.2.1 hBs) (hB'card.trans hle) (hprops.2.2.2.2.2.2.2.mp hsep)
        let out := (List.range H.numElements).filter fun r =>
          R.contains (eeIdxF H.numElements (cleanHSSets H) r 0) ||
          R.contains (eeIdxF H.numElements (cleanHSSets H) r 1)
        have htoFinset : out.toFinset = Z := by
          ext r
          simp only [out, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
            List.contains_iff_mem]
          by_cases hr : r < H.numElements
          · simp only [hr, true_and, hZmem r hr]
            have hbit : ∀ b : Fin 2, eeIdxF H.numElements (cleanHSSets H) r b.1 ∈ R ↔
                EEState.f ⟨r, hr⟩ b ∉ B'.states := fun b => by
              have hm := hRmem (eS (.f ⟨r, hr⟩ b))
              rw [heS] at hm; simp only [eeStateToFin_f_val] at hm
              rw [← hm, SubLTS.mem_removedStates_iff]
              have hS := transportSubLTS_mem_states eS.symm eE.symm hinit' hedge' B
                (eS (.f ⟨r, hr⟩ b))
              simpa [B', Equiv.symm_apply_apply] using not_congr hS.symm
            exact or_congr (hbit 0) (hbit 1)
          · simp only [hr, false_and, false_iff]
            intro hrZ; exact hr (Finset.mem_range.mp (hZsub hrZ))
        have hnd : out.Nodup := List.nodup_range.filter _
        refine ⟨hnd, (H.isHittingSetList_eq_true_iff out).mpr (htoFinset ▸ hZhit), ?_⟩
        rw [← List.toFinset_card_of_nodup hnd, htoFinset]
        exact hZcard.trans hB'card
      · simp only [hle, ↓reduceIte]
        refine ⟨List.nodup_range, (H.isHittingSetList_eq_true_iff _).mpr ?_, by
          simp only [List.length_range]; omega⟩
        simpa [List.toFinset_range] using range_isHittingSet hH
    | langSim | realization =>
      dsimp only [removalRecover, removalSolLength]
      by_cases hle : R.length ≤ H.numElements
      · simp only [hle, ↓reduceIte]
        obtain ⟨hwf, eS, eE, hinit, hedge, _, heS, _⟩ := edgeRealFinLTS_equiv_maps hH
        let hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1 :=
          fun P hP => let hp := paddedHSSets_props hH hP; ⟨hp.1, hp.2.2.1⟩
        obtain ⟨hA, _, B, hBs, hRmem, hsep⟩ :=
          (checkStateRemovalBool_eq_true_iff _ (edgeRealFinLTS H) R).mp hR.2.2
        have hinit' : eS.symm ((edgeRealFinLTS H).toDetLTS hwf.1).init =
            (erDetLTS H.numElements (paddedHSSets H) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s', ((edgeRealFinLTS H).toDetLTS hwf.1).HasEdge s e s' ↔
            (erDetLTS H.numElements (paddedHSSets H) hbd).HasEdge (eS.symm s) (eE.symm e)
              (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B .langSim
        have hcardR : B.removedStates.ncard ≤ R.length := by
          have hsub : Fin.val '' B.removedStates ⊆ (R.toFinset : Set ℕ) := by
            rintro _ ⟨s, hs, rfl⟩; exact List.mem_toFinset.mpr ((hRmem s).mp hs)
          have h1 : B.removedStates.ncard = (Fin.val '' B.removedStates).ncard :=
            (Set.ncard_image_of_injective _ Fin.val_injective).symm
          have h2 : (Fin.val '' B.removedStates).ncard ≤ R.toFinset.card := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
          exact (h1 ▸ h2).trans (List.toFinset_card_le R)
        have hB'card : B'.removedStates.ncard ≤ R.length := by
          rw [hprops.2.2.2.2.2.2.1]; exact hcardR
        have hBessp : B.toDetLTS.HasESSP := by first | exact hsep | exact hsep.2
        have hB'essp : B'.toDetLTS.HasESSP := hprops.2.2.2.2.2.2.2.mp hBessp
        obtain ⟨Z, hZsub, hZmem, hZhit, hZcard⟩ := state_removal_essp_implies_hs hH hbd
          (hprops.2.2.2.1 hBs) (hB'card.trans hle) hB'essp
        let out := (List.range H.numElements).filter fun r =>
          R.contains (erIdxF H.numElements (paddedHSSets H) r 0) ||
          R.contains (erIdxF H.numElements (paddedHSSets H) r 1)
        have htoFinset : out.toFinset = Z := by
          ext r
          simp only [out, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
            List.contains_iff_mem]
          by_cases hr : r < H.numElements
          · simp only [hr, true_and, hZmem r hr]
            have hbit : ∀ b : Fin 2, erIdxF H.numElements (paddedHSSets H) r b.1 ∈ R ↔
                ERState.f ⟨r, hr⟩ b ∉ B'.states := fun b => by
              have hm := hRmem (eS (.f ⟨r, hr⟩ b))
              rw [heS] at hm; simp only [erStateToFin_f_val] at hm
              rw [← hm, SubLTS.mem_removedStates_iff]
              have hS := transportSubLTS_mem_states eS.symm eE.symm hinit' hedge' B
                (eS (.f ⟨r, hr⟩ b))
              simpa [B', Equiv.symm_apply_apply] using not_congr hS.symm
            exact or_congr (hbit 0) (hbit 1)
          · simp only [hr, false_and, false_iff]
            intro hrZ; exact hr (Finset.mem_range.mp (hZsub hrZ))
        have hnd : out.Nodup := List.nodup_range.filter _
        refine ⟨hnd, (H.isHittingSetList_eq_true_iff out).mpr (htoFinset ▸ hZhit), ?_⟩
        rw [← List.toFinset_card_of_nodup hnd, htoFinset]
        exact hZcard.trans hB'card
      · simp only [hle, ↓reduceIte]
        refine ⟨List.nodup_range, (H.isHittingSetList_eq_true_iff _).mpr ?_, by
          simp only [List.length_range]; omega⟩
        simpa [List.toFinset_range] using range_isHittingSet hH
  | event =>
    dsimp only [removalRecover, removalSolLength]
    obtain ⟨hwf, eS, eE, hinit, hedge, _, _, heE⟩ := eventRemFinLTS_equiv_maps hH
    let hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements :=
      fun C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    obtain ⟨hA, _, B, hBev, hRmem, hsep⟩ :=
      (checkEventRemovalBool_eq_true_iff impl (eventRemFinLTS H) R).mp hR.2.2
    have hinit' : eS.symm ((eventRemFinLTS H).toDetLTS hwf.1).init =
        (evDetLTS H.numElements (cleanHSSets H) hbd).init := by
      rw [← hinit, eS.symm_apply_apply]
    have hedge' : ∀ s e s', ((eventRemFinLTS H).toDetLTS hwf.1).HasEdge s e s' ↔
        (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge (eS.symm s) (eE.symm e)
          (eS.symm s') := fun s e s' => by
      simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
    let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
    have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B impl
    have hcardR : B.removedEvents.ncard ≤ R.length := by
      have hsub : Fin.val '' B.removedEvents ⊆ (R.toFinset : Set ℕ) := by
        rintro _ ⟨e, he, rfl⟩; exact List.mem_toFinset.mpr ((hRmem e).mp he)
      have h1 : B.removedEvents.ncard = (Fin.val '' B.removedEvents).ncard :=
        (Set.ncard_image_of_injective _ Fin.val_injective).symm
      have h2 : (Fin.val '' B.removedEvents).ncard ≤ R.toFinset.card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact (h1 ▸ h2).trans (List.toFinset_card_le R)
    have hB'card : B'.removedEvents.ncard ≤ R.length := by
      rw [hprops.2.2.2.2.2.1]; exact hcardR
    have hB'sep : B'.toDetLTS.HasSSP ∨ B'.toDetLTS.HasESSP := by
      have hs := hprops.2.2.2.2.2.2.2.mp hsep
      cases impl with
      | embedding => exact Or.inl hs
      | langSim => exact Or.inr hs
      | realization => exact Or.inl hs.1
    obtain ⟨Z, hZsub, hZmem, hZhit, hZcard⟩ :=
      event_removal_essp_or_ssp_implies_hs hH hbd (hprops.2.2.1 hBev) hB'sep
    let out := (List.range H.numElements).filter fun r =>
      R.contains r ||
      (List.range (cleanHSSets H).length).any fun i =>
        let Ci := (cleanHSSets H).getD i []
        decide (Ci.getD 0 H.numElements = r) &&
        (R.contains (H.numElements + i) ||
          (List.range (Ci.length + 3)).any (fun k =>
            R.contains (H.numElements + (cleanHSSets H).length +
              evTBase (cleanHSSets H) i + k)) ||
          (List.range Ci.length).any (fun k =>
            R.contains (H.numElements + (cleanHSSets H).length +
              evTotalT (cleanHSSets H) + evDBase (cleanHSSets H) i + k)))
    have hEvMem : ∀ e : EvEvent H.numElements (cleanHSSets H),
        (evEventToFin H e).1 ∈ R ↔ e ∈ B'.removedEvents := fun e => by
      have hm := hRmem (eE e)
      rw [heE] at hm
      rw [← hm, SubLTS.mem_removedEvents_iff, SubLTS.mem_removedEvents_iff]
      have hE := transportSubLTS_mem_events eS.symm eE.symm hinit' hedge' B (eE e)
      simpa [B', Equiv.symm_apply_apply] using not_congr hE.symm
    have htoFinset : out.toFinset = Z := by
      ext r
      simp only [out, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
        List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hr : r < H.numElements
      · simp only [hr, true_and, hZmem r hr]
        refine or_congr (by simpa [evEventToFin_var_val] using hEvMem (.var ⟨r, hr⟩)) ?_
        constructor
        · rintro ⟨i, hi, h0, hor⟩
          rw [List.getD_eq_getElem _ _ hi] at h0 hor
          have hpos : 0 < (cleanHSSets H)[i].length := (hbd _ (List.getElem_mem hi)).1
          rw [List.getD_eq_getElem _ _ hpos] at h0
          refine ⟨⟨i, hi⟩, h0, ?_⟩
          rcases hor with (hk | ⟨k, hk, hu⟩) | ⟨k, hk, hv⟩
          · exact Or.inl (by simpa [evEventToFin_kEv_val, SubLTS.mem_removedEvents_iff] using
              (hEvMem (.kEv ⟨i, hi⟩)).mp hk)
          · exact Or.inr (Or.inl ⟨⟨k, hk⟩, by
              simpa [evEventToFin_u_val, SubLTS.mem_removedEvents_iff] using
                (hEvMem (.u ⟨i, hi⟩ ⟨k, hk⟩)).mp hu⟩)
          · exact Or.inr (Or.inr ⟨⟨k, hk⟩, by
              simpa [evEventToFin_v_val, SubLTS.mem_removedEvents_iff] using
                (hEvMem (.v ⟨i, hi⟩ ⟨k, hk⟩)).mp hv⟩)
        · rintro ⟨i, h0, hgl⟩
          have hpos : 0 < (cleanHSSets H)[i.1].length := (hbd _ (List.getElem_mem i.2)).1
          refine ⟨i.1, i.2, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ hpos]; exact h0
          · rw [List.getD_eq_getElem _ _ i.2]
            rcases hgl with hk | ⟨k, hu⟩ | ⟨k, hv⟩
            · left; left
              exact (hEvMem (.kEv i)).mpr hk
            · left; right
              exact ⟨k.1, k.2, (hEvMem (.u i k)).mpr hu⟩
            · right
              exact ⟨k.1, k.2, (hEvMem (.v i k)).mpr hv⟩
      · simp only [hr, false_and, false_iff]
        intro hrZ; exact hr (Finset.mem_range.mp (hZsub hrZ))
    have hnd : out.Nodup := List.nodup_range.filter _
    refine ⟨hnd, (H.isHittingSetList_eq_true_iff out).mpr (htoFinset ▸ hZhit), ?_⟩
    rw [← List.toFinset_card_of_nodup hnd, htoFinset]
    exact hZcard.trans hB'card

/-- Exact optimum preservation: for every `(mod, impl)` and every hittable `H`,
`optRemovalSize mod impl (removalInstanceMap mod impl H) = H.optHittingSetSize`. -/
theorem optRemovalSize_removalInstanceMap (mod : ModKind) (impl : ImplKind)
    {H : HittingSetSystem} (hH : H.Hittable) :
    optRemovalSize mod impl (removalInstanceMap mod impl H) = H.optHittingSetSize := by
  apply le_antisymm
  · obtain ⟨Z, hZ, hcard⟩ := HittingSetSystem.exists_isHittingSet_optHittingSetSize hH
    have hmem : (removalInstanceMap mod impl H, Z.card) ∈ RemovalProblem mod impl := by
      have hhit : H.hittableBool = true := (HittingSetSystem.hittableBool_eq_true_iff H).mpr hH
      have hinst : (⟨H, Z.card⟩ : HittingSetInstance) ∈ HittingSet :=
        (mem_HittingSet_iff (inst := ⟨H, Z.card⟩)).mpr ⟨Z, hZ, le_rfl⟩
      cases mod with
      | edge =>
        cases impl with
        | embedding =>
          have h := (edgeEmbReduce_mem_iff ⟨H, Z.card⟩).mpr hinst
          simpa [edgeEmbReduce_eq_ite, hhit, removalInstanceMap] using h
        | langSim =>
          have h := (edgeRealReduce_mem_iff ⟨H, Z.card⟩ .langSim (Or.inl rfl)).mpr hinst
          simpa [edgeRealReduce_eq_ite, hhit, removalInstanceMap] using h
        | realization =>
          have h := (edgeRealReduce_mem_iff ⟨H, Z.card⟩ .realization (Or.inr rfl)).mpr hinst
          simpa [edgeRealReduce_eq_ite, hhit, removalInstanceMap] using h
      | event =>
        have h := (eventRemReduce_mem_iff ⟨H, Z.card⟩ impl).mpr hinst
        simpa [eventRemReduce_eq_ite, hhit, removalInstanceMap] using h
      | state =>
        cases impl with
        | embedding =>
          have h := (stateEmbReduce_mem_iff ⟨H, Z.card⟩).mpr hinst
          simpa [edgeEmbReduce_eq_ite, hhit, removalInstanceMap] using h
        | langSim =>
          have h := (stateRealReduce_mem_iff ⟨H, Z.card⟩ .langSim (Or.inl rfl)).mpr hinst
          simpa [edgeRealReduce_eq_ite, hhit, removalInstanceMap] using h
        | realization =>
          have h := (stateRealReduce_mem_iff ⟨H, Z.card⟩ .realization (Or.inr rfl)).mpr hinst
          simpa [edgeRealReduce_eq_ite, hhit, removalInstanceMap] using h
    exact (Nat.sInf_le hmem).trans_eq hcard
  · let A : ValidFinLTS := ⟨removalInstanceMap mod impl H, removalInstanceMap_valid mod impl hH⟩
    obtain ⟨R, hR, hval⟩ := (minRemovalNPO mod impl).exists_optimum A
    obtain ⟨hnd, hhit, hlen⟩ := removalRecover_sound mod impl hH hR
    have hZ := (H.isHittingSetList_eq_true_iff _).mp hhit
    have hopt := HittingSetSystem.optHittingSetSize_le hZ
    rw [List.toFinset_card_of_nodup hnd] at hopt
    calc H.optHittingSetSize ≤ (removalRecover mod impl H R).length := hopt
      _ ≤ removalSolLength mod R := hlen
      _ = (minRemovalNPO mod impl).optimum A := hval
      _ = optRemovalSize mod impl (removalInstanceMap mod impl H) :=
        minRemovalNPO_optimum mod impl A

/-! ### Lemma `lem:l_reduction` and Theorem `the:inapproximability` -/

/-- **Lemma `lem:l_reduction`**: For every modification kind `mod ∈ {edge, event, state}` and
every implementation kind `impl ∈ {embedding, langSim, realization}`, there is a polynomial-time
L-reduction with `α = 1` and `β = 1` from `minHittingSetNPO` to `minRemovalNPO mod impl`. -/
def l_reduction_hittingSet_removal (mod : ModKind) (impl : ImplKind) :
    LReduction minHittingSetNPO (minRemovalNPO mod impl) where
  mapInstance H := ⟨removalInstanceMap mod impl H.1, removalInstanceMap_valid mod impl H.2⟩
  recover p := removalRecover mod impl p.1.1 p.2
  computableInPolyTime_mapInstance := by
    have hvalH : ComputableInPolyTime (fun H : ValidHittingSetSystem => H.1)
        encValidHittingSetSystem encHittingSetSystem :=
      id'.of_enc_eq fun H => (encValidHittingSetSystem_apply H).symm
    exact ((computableInPolyTime_removalInstanceMap mod impl).comp hvalH).of_enc_eq fun _ => rfl
  computableInPolyTime_recover := by
    have hvalH : ComputableInPolyTime (fun H : ValidHittingSetSystem => H.1)
        encValidHittingSetSystem encHittingSetSystem :=
      id'.of_enc_eq fun H => (encValidHittingSetSystem_apply H).symm
    exact (computableInPolyTime_removalRecover mod impl).comp
      ((hvalH.comp (fst encValidHittingSetSystem (encRemovalSol mod))).prod
        (snd encValidHittingSetSystem (encRemovalSol mod)))
  optimumFactor := 1
  optimumFactor_pos := Nat.one_pos
  errorFactor := 1
  errorFactor_pos := Nat.one_pos
  feasible_recover H R hR := by
    obtain ⟨hnd, hhit, _⟩ := removalRecover_sound mod impl H.2 hR
    exact ⟨hnd, hhit⟩
  optimum_bound H := by
    rw [one_mul, minRemovalNPO_optimum, minHittingSetNPO_optimum,
      optRemovalSize_removalInstanceMap mod impl H.2]
  error_bound H R hR := by
    rw [one_mul, minRemovalNPO_optimum, minHittingSetNPO_optimum,
      optRemovalSize_removalInstanceMap mod impl H.2]
    obtain ⟨hnd, hhit, hlen⟩ := removalRecover_sound mod impl H.2 hR
    have hopt_le : H.1.optHittingSetSize ≤ (removalRecover mod impl H.1 R).length := by
      have hZ := (H.1.isHittingSetList_eq_true_iff _).mp hhit
      simpa [List.toFinset_card_of_nodup hnd] using HittingSetSystem.optHittingSetSize_le hZ
    have h1 : Nat.dist (removalRecover mod impl H.1 R).length H.1.optHittingSetSize =
        (removalRecover mod impl H.1 R).length - H.1.optHittingSetSize :=
      Nat.dist_eq_sub_of_le_right hopt_le
    have h2 : Nat.dist (removalSolLength mod R) H.1.optHittingSetSize =
        removalSolLength mod R - H.1.optHittingSetSize :=
      Nat.dist_eq_sub_of_le_right (hopt_le.trans hlen)
    change Nat.dist (removalRecover mod impl H.1 R).length H.1.optHittingSetSize ≤
      Nat.dist (removalSolLength mod R) H.1.optHittingSetSize
    rw [h1, h2]; omega

/-- Factor-`1` approximation-preserving reduction from `minHittingSet` to
`minRemovalOpt mod impl`. -/
theorem approxPreservingReducible_hittingSet_removal (mod : ModKind) (impl : ImplKind) :
    ApproxPreservingReducible minHittingSet (minRemovalOpt mod impl)
      encHittingSetSystem encFinLTS (encList encUnary) (encRemovalSol mod) (fun _ ρ => ρ) := by
  refine ⟨removalInstanceMap mod impl, removalRecover mod impl,
    computableInPolyTime_removalInstanceMap mod impl,
    computableInPolyTime_removalRecover mod impl,
    fun H hH => removalInstanceMap_valid mod impl hH, ?_, ?_⟩
  · intro H R hH hR
    exact (removalRecover_sound mod impl hH hR).2.1
  · intro H ρ R hH hR hcost
    simp only [minHittingSet_cost_eq, minHittingSet_opt_eq, minRemovalOpt] at hcost ⊢
    rw [optRemovalSize_removalInstanceMap mod impl hH] at hcost
    have hlen : ((removalRecover mod impl H R).length : ℝ) ≤ (removalSolLength mod R : ℝ) := by
      exact_mod_cast (removalRecover_sound mod impl hH hR).2.2
    exact hlen.trans hcost

/-- **Theorem `the:inapproximability`**: For every modification kind `mod ∈ {edge, event, state}`,
every implementation kind `impl ∈ {embedding, langSim, realization}`, and every constant `c ≥ 0`
(in particular every `c ≥ 1`), any polynomial-time `c`-approximation algorithm for
`minRemovalOpt mod impl` implies `P = NP`. -/
theorem removal_inapproximability (mod : ModKind) (impl : ImplKind)
    {Alg : FinLTS → RemovalSol mod} {c : ℝ} (hc0 : 0 ≤ c)
    (hAlg : ComputableInPolyTime Alg encFinLTS (encRemovalSol mod))
    (happrox : (minRemovalOpt mod impl).IsApprox (fun _ => c) Alg)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨A₁, hA₁, happrox₁⟩ :=
    (approxPreservingReducible_hittingSet_removal mod impl).comp_isApprox hAlg happrox
  exact P_eq_NP_of_hittingSet_approx_const hc0 hA₁ happrox₁ enc

end Papers.arxiv_2112_03605
